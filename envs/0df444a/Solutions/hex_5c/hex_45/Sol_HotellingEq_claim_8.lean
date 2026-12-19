-- Prove2me | solution 1 for HotellingEq.claim_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:42.431429+00:00
-- url     : https://prove2.me/submissions/32c22ce6-d8fe-4dbf-827a-34bb68e85f4e

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

open HotellingEq MeasureTheory

open Classical

private lemma mass (I : IntInstance) (A : Set ℝ) :
    massOf I.μ A = ∑ p ∈ I.Pv, if (p : ℝ) ∈ A then (I.F p : ℝ) else 0 := by
  classical
  unfold massOf IntInstance.μ
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : (p : ℝ) ∈ A <;> simp [Measure.smul_apply, Measure.dirac_apply, Set.indicator, h]
  · intro p _
    by_cases h : (p : ℝ) ∈ A <;> simp [Measure.smul_apply, Measure.dirac_apply, Set.indicator, h]

private lemma emptyAtom (I : IntInstance) (a : ℝ) (h : ∀ p ∈ I.Pv, (p : ℝ) ≠ a) :
    massOf I.μ {a} = 0 := by
  rw [mass]
  exact Finset.sum_eq_zero fun p hp => if_neg (h p hp)

private lemma step (s t : ℝ) (hst : s < t) (F : Finset ℝ) :
    ∃ x, s < x ∧ x < t ∧ ∀ y ∈ F, s < y → x < y := by
  let G := insert t (F.filter (s < ·))
  have hG : G.Nonempty := ⟨t, Finset.mem_insert_self ..⟩
  have he : s < G.min' hG := by
    rcases Finset.mem_insert.mp (G.min'_mem hG) with h | h
    · exact h.symm ▸ hst
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨x, hsx, hx⟩ := exists_between he
  exact ⟨x, hsx, hx.trans_le (G.min'_le t (Finset.mem_insert_self ..)), fun y hy hsy =>
    hx.trans_le (G.min'_le y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy,hsy⟩)))⟩

theorem solution (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) :
    ∀ s ∈ S, ∀ t ∈ S, rightNbr S s = (t : WithTop ℝ) → ∀ p ∈ I.Pv, (p : ℝ) ≠ mid s t := by
  intro s₀ hs₀ t₀ ht₀ hr₀ p₀ hp₀ he₀
  let B := S.filter fun s => ∃ t : ℝ, rightNbr S s = (t : WithTop ℝ) ∧
    ∃ p ∈ I.Pv, (p : ℝ) = mid s t
  have hB : B.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, t₀, hr₀, p₀, hp₀, he₀⟩⟩
  let s := B.min' hB
  obtain ⟨hs,t,hr,p,hp,he⟩ := Finset.mem_filter.mp (B.min'_mem hB)
  change rightNbr S s = (t : WithTop ℝ) at hr
  obtain ⟨ht,hst⟩ := Finset.mem_filter.mp (Finset.mem_of_min hr)
  have gap : ∀ a ∈ S, s < a → t ≤ a := by
    intro a ha hsa
    apply WithTop.coe_le_coe.mp
    rw [← hr]
    exact Finset.min_le (Finset.mem_filter.mpr ⟨ha,hsa⟩)
  let F := I.Pv.image fun q : ℕ => fr (botElim (leftNbr S s) 0 id) q
  obtain ⟨x,hsx,hxt,bar⟩ := step s (min t (s+1)) (lt_min hst (by linarith)) F
  obtain ⟨hxt,hx1⟩ := lt_min_iff.mp hxt
  have xl : ∀ q ∈ I.Pv, lowerBd (leftNbr S s) s ≤ (q : ℝ) →
      lowerBd (leftNbr S s) x < ((q : ℝ) : WithBot ℝ) := by
    intro q hq
    cases hl : leftNbr S s using WithBot.recBotCoe with
    | bot => exact fun _ => WithBot.bot_lt_coe _
    | coe a =>
      obtain ⟨ha,has⟩ := Finset.mem_filter.mp (Finset.mem_of_max hl)
      have ra : rightNbr S a = (s : WithTop ℝ) := by
        apply le_antisymm (Finset.min_le (Finset.mem_filter.mpr ⟨hs,has⟩))
        apply Finset.le_min
        intro z hz
        obtain ⟨hz,haz⟩ := Finset.mem_filter.mp hz
        apply WithTop.coe_le_coe.mpr
        by_contra! hzs
        have h : (z : WithBot ℝ) ≤ leftNbr S s := Finset.le_max (Finset.mem_filter.mpr ⟨hz,hzs⟩)
        rw [hl] at h
        exact haz.not_ge (WithBot.coe_le_coe.mp h)
      have ne : (q : ℝ) ≠ mid a s := fun e => has.not_ge
        (B.min'_le a (Finset.mem_filter.mpr ⟨ha,s,ra,q,hq,e⟩))
      change ((mid a s : ℝ) : WithBot ℝ) ≤ ↑(q : ℝ) → ((mid a x : ℝ) : WithBot ℝ) < ↑(q : ℝ)
      rw [WithBot.coe_le_coe, WithBot.coe_lt_coe]
      intro le
      have hm : fr a q ∈ F := by
        unfold F; rw [hl]; exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
      unfold mid at le ne ⊢
      have h := bar _ hm (by unfold fr; linarith [le.lt_of_ne ne.symm])
      unfold fr at h; linarith
  have zeroL : atomBot I.μ (lowerBd (leftNbr S s) x) = 0 := by
    cases hl : leftNbr S s using WithBot.recBotCoe with
    | bot => rfl
    | coe a =>
      apply emptyAtom I (mid a x)
      intro q hq eq
      specialize xl q hq
      rw [hl] at xl
      change ((mid a s : ℝ) : WithBot ℝ) ≤ ↑(q : ℝ) → ((mid a x : ℝ) : WithBot ℝ) < ↑(q : ℝ) at xl
      rw [WithBot.coe_le_coe, WithBot.coe_lt_coe] at xl
      unfold mid at xl eq; linarith [xl (by linarith)]
  have zeroR : massOf I.μ {mid x t} = 0 := by
    apply emptyAtom
    intro q _ eq
    unfold mid at eq he
    have h : (p : ℝ) < q := by linarith
    have h' : (p : ℝ) + 1 ≤ q := by exact_mod_cast (show p+1 ≤ q by exact_mod_cast h)
    linarith
  have plus : 0 < massOf I.μ {mid s t} := by
    rw [mass]
    apply Finset.sum_pos' (fun q _ => by split <;> positivity)
    refine ⟨p,hp,?_⟩
    rw [if_pos (show (p : ℝ) ∈ ({mid s t} : Set ℝ) from he)]
    exact_mod_cast (show 0 < I.F p from I.F_pos _ hp)
  have weak : massOf I.μ (region (lowerBd (leftNbr S s) s) (mid s t)) ≤
      massOf I.μ (region (lowerBd (leftNbr S s) x) (mid x t)) := by
    rw [mass, mass]
    apply Finset.sum_le_sum
    intro q hq
    split
    · rename_i h
      rw [if_pos]
      exact ⟨(xl q hq h.1).le, WithTop.coe_le_coe.mpr ((WithTop.coe_le_coe.mp h.2).trans
        (by unfold mid; linarith))⟩
    · split <;> positivity
  have hL : 0 ≤ atomBot I.μ (lowerBd (leftNbr S s) s) := by
    cases lowerBd (leftNbr S s) s using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe a => exact ENNReal.toReal_nonneg
  have hx : x ∈ I.Pc := ⟨(hS hs).1.trans hsx.le, hxt.le.trans (hS ht).2⟩
  have hxs : x ∉ S := fun h => hxt.not_ge (gap x h hsx)
  have dev := hPNE s hs x hx hxs
  have l : leftNbr (insert x (S.erase s)) x = leftNbr S s := by
    unfold leftNbr; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨ne,h⟩, hz⟩
      · exact absurd hz (lt_irrefl _)
      · exact ⟨h, lt_of_not_ge (fun he => (gap z h (lt_of_le_of_ne he ne.symm)).not_gt (hz.trans hxt))⟩
    · exact fun ⟨h,hz⟩ => ⟨Or.inr ⟨hz.ne,h⟩, hz.trans hsx⟩
  have r : rightNbr (insert x (S.erase s)) x = rightNbr S s := by
    unfold rightNbr; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_,h⟩, hz⟩
      · exact absurd hz (lt_irrefl _)
      · exact ⟨h,hsx.trans hz⟩
    · exact fun ⟨h,hz⟩ => ⟨Or.inr ⟨hz.ne',h⟩, hxt.trans_le (gap z h hz)⟩
  unfold utilSet utilTriple at dev
  rw [l,r,hr,zeroL] at dev
  change massOf I.μ (region (lowerBd (leftNbr S s) x) (mid x t)) - 0 / 2 - massOf I.μ {mid x t} / 2 ≤
    massOf I.μ (region (lowerBd (leftNbr S s) s) (mid s t)) - atomBot I.μ (lowerBd (leftNbr S s) s) / 2 -
    massOf I.μ {mid s t} / 2 at dev
  linarith
