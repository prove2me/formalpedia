-- Prove2me | solution 1 for HotellingEq.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:43.254235+00:00
-- url     : https://prove2.me/submissions/852f060a-47f4-485a-b54c-64a52d6fdbdc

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

private lemma monoLeft (I : IntInstance) (A B : Finset ℝ) (y : ℝ)
    (hl : leftNbr A y ≤ leftNbr B y) (hr : rightNbr A y = rightNbr B y) :
    utilSet I.μ B y ≤ utilSet I.μ A y := by
  have hu : (y : WithTop ℝ) ≤ upperBd y (rightNbr B y) := by
    cases h : rightNbr B y using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      have hyt := (Finset.mem_filter.mp (Finset.mem_of_min h)).2
      exact WithTop.coe_le_coe.mpr (show y ≤ mid y t by unfold mid; linarith)
  unfold utilSet utilTriple
  rw [hr]
  refine sub_le_sub ?_ le_rfl
  rcases hl.eq_or_lt with e | h
  · rw [e]
  have ha : lowerBd (leftNbr A y) y < lowerBd (leftNbr B y) y := by
    revert h
    cases leftNbr A y using WithBot.recBotCoe <;> cases leftNbr B y using WithBot.recBotCoe
    · simp
    · exact fun _ => WithBot.bot_lt_coe _
    · simp
    · rename_i a b
      intro hab
      exact WithBot.coe_lt_coe.mpr (show mid a y < mid b y by unfold mid; linarith [WithBot.coe_lt_coe.mp hab])
  have hb : lowerBd (leftNbr A y) y ≤ (y : WithBot ℝ) := by
    cases h : leftNbr A y using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe t =>
      have hty := (Finset.mem_filter.mp (Finset.mem_of_max h)).2
      exact WithBot.coe_le_coe.mpr (show mid t y ≤ y by unfold mid; linarith)
  generalize lowerBd (leftNbr A y) y = a at ha hb ⊢
  generalize lowerBd (leftNbr B y) y = b at ha ⊢
  generalize upperBd y (rightNbr B y) = u at hu ⊢
  have nn : ∀ l, 0 ≤ atomBot I.μ l := by
    intro l
    cases l using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe x => exact ENNReal.toReal_nonneg
  have h : massOf I.μ (region b u) + atomBot I.μ a ≤ massOf I.μ (region a u) := by
    cases a using WithBot.recBotCoe with
    | bot =>
      change _ + 0 ≤ _
      rw [add_zero, mass, mass]
      apply Finset.sum_le_sum
      intro p hp
      split
      · rename_i h; rw [if_pos (show (p : ℝ) ∈ region ⊥ u from ⟨bot_le,h.2⟩)]
      · split <;> positivity
    | coe x =>
      change _ + massOf I.μ {x} ≤ _
      rw [mass, mass, mass, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      by_cases e : (p : ℝ) = x
      · have hx : (x : WithTop ℝ) ≤ u := (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mp hb)).trans hu
        simp [e, region, ha.not_ge, hx]
      · rw [if_neg (show (p : ℝ) ∉ ({x} : Set ℝ) from e), add_zero]
        split
        · rename_i h; rw [if_pos (show (p : ℝ) ∈ region x u from ⟨ha.le.trans h.1,h.2⟩)]
        · split <;> positivity
  linarith [nn a, nn b]

theorem solution (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc) (hm : 2 < S.card)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (x : ℝ) (hx : x ∈ I.Pc) (hsx : s < x)
    (hxr : (x : WithTop ℝ) < rightNbr S s)
    (hU : ∀ t ∈ S, utilSet I.μ (moveTo S s x) (if t = s then x else t) = utilSet I.μ S t) :
    ∀ t ∈ moveTo S s x, ∀ y ∈ Set.Ioc x (I.R : ℝ), y ∉ moveTo S s x →
      utilSet I.μ (insert y ((moveTo S s x).erase t)) y ≤ utilSet I.μ (moveTo S s x) t := by
  intro t ht y hy hn
  have hxy := hy.1
  have hsy := hsx.trans hxy
  have hyS : y ∉ S := fun h => hn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsy.ne',h⟩))
  have hyP : y ∈ I.Pc := ⟨hx.1.trans hxy.le, hy.2⟩
  have nx : x ∉ S := by
    intro h
    exact hxr.not_ge (Finset.min_le (Finset.mem_filter.mpr ⟨h,hsx⟩))
  rcases Finset.mem_insert.mp ht with rfl | ht
  · have hu := hU s hs
    rw [if_pos rfl] at hu
    rw [hu, moveTo, Finset.erase_insert (fun h => nx (Finset.mem_erase.mp h).2)]
    exact hPNE s hs y hyP hyS
  obtain ⟨ne,ht⟩ := Finset.mem_erase.mp ht
  have tx : x ≠ t := fun e => nx (e.symm ▸ ht)
  have hu := hU t ht
  rw [if_neg ne] at hu
  rw [hu]
  refine le_trans (monoLeft I _ _ y ?_ ?_) (hPNE t ht y hyP hyS)
  · apply Finset.max_le
    intro z hz
    obtain ⟨hz,hzy⟩ := Finset.mem_filter.mp hz
    by_cases e : z = s
    · subst z
      apply le_trans (WithBot.coe_le_coe.mpr hsx.le)
      exact Finset.le_max (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨tx, Finset.mem_insert_self ..⟩),hxy⟩)
    · apply Finset.le_max
      apply Finset.mem_filter.mpr
      exact ⟨by simp [moveTo] at hz ⊢; tauto, hzy⟩
  · unfold rightNbr
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, moveTo, Finset.mem_erase]
    by_cases h : y < z
    · simp [h, (hsy.trans h).ne', (hxy.trans h).ne']
    · simp [h]
