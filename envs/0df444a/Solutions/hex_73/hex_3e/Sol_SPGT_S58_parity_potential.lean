-- Prove2me | solution 1 for SPGT.S58.parity_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:32.225239+00:00
-- url     : https://prove2.me/submissions/6264d07b-0de3-4d3a-9c48-1e3bc1a01bd5

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58cPP
theorem list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n, ((List.range n).map g).sum = ∑ t ∈ Finset.range n, g t
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range g n,
      Finset.sum_range_succ]
    simp
variable {W : Type*} (J : SimpleGraph W) (f : W → W → ZMod 2)
def wsum (q : ℕ → W) (ℓ : ℕ) : ZMod 2 := ∑ t ∈ Finset.range ℓ, f (q t) (q (t + 1))
def IsW (q : ℕ → W) (ℓ : ℕ) : Prop := ∀ t, t < ℓ → J.Adj (q t) (q (t + 1))
theorem closed_zero (hsym : ∀ u v, J.Adj u v → f u v = f v u)
    (hcyc : ∀ c : List W, IsCycleList J c →
      ((c.zip (c.tail ++ c.take 1)).map (fun x => f x.1 x.2)).sum = 0) :
    ∀ ℓ (q : ℕ → W), q 0 = q ℓ → IsW J q ℓ → wsum f q ℓ = 0 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro q hcl hw
  by_cases hrep : ∃ i j, i < j ∧ j < ℓ ∧ q i = q j
  · obtain ⟨i, j, hij, hjl, hq⟩ := hrep
    obtain ⟨d, hd⟩ : ∃ d, d = j - i := ⟨_, rfl⟩
    have hA : wsum f (fun t => q (i + t)) d = 0 := by
      apply ih d (by omega)
      · simp only [add_zero]; rw [hq]; congr 1; omega
      · intro t ht; have := hw (i + t) (by omega); simpa [Nat.add_assoc] using this
    let qB : ℕ → W := fun t => if t ≤ i then q t else q (t + d)
    have hB : wsum f qB (ℓ - d) = 0 := by
      apply ih (ℓ - d) (by omega)
      · simp only [qB, Nat.zero_le, if_true]
        rw [if_neg (by omega), hcl]; congr 1; omega
      · intro t ht
        by_cases h1 : t < i
        · simp only [qB, if_pos h1.le, if_pos (show t + 1 ≤ i by omega)]; exact hw t (by omega)
        · by_cases h2 : t = i
          · subst h2
            simp only [qB, le_refl, if_true, if_neg (show ¬ t + 1 ≤ t by omega)]
            rw [hq, show t + 1 + d = j + 1 by omega]; exact hw j hjl
          · simp only [qB, if_neg (show ¬ t ≤ i by omega), if_neg (show ¬ t + 1 ≤ i by omega)]
            rw [show t + 1 + d = t + d + 1 by omega]; exact hw (t + d) (by omega)
    have hsplit : wsum f q ℓ = wsum f (fun t => q (i + t)) d + wsum f qB (ℓ - d) := by
      unfold wsum
      have e1 : ℓ = i + (d + (1 + (ℓ - j - 1))) := by omega
      have e2 : ℓ - d = i + (1 + (ℓ - j - 1)) := by omega
      rw [e2]
      conv_lhs => rw [e1]
      rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_range_add]
      have t1 : ∑ x ∈ Finset.range i, f (qB x) (qB (x + 1)) =
          ∑ x ∈ Finset.range i, f (q x) (q (x + 1)) := by
        apply Finset.sum_congr rfl
        intro x hx; rw [Finset.mem_range] at hx
        simp only [qB, if_pos hx.le, if_pos (show x + 1 ≤ i by omega)]
      have t2 : ∑ x ∈ Finset.range 1, f (qB (i + x)) (qB (i + x + 1)) =
          ∑ x ∈ Finset.range 1, f (q (i + d + x)) (q (i + d + x + 1)) := by
        simp only [Finset.sum_range_one, add_zero, qB, le_refl, if_true,
          if_neg (show ¬ i + 1 ≤ i by omega)]
        rw [hq, show i + d = j by omega, show i + 1 + d = j + 1 by omega]
      have t3 : ∑ x ∈ Finset.range (ℓ - j - 1), f (qB (i + (1 + x))) (qB (i + (1 + x) + 1)) =
          ∑ x ∈ Finset.range (ℓ - j - 1), f (q (i + (d + (1 + x)))) (q (i + (d + (1 + x)) + 1)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [qB, if_neg (show ¬ i + (1 + x) ≤ i by omega),
          if_neg (show ¬ i + (1 + x) + 1 ≤ i by omega)]
        rw [show i + (1 + x) + d = i + (d + (1 + x)) by omega,
          show i + (1 + x) + 1 + d = i + (d + (1 + x)) + 1 by omega]
      rw [t1, t2, t3]
      have t4 : ∑ x ∈ Finset.range 1, f (q (i + (d + x))) (q (i + (d + x) + 1)) =
          ∑ x ∈ Finset.range 1, f (q (i + d + x)) (q (i + d + x + 1)) := by
        simp [Nat.add_assoc]
      rw [t4]
      simp only [Nat.add_assoc]
      ring
    rw [hsplit, hA, hB, add_zero]
  · push Not at hrep
    have hinj : ∀ i j, i < ℓ → j < ℓ → q i = q j → i = j := by
      intro i j hi hj h
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (hrep i j h' hj)
      · exact h'
      · exact absurd h.symm (hrep j i h' hi)
    rcases Nat.lt_or_ge ℓ 3 with hl | hl
    · interval_cases ℓ
      · simp [wsum]
      · exact absurd (hcl ▸ hw 0 (by omega)) (J.loopless.irrefl _)
      · unfold wsum
        rw [Finset.sum_range_succ, Finset.sum_range_one, ← hcl, hsym _ _ (hw 0 (by omega))]
        exact CharTwo.add_self_eq_zero _
    · let c : List W := (List.range ℓ).map q
      have hlen : c.length = ℓ := by simp [c]
      have htail : c.tail ++ c.take 1 = (List.range ℓ).map (fun t => q (t + 1)) := by
        obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
        have e1 : (List.range (m + 1)).map q = q 0 :: (List.range m).map (fun t => q (t + 1)) := by
          rw [List.range_succ_eq_map]; simp [Function.comp_def]
        have e2 : (List.range (m + 1)).map (fun t => q (t + 1)) =
            (List.range m).map (fun t => q (t + 1)) ++ [q (m + 1)] := by
          rw [List.range_succ]; simp
        simp only [c]; rw [e1, e2]; simp [hcl]
      have hcycl : IsCycleList J c := by
        refine ⟨by omega, ?_, ?_⟩
        · refine List.Nodup.map_on ?_ List.nodup_range
          intro x hx y hy hxy
          exact hinj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
        · have : c ++ c.take 1 = (List.range (ℓ + 1)).map q := by
            have h2 : c.take 1 = [q ℓ] := by
              obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
              simp [c, List.range_succ_eq_map, ← hcl]
            rw [h2, List.range_succ, List.map_append]; simp [c]
          rw [this, List.isChain_map, List.isChain_range_succ]
          intro m hm; exact hw m hm
      have := hcyc c hcycl
      rw [htail] at this
      simp only [c, List.zip_map', List.map_map] at this
      rw [list_sum_range] at this
      exact this
theorem potential (hJ : J.Connected) (hsym : ∀ u v, J.Adj u v → f u v = f v u)
    (hcyc : ∀ c : List W, IsCycleList J c →
      ((c.zip (c.tail ++ c.take 1)).map (fun x => f x.1 x.2)).sum = 0) :
    ∃ col : W → ZMod 2, ∀ u v, J.Adj u v → col u + col v = f u v := by
  classical
  obtain ⟨r⟩ := hJ.nonempty
  have hwalk : ∀ x, ∃ ℓ q, q 0 = r ∧ q ℓ = x ∧ IsW J q ℓ := by
    intro x
    obtain ⟨ℓ, q, h0, h1, h2⟩ := SPGT.RR.Wk.of_reachable (hJ.preconnected r x)
    exact ⟨ℓ, q, h0, h1, h2⟩
  choose L Q hQ0 hQ1 hQw using hwalk
  refine ⟨fun x => wsum f (Q x) (L x), ?_⟩
  intro u v huv
  let lu := L u
  let lv := L v
  let qc : ℕ → W := fun t => if t ≤ lu then Q u t else Q v (lu + 1 + lv - t)
  have hcl : qc 0 = qc (lu + 1 + lv) := by
    simp only [qc, Nat.zero_le, if_true, if_neg (show ¬ lu + 1 + lv ≤ lu by omega), Nat.sub_self]
    rw [hQ0 u, hQ0 v]
  have hw : IsW J qc (lu + 1 + lv) := by
    intro t ht
    by_cases h1 : t < lu
    · simp only [qc, if_pos h1.le, if_pos (show t + 1 ≤ lu by omega)]; exact hQw u t h1
    · by_cases h2 : t = lu
      · rw [h2]
        simp only [qc, le_refl, if_true]
        rw [if_neg (show ¬ lu + 1 ≤ lu by omega), show lu + 1 + lv - (lu + 1) = lv by omega,
          hQ1 u, hQ1 v]; exact huv
      · simp only [qc, if_neg (show ¬ t ≤ lu by omega), if_neg (show ¬ t + 1 ≤ lu by omega)]
        have := hQw v (lu + 1 + lv - (t + 1)) (by omega)
        rw [show lu + 1 + lv - (t + 1) + 1 = lu + 1 + lv - t by omega] at this
        exact this.symm
  have hz := closed_zero J f hsym hcyc _ qc hcl hw
  unfold wsum at hz ⊢
  rw [Finset.sum_range_add, Finset.sum_range_add] at hz
  have t1 : ∑ x ∈ Finset.range lu, f (qc x) (qc (x + 1)) = ∑ x ∈ Finset.range (L u), f (Q u x) (Q u (x + 1)) := by
    apply Finset.sum_congr rfl
    intro x hx; rw [Finset.mem_range] at hx
    simp only [qc, if_pos hx.le, if_pos (show x + 1 ≤ lu by omega)]
  have t2 : ∑ x ∈ Finset.range 1, f (qc (lu + x)) (qc (lu + x + 1)) = f u v := by
    simp only [Finset.sum_range_one, add_zero, qc, le_refl, if_true, if_neg (show ¬ lu + 1 ≤ lu by omega)]
    rw [show lu + 1 + lv - (lu + 1) = lv by omega, hQ1 u, hQ1 v]
  have t3 : ∑ x ∈ Finset.range lv, f (qc (lu + 1 + x)) (qc (lu + 1 + x + 1)) =
      ∑ x ∈ Finset.range (L v), f (Q v x) (Q v (x + 1)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro x hx; rw [Finset.mem_range] at hx
    simp only [qc, if_neg (show ¬ lu + 1 + (lv - 1 - x) ≤ lu by omega),
      if_neg (show ¬ lu + 1 + (lv - 1 - x) + 1 ≤ lu by omega)]
    rw [show lu + 1 + lv - (lu + 1 + (lv - 1 - x)) = x + 1 by omega,
      show lu + 1 + lv - (lu + 1 + (lv - 1 - x) + 1) = x by omega]
    exact hsym _ _ (hQw v x (by omega)).symm
  rw [t1, t2, t3] at hz
  have h2 : f u v + f u v = 0 := CharTwo.add_self_eq_zero _
  linear_combination hz - h2
end S58cPP
theorem solution {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : J.Connected)
    (f : W → W → ZMod 2) (hsym : ∀ u v, J.Adj u v → f u v = f v u)
    (hcyc : ∀ c : List W, IsCycleList J c →
      ((c.zip (c.tail ++ c.take 1)).map (fun x => f x.1 x.2)).sum = 0) :
    ∃ col : W → ZMod 2, ∀ u v, J.Adj u v → col u + col v = f u v :=
  S58cPP.potential J f hJ hsym hcyc
