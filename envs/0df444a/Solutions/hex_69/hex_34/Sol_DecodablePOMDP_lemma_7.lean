-- Prove2me | solution 1 for DecodablePOMDP.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:37.263387+00:00
-- url     : https://prove2.me/submissions/687fa1e7-21e7-432a-b3ed-1dc74608136e

import Mathlib
import Definitions.hex_a1.hex_d8.Def_DecodablePOMDP_Admissible

open DecodablePOMDP CalibratedCE.Forecast

section

variable {S A O : Type} [Fintype S] [Fintype O] [DecidableEq S]
  {P : POMDP S A O} {D : ℕ → O → S → ℝ} {ρ : ℝ}

private lemma residual_nonneg (hP : P.IsValid) (hD : IsRhoDecoderFamily P D ρ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {h : ℕ} (h2 : 2 ≤ h) (hH : h ≤ P.H)
    (s : S) (z : O × S) : 0 ≤ residual P D ρ h s z := by
  have hJ (t : S) : 0 ≤ P.K h s z.1 * D h z.1 t :=
    mul_nonneg ((hP.2.2.2.1 h h2 hH s).1 z.1) ((hD.1 h h2 hH z.1).1 t)
  unfold DecodablePOMDP.residual
  apply div_nonneg _ (by linarith)
  apply sub_nonneg.mpr
  change ρ / 2 * reveal P D h s z ≤ P.K h s z.1 * D h z.1 z.2
  rw [reveal]
  split
  · next heq =>
      have hd := hD.2 h h2 hH s
      rw [heq, ← mul_div_assoc, div_le_iff₀ (hρ.trans_le hd), mul_comm (ρ / 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hJ s)
  · rw [mul_zero]
    exact hJ z.2

private lemma filter_nonneg (hP : P.IsValid) (hD : IsRhoDecoderFamily P D ρ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {init : S → ℝ} (hi : ∀ s, 0 ≤ init s)
    {h : ℕ} {steps : List (A × (O × S))} (hlen : steps.length < h) (hH : h ≤ P.H) :
    ∀ s, 0 ≤ suffixFilter P D ρ h init steps s := by
  induction steps generalizing h with
  | nil => simpa only [suffixFilter] using hi
  | cons p steps ih =>
    rcases p with ⟨a, z⟩
    rw [List.length_cons] at hlen
    intro t
    rw [suffixFilter]
    refine Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact ih (h := h - 1) (by omega) (by omega) s
    · exact (hP.2.2.1 (h - 1) (by omega) (by omega) s a).1 t
    · exact residual_nonneg hP hD hρ hρ1 (by omega) hH t z

omit [DecidableEq S] in
private lemma normalized_dist {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) (hm : 0 < ∑ s, f s) :
    IsDist (DecodablePOMDP.normalize f) := by
  refine ⟨fun s => div_nonneg (hf s) hm.le, ?_⟩
  unfold DecodablePOMDP.normalize
  rw [← Finset.sum_div, div_self hm.ne']

end

theorem solution {S A O : Type} [Fintype S] [Fintype O] [DecidableEq S]
    (P : POMDP S A O) (D : ℕ → O → S → ℝ) (ρ : ℝ) (L : ℕ) (hP : P.IsValid)
    (hD : IsRhoDecoderFamily P D ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (h : ℕ) (hh1 : 1 ≤ h) (hhH : h ≤ P.H) (u : Suffix A O S) (hu : IsSuffixAt L h u)
    (w w' : Option (Fin L) → ℝ) (hw : IsDist w) (hw' : IsDist w') :
    ∑ ξ, |Phi P D ρ L h u w ξ - Phi P D ρ L h u w' ξ| = ∑ q, |w q - w' q| := by
  classical
  -- The blockwise identity holds for arbitrary real weights.
  clear hw hw'
  have hlen : u.2.length < h := by
    rcases hu with ⟨_, _, hlen⟩ | ⟨_, _, hlen⟩ <;> omega
  have hφ (q : Option (Fin L)) : IsDist (phiU P D ρ L h u q) := by
    unfold phiU
    split
    · next hadm =>
        cases q with
        | none =>
          rw [IsAdmissible] at hadm
          exact normalized_dist (filter_nonneg hP hD hρ hρ1 hP.2.1.1 hlen hhH) hadm.2
        | some r =>
          rw [IsAdmissible] at hadm
          obtain ⟨z, hz, _, _, hm⟩ := hadm
          simp only [hz]
          apply normalized_dist _ hm
          apply filter_nonneg hP hD hρ hρ1 _ _ hhH
          · intro x
            split <;> norm_num
          · rw [List.length_take]
            exact lt_of_le_of_lt (min_le_right _ _) hlen
    · exact hP.2.1
  rw [Fintype.sum_option, Fintype.sum_prod_type_right]
  simp only [Phi, sub_self, abs_zero, zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [← sub_mul, abs_mul, abs_of_nonneg ((hφ q).1 _)]
  rw [← Finset.mul_sum, (hφ q).2, mul_one]
