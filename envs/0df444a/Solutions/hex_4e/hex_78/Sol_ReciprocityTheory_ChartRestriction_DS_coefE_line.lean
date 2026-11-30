-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefE_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:49.800024+00:00
-- url     : https://prove2.me/submissions/9a3f7f61-0c29-4a16-9270-2ce11a425c86

import Definitions.hex_d7.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefDTensActPow
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Theorems.hex_91.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_step
import Theorems.hex_f8.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_rq_UJ_mul
import Theorems.hex_7e.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_rq_exp_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V V' : Submodule ℂ D} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hg : CoefGood E V X r₀) (hg' : CoefGood E V' X r₀) {ι : D →ₗ[ℂ] (Fin n → D)}
    (hι1 : ∀ x ∈ genSub E V', ι x ∈ tensSub (genSub E V))
    (hιE : ∀ a b, ∀ x ∈ genSub E V', ι (E a b x) = tensF dual E a b (ι x))
    (f : Fin n → D) (z : D) {h : Matrix (Fin n) (Fin n) ℂ} (hh : h ∈ UJset ε)
    (hQ : CoefQ dual σ E V' ι f z h) (t : ℝ) :
    CoefQ dual σ E V' ι f z (h * NormedSpace.exp ((t : ℂ) • X)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / r₀)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hr₀.le) hN
  have hs : |t / N| < r₀ := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hr₀] at hN
    linarith
  have key : ∀ k : ℕ, h * NormedSpace.exp (((k * (t / N) : ℝ) : ℂ) • X) ∈ UJset ε ∧
      CoefQ dual σ E V' ι f z (h * NormedSpace.exp (((k * (t / N) : ℝ) : ℂ) • X)) := by
    intro k
    induction k with
    | zero => simpa [NormedSpace.exp_zero] using ⟨hh, hQ⟩
    | succ k ih =>
      have hexp : NormedSpace.exp (((((k + 1 : ℕ) : ℝ) * (t / N) : ℝ) : ℂ) • X) =
          NormedSpace.exp (((k * (t / N) : ℝ) : ℂ) • X) * NormedSpace.exp (((t / N : ℝ) : ℂ) • X) := by
        rw [← Matrix.exp_add_of_commute]
        · congr 1
          push_cast
          rw [← add_smul]
          congr 1
          ring
        · exact ((Commute.refl X).smul_left _).smul_right _
      rw [hexp, ← mul_assoc]
      exact ⟨rq_UJ_mul ih.1 (rq_exp_mem ε X hX _),
        coefE_step dual hσ hD hX hg hg' hι1 hιE f z ih.1 ih.2 hs⟩
  have := (key N).2
  rwa [show ((N : ℝ) * (t / N)) = t by field_simp] at this
end ReciprocityTheory.ChartRestriction.DS
