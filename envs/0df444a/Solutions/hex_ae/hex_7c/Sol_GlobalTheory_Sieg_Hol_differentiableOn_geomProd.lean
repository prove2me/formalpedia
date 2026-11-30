-- Prove2me | solution 1 for GlobalTheory.Sieg.Hol.differentiableOn_geomProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:11.290769+00:00
-- url     : https://prove2.me/submissions/61d2bfc2-97fe-4510-b03f-c1defefb8e20

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Theorems.hex_de.hex_76.Thm_GlobalTheory_Sieg_Hol_differentiable_ee
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_Sieg_Model_norm_ee_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Hol
namespace GlobalTheory.Sieg.Hol
theorem _root_.solution {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    DifferentiableOn ℂ (fun z => ∏' m : ℕ, (1 - ee z ^ (m + 1) * g z)) {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hec : Continuous ee := differentiable_ee.continuous
  have hgc : Continuous g := hg.continuous
  have hloc : HasProdLocallyUniformlyOn (fun (m : ℕ) (z : ℂ) => 1 + -(ee z ^ (m + 1) * g z))
      (fun z => ∏' m : ℕ, (1 + -(ee z ^ (m + 1) * g z))) {z : ℂ | 0 < z.im} := by
    refine hasProdLocallyUniformlyOn_of_forall_compact hU fun K hK hKc => ?_
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · subst hK0
      exact Summable.hasProdUniformlyOn_nat_one_add hKc (u := fun _ => (0 : ℝ)) summable_zero
        (.of_forall fun n z hz => absurd hz (Set.notMem_empty z))
        (fun n => (by fun_prop : Continuous fun z => -(ee z ^ (n + 1) * g z)).continuousOn)
    obtain ⟨z₀, hz₀, hmax⟩ := hKc.exists_isMaxOn hKne (continuous_norm.comp hec).continuousOn
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hgc.continuousOn
    set r := ‖ee z₀‖ with hr_def
    have hr1 : r < 1 := norm_ee_lt_one ⟨z₀, hK hz₀⟩
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr : ∀ z ∈ K, ‖ee z‖ ≤ r := fun z hz => hmax hz
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z₀ hz₀)
    refine Summable.hasProdUniformlyOn_nat_one_add hKc (u := fun n => C * r * r ^ n)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * r)) (.of_forall fun n z hz => ?_)
      (fun n => (by fun_prop : Continuous fun z => -(ee z ^ (n + 1) * g z)).continuousOn)
    rw [norm_neg, norm_mul, norm_pow]
    calc ‖ee z‖ ^ (n + 1) * ‖g z‖ ≤ r ^ (n + 1) * C :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hr z hz) _) (hC z hz) (norm_nonneg _) (pow_nonneg hr0 _)
      _ = C * r * r ^ n := by ring
  have hd := hloc.differentiableOn (.of_forall fun n => by
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ =>
      ((differentiable_const (1 : ℂ)).add ((differentiable_ee.pow (i + 1)).mul hg).neg).differentiableOn)) hU
  refine hd.congr fun z _ => ?_
  simp only [sub_eq_add_neg]
end GlobalTheory.Sieg.Hol
