-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.norm_kt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:14:42.377969+00:00
-- url     : https://prove2.me/submissions/40060187-86b7-4df7-987f-0b47d5d88ec2

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_8b.hex_a1.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_qj
import Theorems.hex_c5.hex_bd.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_act_apply
import Theorems.hex_a0.hex_0b.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_Te_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (hx : D.Ax) (hB : B1b) (k : I → ℕ) (hk : ∀ v, 1 ≤ k v) (a : ι → Gf) (g : GL (Fin 2) F)
    (z : X I) (x : Gf) :
    ‖D.kt k a g z x‖ ≤ (Fintype.card ι * ∏ v, ((k v : ℝ) - 1) / (4 * Real.pi)) * Kap k z (D.act g z) := by
  have hQJ : ‖qq k z (D.act g z) * D.J k g z‖ =
      (∏ v, ((k v : ℝ) - 1) / (4 * Real.pi)) * Kap k z (D.act g z) := by
    unfold qq Dat.J Kap
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, norm_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [act_apply]
    exact norm_qj hB (k v) (hk v) (D.r v g) (z v)
  unfold Dat.kt
  rw [norm_mul, mul_assoc]
  have h0 : 0 ≤ ‖qq k z (D.act g z) * D.J k g z‖ := norm_nonneg _
  rw [hQJ] at h0 ⊢
  exact mul_le_mul_of_nonneg_right (norm_Te_le D hx a g x) h0
end UpperTheory.Esk.KernelTermsInvariantLemmas
