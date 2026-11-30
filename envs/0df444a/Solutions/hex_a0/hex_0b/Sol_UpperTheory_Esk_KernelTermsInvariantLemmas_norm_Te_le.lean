-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.norm_Te_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:05.742823+00:00
-- url     : https://prove2.me/submissions/11bec95c-baf6-4043-a45b-bc64bb1721b1

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_a0.hex_4f.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_ee_le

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
theorem _root_.solution (hx : D.Ax) (a : ι → Gf) (γ : GL (Fin 2) F) (x : Gf) : ‖D.Te a γ x‖ ≤ Fintype.card ι := by
  unfold Dat.Te
  calc ‖∑ i, D.ee (x⁻¹ * (D.j γ)⁻¹ * x * a i)‖ ≤ ∑ i : ι, ‖D.ee (x⁻¹ * (D.j γ)⁻¹ * x * a i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => norm_ee_le D hx _
    _ = (Fintype.card ι : ℝ) := by simp
end UpperTheory.Esk.KernelTermsInvariantLemmas
