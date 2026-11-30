-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:21:03.799389+00:00
-- url     : https://prove2.me/submissions/8656b101-aa03-46f7-8457-00d803a6c667

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_d1.hex_83.Thm_UpperTheory_Esk_KernelLevelTransform_kap_sum
import Theorems.hex_65.hex_66.Thm_UpperTheory_Esk_KernelLevelTransform_near_bd
import Theorems.hex_e2.hex_78.Thm_UpperTheory_Esk_KernelLevelTransform_tm_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hD : D.Ax) (hB : B1b) (hC : B1c) (hS : KapSum) (hI : KapInt) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) (x : Gf) :
    Continuous fun z => D.Kern k y (z, x) := by
  obtain ⟨C, hC'⟩ := kap_sum D hD hC hS k hk y
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨U, hU, hz₀, M, hM⟩ := near_bd D hD hB hC hI k hk y x z₀
  have h := continuousOn_tsum (fun γ : PG F => (tm_cont D hB k y.1 y.2 x γ.out).continuousOn)
    ((hC' ((x : Gf) : Gf ⧸ D.H) z₀).1.mul_right M) (fun γ z hz => hM z hz γ)
  exact h.continuousAt (hU.mem_nhds hz₀)
end UpperTheory.Esk.KernelLevelTransform
