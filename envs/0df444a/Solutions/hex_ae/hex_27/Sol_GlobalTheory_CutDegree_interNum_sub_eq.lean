-- Prove2me | solution 1 for GlobalTheory.CutDegree.interNum_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:44:00.817759+00:00
-- url     : https://prove2.me/submissions/25ae4086-e4f4-44ff-8ba7-5e8685e4c4cc

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_6d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkOfSmoothLocal
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Theorems.hex_30.hex_8e.Thm_GlobalTheory_interNum_cokernel
import Theorems.hex_fe.hex_b5.Thm_GlobalTheory_interNum_congr
import Theorems.hex_59.hex_fc.Thm_GlobalTheory_isNoetherian_of_isProjOver
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.Twist RingTheory.Sequence
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Adelic
open GlobalTheory GlobalTheory.CutDegree
variable {X : Scheme.{0}} {L : LB X}
variable {k : Type} [Field k] (f : X ⟶ Sp k)
namespace GlobalTheory.CutDegree
theorem _root_.solution (hf : IsProjOver f) {F G : X.Modules} [IsFiniteQC F] [IsFiniteQC G] (φ : G ⟶ F) {d : ℕ}
    {P : Fin d → LB X} (hP : ∀ i, (P i).IsLB) :
    letI := algebraΓOfHom f
    interNum k F P - interNum k G P = interNum k (cokernel φ) P - interNum k (kernel φ) P := by
  letI := algebraΓOfHom f
  have := isNoetherian_of_isProjOver hf
  have fin : ∀ (H : X.Modules) [IsFiniteQC H], FiniteCohTwists k H := fun H _ =>
    finiteCohTwists_of_isProjOver (fun _ => rfl) H hf
  have h₁ := interNum_cokernel (kernel.ι φ) hP (fin _) (fin _)
  have h₂ := interNum_cokernel (kernel.ι (cokernel.π φ)) hP (fin _) (fin _)
  have e₁ : cokernel (kernel.ι φ) ≅ kernel (cokernel.π φ) := Abelian.coimageIsoImage φ
  have e₂ : cokernel (kernel.ι (cokernel.π φ)) ≅ cokernel φ :=
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (cokernel.π φ)))
  rw [interNum_congr k e₁] at h₁
  rw [interNum_congr k e₂] at h₂
  omega
end GlobalTheory.CutDegree
