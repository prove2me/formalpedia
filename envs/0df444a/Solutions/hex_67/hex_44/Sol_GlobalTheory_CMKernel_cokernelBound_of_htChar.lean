-- Prove2me | solution 1 for GlobalTheory.CMKernel.cokernelBound_of_htChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:04:10.379546+00:00
-- url     : https://prove2.me/submissions/5d5ec5e4-3d6a-4170-9073-d34797c67d25

import Mathlib
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamily
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesOfIsotropic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_c7.hex_20.Thm_GlobalTheory_HTLat_weilChar_surjective_and_map_range_al
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM GlobalTheory.PointSig GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMKernel
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [hO : Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
variable (P : Point ℓ v O Λ)
namespace GlobalTheory.CMKernel
theorem _root_.solution (h : HTChar ℓ v P.Gt) : CokernelBound P := fun f => by
  have h1 : v (algebraMap O C (ℓ : O)) ^ (ℓ - 1) ≤ v (ℓ : C) := by
    have hle := P.integers.map_le_one (ℓ : O)
    rw [map_natCast] at hle ⊢
    exact pow_le_of_le_one zero_le hle (by have := (Fact.out : ℓ.Prime).two_le; omega)
  have h2 := h (ℓ : O) h1 f.1 f.2
  rw [← (weilChar_surjective_and_map_range_al ℓ C v O Λ P).2] at h2
  obtain ⟨t, ht, e⟩ := h2
  rw [sq, mul_smul, ← show t = (ℓ : O) • f from Subtype.ext e]
  exact Submodule.smul_mem _ _ ht
end GlobalTheory.CMKernel
