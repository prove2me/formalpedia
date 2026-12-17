-- Prove2me | solution 1 for GlobalTheory.IsogenyQuasiInverse.flat_surjective_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:58:54.185793+00:00
-- url     : https://prove2.me/submissions/c17a814b-2d5b-429d-8640-42ae6b5b138d

import Mathlib
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePoints
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RingHomFlatCodescendsAlongFaithfullyFlat
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveGeomFibre
import Theorems.hex_48.hex_b7.Thm_GlobalTheory_IsogenyQuasiInverse_isIntegral_left
import Theorems.hex_c8.hex_61.Thm_GlobalTheory_IsogenyQuasiInverse_apply_genericPoint
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_21.hex_57.Thm_GlobalTheory_FiniteEndFlat_apply_genericPoint
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_c1.hex_a8.Thm_GlobalTheory_PrimVan_isIntegral_left
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a6.hex_96.Thm_GlobalTheory_SS_flat_of_isDominant_grpHom
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open CategoryTheory.Limits
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IsogenyQuasiInverse
namespace GlobalTheory.IsogenyQuasiInverse
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (A B : Over (Sp K))
    [GrpObj A] [GrpObj B] (g : ℕ) (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
    (hAg : SmoothOfRelativeDimension g A.hom) (hBg : SmoothOfRelativeDimension g B.hom)
    (f : A ⟶ B) [IsMonHom f] [LocallyQuasiFinite f.left] : Flat f.left ∧ Surjective f.left := by
  have := isIntegral_left A hA
  have := isIntegral_left B hB
  have := hA.proper
  have := hB.proper
  have := hA.smooth
  have := hB.smooth
  have : IsProper (f.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : IsProper f.left := IsProper.of_comp _ B.hom
  have hξ := apply_genericPoint A B g hAg hBg f
  have hd : DenseRange f.left := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro y
    exact ((genericPoint_specializes y).mem_closed isClosed_closure (subset_closure ⟨_, hξ⟩))
  have : IsDominant f.left := ⟨hd⟩
  refine ⟨SS.flat_of_isDominant_grpHom K A B f, ⟨fun y => ?_⟩⟩
  have hc : IsClosed (Set.range f.left) := f.left.isClosedMap.isClosed_range
  exact (genericPoint_specializes y).mem_closed hc ⟨_, hξ⟩
end GlobalTheory.IsogenyQuasiInverse
