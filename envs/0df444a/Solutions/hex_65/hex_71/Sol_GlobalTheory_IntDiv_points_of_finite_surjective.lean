-- Prove2me | solution 1 for GlobalTheory.IntDiv.points_of_finite_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:30.796259+00:00
-- url     : https://prove2.me/submissions/69fc6407-dd81-489a-833b-e5633e5f18e1

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionApplyEqOfIsAlgClosed
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RingHomFlatCodescendsAlongFaithfullyFlat
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfFlatFibresDvr
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_aa.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericFlatnessScheme
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Theorems.hex_9d.hex_77.Thm_GlobalTheory_IntDiv_comp_mulA
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d3.hex_e6.Thm_GlobalTheory_GeomSurj_exists_lift_of_surjective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.IntDiv
namespace GlobalTheory.IntDiv
theorem _root_.solution {S : Scheme.{0}} (B : Over S) [GrpObj B] (n : ℕ)
    [IsFinite (mulA B n).left] [Surjective (mulA B n).left] {K : Type} [Field K] [IsAlgClosed K] (t : Sp K ⟶ S) :
    Finite {x : Over.mk t ⟶ B // x ^ n = 1} ∧ ∀ x : Over.mk t ⟶ B, ∃ y, y ^ n = x := by
  constructor
  · let e : Sp K ⟶ B.left := (1 : Over.mk t ⟶ B).left
    let g := pullback.snd (mulA B n).left e
    have hfin : Finite ↥(pullback (mulA B n).left e) := by
      have := g.finite_preimage_singleton (IsLocalRing.closedPoint K)
      refine Set.finite_univ_iff.mp (this.subset fun z _ => ?_)
      exact Subsingleton.elim (α := PrimeSpectrum K) _ _
    have hx : ∀ x : {x : Over.mk t ⟶ B // x ^ n = 1}, x.1.left ≫ (mulA B n).left = 𝟙 _ ≫ e := fun x => by
      rw [Category.id_comp, ← Over.comp_left, comp_mulA, x.2]
    refine Finite.of_injective (β := ↥(pullback (mulA B n).left e))
      (fun x => pullback.lift x.1.left (𝟙 (Sp K)) (hx x) (IsLocalRing.closedPoint K)) fun a b h => ?_
    have := ext_of_apply_closedPoint_eq (K := K) g (pullback.lift_snd _ _ (hx a)) (pullback.lift_snd _ _ (hx b)) h
    refine Subtype.ext (Over.OverMorphism.ext ?_)
    exact (pullback.lift_fst _ _ (hx a)).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) this).trans (pullback.lift_fst _ _ (hx b)))
  · intro x
    obtain ⟨y, hy⟩ := GeomSurj.exists_lift_of_surjective (mulA B n).left x.left
    refine ⟨Over.homMk y ?_, ?_⟩
    · rw [← Over.w (mulA B n), ← Category.assoc, ← hy]; exact Over.w x
    · rw [← comp_mulA]; exact Over.OverMorphism.ext hy.symm
end GlobalTheory.IntDiv
