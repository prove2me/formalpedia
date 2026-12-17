-- Prove2me | solution 1 for GlobalTheory.WeilAdjoint.map_unit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:54.454249+00:00
-- url     : https://prove2.me/submissions/f2227548-4c0c-4afc-a1ed-34ca0a4a20f4

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_69.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAdjointEndomorphism
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_WeilAdjoint_weilIs_adjoint
import Theorems.hex_39.hex_ca.Thm_GlobalTheory_WeilAdjoint_unitOn_injective
import Theorems.hex_eb.hex_d4.Thm_GlobalTheory_WeilAdjoint_weilIs_algHom
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_FibreUnif_unitOn_injective
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c6.hex_9f.Thm_GlobalTheory_FullSiegel_unitOn_injective
import Theorems.hex_da.hex_eb.Thm_GlobalTheory_HermAdjoint_unitOn_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b1.hex_94.Thm_GlobalTheory_LevelFibre_unitOn_injective
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_98.hex_b3.Thm_GlobalTheory_TorsionGenus_unitOn_injective
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ZH_TorusPerp_unitOn_injective
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_unitOn_injective
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilAdjoint
namespace GlobalTheory.WeilAdjoint
theorem _root_.solution {K : Type} [CommRing K] {A : Over (Sp K)} [GrpObj A] (hA : IsAbelianScheme A)
    {P : LB (A ⊗ A).left} (hP : P.IsLB) (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f']
    (h : LBIso (ev P (fst A A ≫ f) (snd A A)) (ev P (fst A A) (snd A A ≫ f'))) {k : ℤ}
    {D : Type} [CommRing D] [Algebra K D] (y : SpAlg K D ⟶ A) (φ φ' : D →ₐ[K] D)
    (hφ : spOver φ ≫ y = y ≫ f) (hφ' : spOver φ' ≫ y = y ≫ f') (U : (D ⊗[K] D)ˣ)
    (hU : Out.WeilIs (A ⊗ A) P k (T := SpAlg K (D ⊗[K] D))
      (CartesianMonoidalCategory.lift (spOver Algebra.TensorProduct.includeLeft ≫ y) 1)
      (CartesianMonoidalCategory.lift 1 (spOver Algebra.TensorProduct.includeRight ≫ y)) (unitOn U)) :
    Algebra.TensorProduct.map φ (AlgHom.id K D) U.val = Algebra.TensorProduct.map (AlgHom.id K D) φ' U.val := by
  have hB := AbelianSchemeGerms.isAbelianScheme_tensor A A hA hA
  have l : ∀ a b : D →ₐ[K] D, spOver (Algebra.TensorProduct.map a b) ≫
      spOver (Algebra.TensorProduct.includeLeft : D →ₐ[K] D ⊗[K] D) ≫ y =
      spOver (Algebra.TensorProduct.includeLeft : D →ₐ[K] D ⊗[K] D) ≫ spOver a ≫ y := fun a b => by
    rw [← Category.assoc, ← Category.assoc, spOver_comp, spOver_comp, Algebra.TensorProduct.map_comp_includeLeft]
  have r : ∀ a b : D →ₐ[K] D, spOver (Algebra.TensorProduct.map a b) ≫
      spOver (Algebra.TensorProduct.includeRight : D →ₐ[K] D ⊗[K] D) ≫ y =
      spOver (Algebra.TensorProduct.includeRight : D →ₐ[K] D ⊗[K] D) ≫ spOver b ≫ y := fun a b => by
    rw [← Category.assoc, ← Category.assoc, spOver_comp, spOver_comp, Algebra.TensorProduct.map_comp_includeRight]
  have e := weilIs_adjoint hA hP f f' h (spOver Algebra.TensorProduct.includeLeft ≫ y)
    (spOver Algebra.TensorProduct.includeRight ≫ y)
    (weilIs_algHom hB hP (Algebra.TensorProduct.map φ (AlgHom.id K D))
      (by rw [comp_lift, MonObj.comp_one, l, hφ, Category.assoc])
      (by rw [comp_lift, MonObj.comp_one, r, spOver_id, Category.id_comp]) hU)
    (weilIs_algHom hB hP (Algebra.TensorProduct.map (AlgHom.id K D) φ')
      (by rw [comp_lift, MonObj.comp_one, l, spOver_id, Category.id_comp])
      (by rw [comp_lift, MonObj.comp_one, r, hφ', Category.assoc]) hU)
  exact congrArg Units.val (unitOn_injective e)
end GlobalTheory.WeilAdjoint
