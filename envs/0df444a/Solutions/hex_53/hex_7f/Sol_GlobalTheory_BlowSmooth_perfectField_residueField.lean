-- Prove2me | solution 1 for GlobalTheory.BlowSmooth.perfectField_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T05:41:17.204297+00:00
-- url     : https://prove2.me/submissions/26d60d1c-dfd8-4b82-8d27-29ad46d13416

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_b5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartAtSiegelBlowupPointStatement
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartCentreIsCompletedEtaleLocalMapStatement
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreFieldStatement
import Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIsEtaleCompletion
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_3a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSurjectiveOfIsCplAt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionBlowup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Mum_ClosureDescent_Fib_exists
import Theorems.hex_7f.hex_dc.Thm_GlobalTheory_Pat_PhiFin_of_surjective
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped TensorProduct
open GlobalTheory GlobalTheory.BlowSmooth
namespace GlobalTheory.BlowSmooth
theorem _root_.solution {o : Type} [CommRing o] [IsDedekindDomain o] [CharZero o] [Algebra.FiniteType ℤ o]
    (q : Ideal o) [q.IsPrime] : PerfectField q.ResidueField := by
  obtain ⟨p, hp⟩ := CharP.exists q.ResidueField
  rcases CharP.char_is_prime_or_zero q.ResidueField p with h | rfl
  · have : Fact p.Prime := ⟨h⟩
    have hq : q ≠ ⊥ := by
      rintro rfl
      have h1 : algebraMap o (⊥ : Ideal o).ResidueField (p : o) = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero _ p
      rw [Ideal.algebraMap_residueField_eq_zero, Ideal.mem_bot] at h1
      exact h.ne_zero (Nat.cast_eq_zero.1 h1)
    have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hq
    have : Algebra.FiniteType ℤ q.ResidueField :=
      Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom ℤ o q.ResidueField)
        (Ideal.algebraMap_residueField_surjective q)
    let _ : Algebra (ZMod p) q.ResidueField := ZMod.algebra _ p
    have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := q.ResidueField) (RingHom.ext_int _ _)
    have : Algebra.FiniteType (ZMod p) q.ResidueField := .of_restrictScalars_finiteType ℤ _ _
    have : Module.Finite (ZMod p) q.ResidueField := finite_of_finite_type_of_isJacobsonRing _ _
    exact Algebra.IsAlgebraic.perfectField (ZMod p)
  · have : CharZero q.ResidueField := CharP.charP_to_charZero _
    infer_instance
end GlobalTheory.BlowSmooth
