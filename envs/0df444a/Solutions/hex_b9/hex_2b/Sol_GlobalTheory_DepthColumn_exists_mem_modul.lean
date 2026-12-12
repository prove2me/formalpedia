-- Prove2me | solution 1 for GlobalTheory.DepthColumn.exists_mem_modul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:42.795727+00:00
-- url     : https://prove2.me/submissions/d718dbbb-4419-4761-94dd-6e80d3a334a0

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_10.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbeddingColumnLatticeIff
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeRowMulVecMemModulusScaledCompletion
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UpImageIntegralMatrixMemCompletedHomLattice
import Definitions.hex_3a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceFrameLatticeOfMovedLattice
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TmulOneMemIntAt
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_04.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FunctionalValuesIntegralVectorsOfIntegerVectors
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_c9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameLatticeFunctional
import Theorems.hex_20.hex_0d.Thm_GlobalTheory_DepthColumn_coe_prInt
import Theorems.hex_30.hex_d8.Thm_GlobalTheory_DepthColumn_val_eq_one
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_90.hex_cc.Thm_Formalism_FourierDecayAlt_P_S6x2_pow_mem_pow
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_BridgeLemma_val_eq_one
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_81.hex_fc.Thm_GlobalTheory_BaseIdeleTriv_val_eq_one
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_CoordCompare_val_eq_one
import Theorems.hex_07.hex_24.Thm_GlobalTheory_FinPl_SplitPt_val_eq_unif_and_unit
import Theorems.hex_4d.hex_91.Thm_GlobalTheory_FinPl_SplitPt_val_le_unif
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4c.hex_50.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeClassification_GoodShare_ne_bot
import Theorems.hex_87.hex_32.Thm_GlobalTheory_UnRep_NormOne_val_eq_one
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.DepthColumn
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.DepthColumn
theorem _root_.solution (P : Places L) {v : GlobalTheory.FinPl.Pl D} (hv : v ∈ P.S0) (p : GlobalTheory.FinPl.SplitPt D k)
    (he : Formalism.L2.NTheta.IsIdemAt p.e (P.w v)) {ϖ : k} (hϖ : valuation k ϖ < 1) :
    ∃ m ∈ P.modul sc, m ≠ 0 ∧ valuation k ϖ ^ P.depth sc v ≤ valuation k (p.pr (incA D (m : D.host.E))) := by
  classical
  have hex : ∀ u ∈ P.S0, ∃ t ∈ (P.w u).asIdeal, t ≠ 0 ∧
      (if u = v then valuation k ϖ else 1) ≤ valuation k (p.pr (incA D (t : D.host.E))) := by
    intro u hu
    split_ifs with h
    · subst h
      obtain ⟨t, ht, ht2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self (P.w u).asIdeal (P.w u).ne_bot (P.w u).isPrime.ne_top 2 le_rfl)
      obtain ⟨⟨q, hq⟩, -⟩ := GlobalTheory.FinPl.SplitPt.val_eq_unif_and_unit D k p _ he t 1 ht ht2
        fun h1 => (P.w u).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      refine ⟨t, ht, fun h0 => ht2 (h0 ▸ zero_mem _), ?_⟩
      rw [hq]
      exact GlobalTheory.FinPl.SplitPt.val_le_unif q hϖ
    · have hne : P.w u ≠ P.w v := fun e => h (by rw [← P.under_w hu, e, P.under_w hv])
      obtain ⟨t, ht, ht'⟩ := Set.not_subset.1 fun hle : ((P.w u).asIdeal : Set (𝓞 D.host.E)) ⊆ (P.w v).asIdeal =>
        hne (GlobalTheory.IdemSupport.eq_of_le hle)
      exact ⟨t, ht, fun h0 => ht' (h0 ▸ zero_mem _), (val_eq_one p he ht').ge⟩
  choose! t ht ht0 htv using hex
  refine ⟨∏ u ∈ P.S0, t u ^ P.depth sc u, Ideal.prod_mem_prod fun u hu => Ideal.pow_mem_pow (ht u hu) _,
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (ht0 u hu), ?_⟩
  rw [← coe_prInt p he, map_prod]
  push_cast
  rw [map_prod]
  calc valuation k ϖ ^ P.depth sc v = ∏ u ∈ P.S0, (if u = v then valuation k ϖ else 1) ^ P.depth sc u := by
        rw [Finset.prod_eq_single_of_mem v hv fun u _ h => by rw [if_neg h, one_pow], if_pos rfl]
    _ ≤ _ := Finset.prod_le_prod' fun u hu => by
        rw [map_pow, SubmonoidClass.coe_pow, map_pow, coe_prInt]
        exact pow_le_pow_left' (htv u hu) _
end GlobalTheory.DepthColumn
