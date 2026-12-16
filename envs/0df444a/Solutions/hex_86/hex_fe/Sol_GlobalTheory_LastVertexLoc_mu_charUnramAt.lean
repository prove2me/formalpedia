-- Prove2me | solution 1 for GlobalTheory.LastVertexLoc.mu_charUnramAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:30:32.859864+00:00
-- url     : https://prove2.me/submissions/55a51527-6092-4cf7-b25b-ccbf170c8214

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_94.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedLocalTotalTensorFixedByInnerVertexLevel
import Definitions.hex_a4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOChiRight
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridStandardVacuumScalarEqProdLocalPlaces
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatHatStabOfHatL
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColPtInvMemStdLatIff
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GivenLevelInner
import Definitions.hex_c9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopPairSourceCharProdLocalIdeles
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitaryConjAtPlaceEqDetLatticeBasisComponent
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_91.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionSumProdLastVertexMovedEq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6c.hex_70.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_mem_S0_of_sum_eq
import Theorems.hex_91.hex_bc.Thm_GlobalTheory_CMPrimeIdele_under_cP
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_98.hex_25.Thm_GlobalTheory_FunObj_Good_natCast_mem_under
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_GoodPrimes_isConjPl_iff
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_GridPlaces_natCast_mem_under
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c9.hex_86.Thm_GlobalTheory_LFun_unrAt_iff_of_chrEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7d.hex_e3.Thm_GlobalTheory_Mem_Col2_isConjPl_iff
import Theorems.hex_0e.hex_41.Thm_GlobalTheory_RowVacScalar_notMem_S0_of_no_place_above
import Theorems.hex_05.hex_65.Thm_GlobalTheory_SeeSaw_LevelTest_charUnramAt_of
import Theorems.hex_37.hex_e2.Thm_GlobalTheory_SeeSaw_WeilLines_charUnram_mul
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.LastVertexLoc
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Matrix ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StdFrames GlobalTheory.RowVacScalar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
namespace GlobalTheory.LastVertexLoc
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) (G : GridData L sc) (t : T) (j : Fin D.R.m) {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : ∀ w ∈ locPl G t, w.under (𝓞 D.host.F) ≠ v) : GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D (L.mu t (j + 1)) v := by
  classical
  have h0 := notMem_S0_of_no_place_above G t hv
  have hQ : ∀ P ∈ L.Q t, P.under (𝓞 D.host.F) ≠ v := fun P hP => hv P (Finset.mem_union_right _ hP)
  refine GlobalTheory.SeeSaw.WeilLines.charUnram_mul (GlobalTheory.SeeSaw.LevelTest.charUnramAt_of fun w hw => ?_)
    (GlobalTheory.SeeSaw.LevelTest.charUnramAt_of fun w hw => ?_)
  · refine (GlobalTheory.LFun.unrAt_iff_of_chrEq (hL.mu0 j) w).2 ((L.C.isMu0 j).unr w fun k hk => h0 (G.pl.mem_S0_of_sum_eq.2 (.inr ?_)))
    rw [← hw, S1_mem_OmF, Good.natCast_mem_under, Good.natCast_mem_under]
    fin_cases k
    · exact .inl hk
    · exact .inr (.inl hk)
  · refine (GlobalTheory.LFun.unrAt_iff_of_chrEq (hL.xi t) w).2 ?_
    by_contra h
    rcases (hL.Q_ram t w).1 h with h | ⟨P, hP, h⟩
    · exact hQ w h hw
    · exact hQ P hP (by rw [← hw, (GlobalTheory.IdemSupport.isConjPl_iff _ _).1 h, GlobalTheory.IdemSupport.under_cP])
end GlobalTheory.LastVertexLoc
