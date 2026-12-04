-- Prove2me | solution 1 for GlobalTheory.FunObj.NormLevel.absNorm_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:11:51.365918+00:00
-- url     : https://prove2.me/submissions/1f170b89-c5f5-4329-8fdf-f1f7fdcdfb38

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_16.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormEqUnderOfIdemAt
import Theorems.hex_01.hex_94.Thm_GlobalTheory_FunObj_NormLevel_absNorm_eq_under_of_idemAt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.NormLevel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type} {L : LevCh D T}
open Classical
namespace GlobalTheory.FunObj.NormLevel
theorem _root_.solution (P : Places L) {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ P.S0) :
    Ideal.absNorm (P.w v).asIdeal = Ideal.absNorm v.asIdeal := by
  have hv' : v ∈ insert P.v0 (S1 D) := by
    rcases P.mem_S0_of_sum_eq.1 hv with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem h
  obtain ⟨e, he⟩ := P.w_split v hv'
  have hu : (P.w v).asIdeal.under (𝓞 D.host.F) = v.asIdeal := by
    rw [← HeightOneSpectrum.under_asIdeal, P.under_w hv]
  rw [absNorm_eq_under_of_idemAt he, hu]
end GlobalTheory.FunObj.NormLevel
