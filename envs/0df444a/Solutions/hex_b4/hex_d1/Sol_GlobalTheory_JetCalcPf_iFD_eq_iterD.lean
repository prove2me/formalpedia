-- Prove2me | solution 1 for GlobalTheory.JetCalcPf.iFD_eq_iterD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:59.917098+00:00
-- url     : https://prove2.me/submissions/87ba4234-ebe0-47da-84b8-889d6b5d1420

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_96.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqFactorialSmulStatement
import Definitions.hex_4d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqZeroOfLongStatement
import Definitions.hex_ce.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMultisetWordsMulFactorialStatement
import Definitions.hex_e7.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingReprMulPowerSeriesStatement
import Definitions.hex_e4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCalculusStatement
import Theorems.hex_fc.hex_b7.Thm_GlobalTheory_JetCalcPf_iterD_eq
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_71.hex_48.Thm_GlobalTheory_lineDerivList_ofFn
import Theorems.hex_42.hex_f7.Thm_GlobalTheory_lineDerivList_perm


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
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical
open GlobalTheory GlobalTheory.JetCalcPf
variable {I : Type} [Fintype I] {n : ℕ}
namespace GlobalTheory.JetCalcPf
theorem _root_.solution {f : (I → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) {k : ℕ} (s : Fin k → I) (u : List I)
    (h : ∀ i, (List.ofFn s).count i = u.count i) :
    iteratedFDeriv ℂ k f 0 (fun a => (Pi.single (s a) 1 : I → ℂ)) = iterD u f 0 := by
  rw [iterD_eq, ← GlobalTheory.lineDerivList_ofFn hf]
  have hp : (List.ofFn s).Perm u := List.perm_iff_count.2 fun i => h i
  have e : List.ofFn (fun a => (Pi.single (s a) 1 : I → ℂ)) = (List.ofFn s).map fun i => (Pi.single i 1 : I → ℂ) := by
    rw [List.map_ofFn]; rfl
  rw [e]
  exact GlobalTheory.lineDerivList_perm hf (hp.map _)
end GlobalTheory.JetCalcPf
