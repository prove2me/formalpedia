-- Prove2me | solution 1 for GlobalTheory.FreeCoh.freeH_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:30:44.324641+00:00
-- url     : https://prove2.me/submissions/f9db56b8-9a25-47cb-9a5c-5307136c0e5a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_de.hex_1b.Thm_GlobalTheory_FreeCoh_pow_mul_mem_nhds
import Theorems.hex_78.hex_62.Thm_GlobalTheory_FreeCoh_free_and_tensIso_gal
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CoefInt_integers_laws
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_ea.hex_3a.Thm_GlobalTheory_LocalIntegers_goodO_integers
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_T_card_H1_local_euler_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
open GlobalTheory.TopSteps
namespace GlobalTheory.FreeCoh
theorem _root_.solution : Formalism.GaloisCohomology.LocalFinitenessK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Vanish → S.FreeH := by
  intro _ hE l _ P S hV
  obtain ⟨hS, hT, -⟩ := S.hyp
  obtain ⟨_, -, -, hA, hF, hfr⟩ := GlobalTheory.CoefInt.integers_laws l S.LL
  obtain ⟨-, -, -, hR, hO⟩ := GlobalTheory.LocalIntegers.goodO_integers l S.LL
  obtain ⟨_, -, hl⟩ := GlobalTheory.FinExtIntegers.dvr_complete S.LL
  exact free_and_tensIso_gal S.Γ hS.2.2.2.2.2 hA hF hO (pow_mul_mem_nhds S.LL _ hS.2.2.2.2.2) hT.2.2.1.1 hl
    hV.1 hV.2 hT.1 hS.2.2.1 (fun M _ _ _ π => GlobalTheory.T.card_H1_local_euler_formula hE l S.K _ M π)
end GlobalTheory.FreeCoh
