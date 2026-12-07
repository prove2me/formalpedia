-- Prove2me | solution 2 for GlobalTheory.LevKFrame.levK_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:57.239392+00:00
-- url     : https://prove2.me/submissions/da5ea5b7-7c3b-4e59-8f36-c21a575e45e9

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_52.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmHostFractionalIdealPartitionOfUnityStatement
import Definitions.hex_12.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportOfPolarisationIdealTimesLatticeStatement
import Definitions.hex_b7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdelicMemFrameStabilizerOfLatticeTransportStatement
import Definitions.hex_25.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecSubMemLatticeCompletionOfLatticeStatement
import Definitions.hex_bb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportCongruenceOfFrameVectorsStatement
import Definitions.hex_83.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceModPrimeOfPolarisationIdealTimesLatticStatement
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeReductionEqOneOfCompletionCongruenceStatement
import Definitions.hex_e4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionTrivialOfConjugatePlaceSelfDualStatement
import Definitions.hex_c8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugatePlaceCmFieldStatement
import Definitions.hex_be.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianThetaLevelGroupStabilizesSelfDualLattic
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b1.hex_be.Thm_GlobalTheory_T_congruenceModPrime_of_polarisationIdealTimesLattice
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_T_exists_conjugatePlace_cmField
import Theorems.hex_08.hex_9c.Thm_GlobalTheory_T_finiteAdelic_mem_frameStabilizer_of_latticeTransport
import Theorems.hex_5c.hex_e8.Thm_GlobalTheory_T_latticeTransport_congruence_of_frameVectors
import Theorems.hex_c3.hex_9c.Thm_GlobalTheory_T_latticeTransport_of_polarisationIdealTimesLattice
import Theorems.hex_d1.hex_70.Thm_GlobalTheory_T_lattice_reduction_eq_one_of_completion_congruence
import Theorems.hex_31.hex_b3.Thm_GlobalTheory_T_mulVec_sub_mem_latticeCompletion_of_lattice
import Theorems.hex_c9.hex_bf.Thm_GlobalTheory_T_reductionTrivial_of_conjugatePlace_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevKFrame
namespace GlobalTheory.LevKFrame
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (Lv : GlobalTheory.SW.Level C.X) (ΛT : Lt D.host.E T.rank), IsSelfDualC T ΛT → IsAA C.X.Λ ΛT → ∀ βT : GL (Fin T.rank) (Lev.EAf D), Formalism.L2.DIV.IsFrame βT ΛT → ∀ Pg : Finset (Formalism.L2.DIV.Pl D.host.E), (∀ PP ∈ Pg, Lv.𝔪 ≤ conjI PP.asIdeal) → (∀ κ ∈ Lv.J, ∀ κ' : Matrix (Fin T.rank) (Fin T.rank) (𝓞 D.host.E), κ'.map (Ideal.Quotient.mk Lv.𝔪) = (κ : Matrix (Fin T.rank) (Fin T.rank) (𝓞 D.host.E ⧸ Lv.𝔪)) → ∀ PP ∈ Pg, ∀ i j, κ' i j - (1 : Matrix (Fin T.rank) (Fin T.rank) (𝓞 D.host.E)) i j ∈ conjI PP.asIdeal) → ∀ (k : GA D T) (κ : Lv.J), C.LevK Lv k κ → Lev.finE T k ∈ Formalism.L2.DIV.St βT ∧ ∀ PP ∈ Pg, Formalism.L2.DIV.redFn βT PP (Lev.finE T k) = 1 := by
  intro D S T C Lv ΛT hsd hAA βT hfr Pg hPg hJ k κ hk
  obtain ⟨-, hmov, κ', hκ', hc⟩ := hk
  have hmovT := GlobalTheory.T.latticeTransport_of_polarisationIdealTimesLattice D C.X.Λ ΛT (fmt T k) hAA hmov
  have hSt := GlobalTheory.T.finiteAdelic_mem_frameStabilizer_of_latticeTransport D T ΛT βT hfr k hmovT
  refine ⟨hSt, fun PP hPP => ?_⟩
  obtain ⟨PP', hPP', hcj⟩ := GlobalTheory.T.exists_conjugatePlace_cmField D PP
  have hI : ∀ i j, κ' i j - (1 : Matrix (Fin T.rank) (Fin T.rank) (𝓞 D.host.E)) i j ∈ PP'.asIdeal := by
    rw [hPP']; exact hJ κ κ.2 κ' hκ' PP hPP
  have h1 := GlobalTheory.T.latticeTransport_congruence_of_frameVectors D C.X.Λ Lv.β Lv.𝔪 PP'.asIdeal Lv.β_mem Lv.β_span (hPP' ▸ hPg PP hPP) (fmt T k) κ' hI hmov hc
  have h2 := GlobalTheory.T.mulVec_sub_mem_latticeCompletion_of_lattice D C.X.Λ (PP'.asIdeal • C.X.Λ) (fmt T k) h1
  obtain ⟨b, hb, h3⟩ := GlobalTheory.T.congruenceModPrime_of_polarisationIdealTimesLattice D C.X.Λ ΛT PP'.asIdeal PP'.isPrime hAA (fmt T k) h2
  have h4 := GlobalTheory.T.lattice_reduction_eq_one_of_completion_congruence D T ΛT βT hfr k hSt PP' b hb h3
  exact GlobalTheory.T.reductionTrivial_of_conjugatePlace_selfDual D T ΛT hsd βT hfr k hSt PP PP' hcj h4
end GlobalTheory.LevKFrame
