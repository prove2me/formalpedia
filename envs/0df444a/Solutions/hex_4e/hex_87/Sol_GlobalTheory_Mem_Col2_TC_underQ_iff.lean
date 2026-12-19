-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.underQ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T08:17:12.490219+00:00
-- url     : https://prove2.me/submissions/4b970322-69bf-442e-9f82-b1bfb0938201

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsChainDataWithBasePointsStatement
import Definitions.hex_c8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainsLevelStructureCompatibleAtLevelPrimeStatement
import Definitions.hex_8e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleLayerCompatibilitiesOfXPrimeStatement
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_2e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsStandardChainData
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_af.hex_56.Thm_Formalism_L2_Col_mem_QE
import Theorems.hex_ef.hex_fa.Thm_GlobalTheory_Mem_Col2_under_eq_iff
import Theorems.hex_ae.hex_fe.Thm_GlobalTheory_Mem_ReadTwist_mem_qprime_iff
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_NormOneUnit_mem_QE
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_01.hex_4c.Thm_GlobalTheory_TwistPlaces_mem_QE_iff
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_TwistPlaces_under_eq_iff
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions _root_.Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution {B : Base} {X : PreX B.toPre} {I : TC B X} (hI : I.Ok) (a : I.ι) (v : HeightOneSpectrum (𝓞 B.host.F)) :
    I.UnderQ a v ↔ ∃ w ∈ Formalism.L2.Host.aboveF (L := B.host.E) B.host.F v, ¬ (I.xi a).UnrAt w := by
  have hq := GlobalTheory.Mem.ReadTwist.mem_qprime_iff (hI.xi_reads a) v
  have hab : ∀ w : HeightOneSpectrum (𝓞 B.host.E), w ∈ Formalism.L2.Host.aboveF (L := B.host.E) B.host.F v ↔ w.under (𝓞 B.host.F) = v := fun w => by
    unfold Formalism.L2.Host.aboveF
    rw [Set.Finite.mem_toFinset]
    rfl
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨w, hw, hu⟩ := hq.1 ((GlobalTheory.TwistPlaces.mem_QE_iff hI.sel_ok (I.tup a)).1 hP).1
    exact ⟨w, (hab w).2 hw, hu⟩
  · rintro ⟨w, hw, hu⟩
    have hv := hq.2 ⟨w, (hab w).1 hw, hu⟩
    exact ⟨I.sel v, (Formalism.L2.Col.mem_QE I.sel (I.tup a) _).2 ⟨v, hv, rfl⟩, GlobalTheory.TwistPlaces.under_eq_iff.2 (hI.sel_ok v)⟩
end GlobalTheory.Mem.Col2.TC
