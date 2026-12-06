-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.cptDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:18.294097+00:00
-- url     : https://prove2.me/submissions/62b40c01-0aff-48ba-a0ca-72603da484fa

import Definitions.hex_4f.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_RatVecCountable
import Definitions.hex_a1.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousPhz
import Definitions.hex_a8.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ParabolicUnipotents
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_92.hex_19.Thm_GlobalTheory_IsAEOrbitSection_measure_eq
import Theorems.hex_de.hex_cc.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_addFD_of_cover__fd331cf4c433
import Theorems.hex_7a.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_ratVec_cocompact
import Theorems.hex_25.hex_c3.Thm_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_ratVec_countable
import Theorems.hex_0a.hex_b1.Thm_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_ratVec_discrete
import Theorems.hex_37.hex_06.Thm_PositivityTheory_SiegelWeilFormula_kfour_nA_top
import Theorems.hex_ba.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_kfour_nF_cocompact
import Theorems.hex_9a.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_kfour_sigma_sigma_of_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act
open ComplexParameterFamilyContinuity
namespace PositivityTheory.SiegelWeilFormula.Act
theorem _root_.solution : CptDom := by
  intro F E _ _ _ _ _ σ d
  refine ⟨fun nb lam 𝓖 h => ?_, fun L uM ν 𝓤 h => ?_⟩
  · have hσ := kfour.sigma_sigma_of_good d.ok.good
    obtain ⟨hlc, hsc, ht2, hbo⟩ := kfour.nA_top hσ d.ok.frame
    obtain ⟨K, hK, hc⟩ := kfour.nF_cocompact hσ d.ok.frame
    obtain ⟨hnb, hlam, hfd, h1⟩ := h
    obtain ⟨𝓖₀, hfd₀, hcpt⟩ := addFD_of_cover' (nF σ d.Y d.b) hK hc lam
    exact ⟨𝓖₀, ⟨hnb, hlam, hfd₀, by rw [← h1]; exact hfd₀.measure_eq hfd⟩, hcpt⟩
  · obtain ⟨hfr, hν, hfd, h1⟩ := h
    haveI : DiscreteTopology L.ratV := ratVec_discrete (F := F) (E := E) L.n
    haveI : Countable L.ratV := ratVec_countable (F := F) (E := E) L.n
    obtain ⟨K, hK, hc⟩ : ∃ K : Set (Fin L.n → AE F E), IsCompact K ∧ ∀ v, ∃ γ ∈ L.ratV, γ + v ∈ K :=
      ratVec_cocompact (F := F) (E := E) L.n
    obtain ⟨𝓤₀, hfd₀, hcpt⟩ := addFD_of_cover' L.ratV hK hc ν
    exact ⟨𝓤₀, ⟨hfr, hν, hfd₀, by rw [← h1]; exact hfd₀.measure_eq hfd⟩, hcpt⟩
end PositivityTheory.SiegelWeilFormula.Act
