-- Prove2me | solution 1 for GlobalTheory.CuspRep.isCsd_ofChar_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:54.793278+00:00
-- url     : https://prove2.me/submissions/cbb56f94-0b70-4c64-ad9b-13330e6a5340

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Theorems.hex_c6.hex_24.Thm_GlobalTheory_CuspRep_NormTriv_isCsd_of_norm
import Theorems.hex_60.hex_8a.Thm_GlobalTheory_CuspRep_NormTriv_etaFin_norm
import Theorems.hex_6f.hex_84.Thm_GlobalTheory_CuspRep_NormTriv_etaInf_norm
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.Mem.Chr
open GlobalTheory.FrobDense
open GlobalTheory.CuspRep.NormTriv
namespace GlobalTheory.CuspRep
theorem _root_.solution : ∀ {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (χ : HChar H.E),
    (χ.TrivOn H.F ∨ χ.ResEta H.F) → haveI := host_isCMField H; (CG.ofChar χ).IsCsd := by
  intro R H χ h
  have := host_isCMField H
  obtain ⟨-, -, -, hr, -⟩ := GlobalTheory.Mem.HostCM.host_cm R H
  refine isCsd_of_norm χ fun k t ht => ?_
  rcases h with h | h
  · exact ⟨fun p => h.1 p t, fun w => h.2 w t⟩
  · exact ⟨fun p => (h.1 p t).trans (etaFin_norm hr ht p), fun w => (h.2 w t).trans (etaInf_norm ht w)⟩
end GlobalTheory.CuspRep
