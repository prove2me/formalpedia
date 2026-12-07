-- Prove2me | solution 1 for GlobalTheory.ArchUniqStd.schrF_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:32.367527+00:00
-- url     : https://prove2.me/submissions/4c12e1fe-7a8f-41c3-90bd-087d2c27739a

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_15.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesSchwartzReal
import Definitions.hex_14.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzVanishingDecompositionStatement
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzHadamardLemma
import Theorems.hex_5a.hex_a2.Thm_GlobalTheory_SchOp_sch_schwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
noncomputable section
open GlobalTheory GlobalTheory.ArchUniqStd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ArchUniqStd
theorem _root_.solution [FiniteDimensional ℝ V] {P : V → V → ℝ} (h : IsPairing P) (w : V × V) (f : 𝓢(V, ℂ)) :
    ∃ g : 𝓢(V, ℂ), ⇑g = schrF P w ⇑f := by
  obtain ⟨g, hg⟩ := GlobalTheory.SchOp.sch_schwartz (bil h) w.1 w.2 f
  exact ⟨g, hg⟩
end GlobalTheory.ArchUniqStd
