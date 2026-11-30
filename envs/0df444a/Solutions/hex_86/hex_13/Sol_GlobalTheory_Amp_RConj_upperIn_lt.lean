-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.upperIn_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:19.721665+00:00
-- url     : https://prove2.me/submissions/22d22421-211f-4649-be7e-9b18f2c48393

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_de.hex_ed.Thm_GlobalTheory_Amp_USplit_upper_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution (β : Fin r → ℕ) (x : UTin β → ℂ) (p : UTin β) : upperIn β x p.1.1.1 p.1.1.2 = x p := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, hβ⟩ := p
  unfold upperIn
  rw [upper_of_lt _ hab]
  exact dif_pos hβ
end GlobalTheory.Amp.RConj
