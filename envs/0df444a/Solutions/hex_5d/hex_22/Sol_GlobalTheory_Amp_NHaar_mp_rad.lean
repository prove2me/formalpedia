-- Prove2me | solution 1 for GlobalTheory.Amp.NHaar.mp_rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:46:42.235889+00:00
-- url     : https://prove2.me/submissions/4e05121b-7c8a-4e3b-9ada-549e46af7f87

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
import Theorems.hex_09.hex_06.Thm_GlobalTheory_Amp_NHaar_coord_zero
import Theorems.hex_a5.hex_01.Thm_GlobalTheory_Amp_NHaar_pOf_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2e.hex_15.Thm_GlobalTheory_T_unipotent_levi_radical_coords_homeomorph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NHaar
namespace GlobalTheory.Amp.NHaar
theorem _root_.solution (k r : ℕ) (q0 : PPar k r) :
    ∃ g : PPar k r → PPar k r, MeasurePreserving g volume volume ∧ ∀ q, pOf k r q0 * pOf k r q = pOf k r (g q) := by
  obtain ⟨-, hΦ, c, hc, hcΦ⟩ := GlobalTheory.T.unipotent_levi_radical_coords_homeomorph k r
  choose v hv using pOf_mul k r q0
  have hvm : Continuous v := by
    have : v = fun B => (c (pOf k r q0 * coord k r (0, (B, 0)))).2.2 := by
      funext B
      rw [coord_zero, hv, ← coord_zero, hcΦ, add_zero]
    rw [this]
    have h2 : Continuous fun B : Fin r → Fin (k + 1) → ℂ => coord k r (0, (B, 0)) :=
      hΦ.comp (by fun_prop)
    exact (hc.comp (continuous_const.matrix_mul h2)).snd.snd
  refine ⟨fun q => (q0.1 + q.1, v q.1 + q.2), ?_, fun q => hv q.1 q.2⟩
  have hI : (volume : Measure ((UT r → ℂ) × (Fin r → ℝ))).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant
  exact (measurePreserving_add_left volume q0.1).skew_product (g := fun B st => v B + st)
    (Continuous.measurable (by fun_prop))
    (Filter.Eventually.of_forall fun B => (measurePreserving_add_left volume (v B)).map_eq)
end GlobalTheory.Amp.NHaar
