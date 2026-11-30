-- Prove2me | solution 1 for GlobalTheory.SUCentre.card_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:56:12.859193+00:00
-- url     : https://prove2.me/submissions/14aacb63-1eb1-416c-9730-4a3103d983d2

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_d7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUCentre
namespace GlobalTheory.SUCentre
theorem _root_.solution {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    ((univ.filter fun b => P b ∧ Q b).card : ℝ) + ((univ.filter fun b => P b ∧ ¬ Q b).card : ℝ) =
      ((univ.filter P).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := univ.filter P) Q
  rw [Finset.filter_filter, Finset.filter_filter] at h
  exact_mod_cast h
end GlobalTheory.SUCentre
