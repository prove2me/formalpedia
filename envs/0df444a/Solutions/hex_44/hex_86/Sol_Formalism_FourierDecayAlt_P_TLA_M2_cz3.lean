-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.cz3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:31.184712+00:00
-- url     : https://prove2.me/submissions/ef53ee60-7592-4c04-ae80-1b44f092de9f

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {a b c : A} (ha : a ∈ zfns L)
    (hb : b ∈ zfns L) (hc : c ∈ zfns L) : Cz st (a * b * c)  := by
  intro w hw
  have gen : ∀ x ∈ ({a | ∃ Y : ℂ, star Y = Y ∧ a = st.x Y} ∪ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y} : Set A),
      ∀ g ∈ Formalism.FourierDecayAlt.Fr.zfns L, Commute x g := by
    rintro x (⟨Y, _, rfl⟩ | ⟨Y, hY, _, rfl⟩) g hg
    · exact h.x_fn Y g hg
    · have u := h.x_xi Y hY
      have cx : Commute (st.x Y) g := h.x_fn Y g hg
      exact Commute.units_inv_left (u := ⟨st.x Y, st.xi Y, u.1, u.2⟩) cx
  have all : ∀ g ∈ Formalism.FourierDecayAlt.Fr.zfns L, Commute w g := by
    intro g hg
    refine Algebra.adjoin_induction (p := fun x _ => Commute x g) (fun x hx => gen x hx g hg)
      (fun z => Algebra.commute_algebraMap_left z g) (fun _ _ _ _ a b => a.add_left b)
      (fun _ _ _ _ a b => a.mul_left b) hw
  exact ((all a ha).mul_right (all b hb)).mul_right (all c hc)

