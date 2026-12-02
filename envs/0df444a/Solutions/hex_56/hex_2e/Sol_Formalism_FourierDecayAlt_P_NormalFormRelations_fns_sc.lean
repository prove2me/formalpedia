-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.fns_sc
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:54:52.704217+00:00
-- url     : https://prove2.me/submissions/1ac0fc27-13ee-430b-babb-385177712909

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) {f : MA.A P (MA.DQ P)} (hf : f ∈ L.fns) :
    ∃ w, f = MA.sc P (MA.DQ P) w  := by
  obtain ⟨_, _, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hG, hGi, _⟩ := hM
  rcases hf with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | hS)
  · exact ⟨_, by rw [hc]; rfl⟩
  · exact ⟨_, by rw [hci]; rfl⟩
  · exact ⟨_, by rw [hcb]; rfl⟩
  · exact ⟨_, by rw [hcbi]; rfl⟩
  · rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [hz]; rfl⟩
    · exact ⟨_, by rw [hzi]; rfl⟩
    · exact ⟨_, by rw [hzb]; rfl⟩
    · exact ⟨_, by rw [hzbi]; rfl⟩
    · exact ⟨_, by rw [hG]; rfl⟩
    · exact ⟨_, by rw [hGi]; rfl⟩

