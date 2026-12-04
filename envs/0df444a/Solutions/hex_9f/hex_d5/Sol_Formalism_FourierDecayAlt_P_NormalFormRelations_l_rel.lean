-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.l_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:31:16.795226+00:00
-- url     : https://prove2.me/submissions/2a0ab0fd-5d81-443b-8898-98a86c7011cf

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_4e.hex_47.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_l_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A']
  [StarModule ℂ A'] {S : Type} [Fintype S] [DecidableEq S] {r : ℕ}
omit [StarModule ℂ A] [StarModule ℂ A']
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {R : SRel A A'} {I : Set ℂ} {L : LevelData A r} {L' : LevelData A' r} (hL : FnRel R L L')
    {f : FrameData S A} {f' : FrameData S A'} (h : FrRel R I f f') (hf : IsFrame L f) (hf' : IsFrame L' f')
    {Y : ℂ} (hr : star Y = Y) (hY : Y ∈ f.inv) (hY1 : Y + 1 ∈ f.inv) : (R.mat (Ix S)).r (f.l L Y) (f'.l L' Y) := by
  rw [l_eq hf hY hY1, l_eq hf' (h.inv ▸ hY) (h.inv ▸ hY1)]
  exact SRel.mul _ (SRel.mul _ (SRel.mul _ (h.xi Y hr (h.sub hY)) (SRel.io hL.GGi))
    (SRel.mul _ h.F (h.TT Y hr 1 0))) h.Fi
end Formalism.FourierDecayAlt.P.NormalFormRelations
