-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.finite_class_locally_C1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:44:14.168004+00:00
-- url     : https://prove2.me/submissions/4f1a2fb3-f855-4b55-a725-479ab2002598

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_08.hex_0d.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_loc_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : ℝ} {m : ℕ} {F : Mat k r → E}
    (hF : InCC A (m + 1) F) {g : Mat k r} (hg : g ∈ GV k r) : Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.Loc 1 F g := by
  obtain ⟨b, hb⟩ := hF
  obtain ⟨U, f', hU, hgU, hc, he⟩ := hb.1 g hg
  refine Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.loc_mono (m' := ((m + 1 : ℕ) : ℕ∞)) ?_ ⟨U, f', hU, hgU, hc, he⟩
  exact_mod_cast Nat.le_add_left 1 m
end Formalism.FourierDecayAlt.P.JCx4
