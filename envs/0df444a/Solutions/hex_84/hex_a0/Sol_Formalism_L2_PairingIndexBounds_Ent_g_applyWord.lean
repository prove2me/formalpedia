-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.g_applyWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:10:06.255641+00:00
-- url     : https://prove2.me/submissions/d56b4b36-a5cb-419c-822d-b5da773738d1

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_76.hex_d7.Thm_Formalism_L2_PairingIndexBounds_Ent_g_rowDiv_shift
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_PairingIndexBounds_Ent_g_of_rowW
import Theorems.hex_3b.hex_1b.Thm_Formalism_GradedWeylDivisibility_hwRowWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {r : ℕ} (ht : Fin r → ℤ)
variable {ht}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (R : Type) [CommRing R] {n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν)
    (w : List (Fin r × Fin r × ℕ)) :
    ∃ z : ℤ, IsWeightedHomogeneous (htW ht n) (applyWord R w (hw R hn ν)) z := by
  induction w with
  | nil => exact ⟨_, g_of_rowW (hwRowWeight R r n hn ν hν)⟩
  | cons x w ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, g_rowDiv_shift R z x.1 x.2.1 x.2.2 _ hz⟩
end Formalism.L2.PairingIndexBounds.Ent
