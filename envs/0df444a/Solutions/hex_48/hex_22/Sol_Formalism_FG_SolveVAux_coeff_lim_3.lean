-- Prove2me | solution 3 for Formalism.FG.SolveVAux.coeff_lim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:05.660918+00:00
-- url     : https://prove2.me/submissions/98ec6ab7-4e3b-45b5-9d56-b93044584b3c

import Definitions.hex_88.hex_b8.Def_Formalism_FormalGroupWitt_SubstInjectiveV
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u v w
open Formalism Formalism.FG Formalism.FG.SolveVAux
open MvPowerSeries
variable {R : Type u} [CommRing R] {ι : Type v} [Finite ι] {τ : Type w}
variable {G : ι → MvPowerSeries τ R} {g : ι → MvPowerSeries ι R}
theorem solution (d : τ →₀ ℕ) (i : ι) :
    coeff d (lim G g i) = coeff d (seq G g (d.degree + 1) i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold lim; try unfold seq; first | rfl | omega | ring | norm_num | simp_all | grind)
