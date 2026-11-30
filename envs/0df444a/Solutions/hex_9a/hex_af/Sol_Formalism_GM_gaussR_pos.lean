-- Prove2me | solution 1 for Formalism.GM.gaussR_pos
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:26:11.2543+00:00
-- url     : https://prove2.me/submissions/5c65275f-cb1f-4297-9deb-cae221b58ba8

import Definitions.hex_ba.hex_99.Def_Formalism_MahlerMeasure_StatementD
import Definitions.hex_0b.hex_04.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GaussRad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM
open Finset Polynomial
variable {K : Type} [NormedField K]
namespace Formalism.GM
theorem _root_.solution (ρ : NNReal) (hρ : 0 < ρ) (P : K[X]) (hP : P ≠ 0) : 0 < gaussR ρ P := by
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup P.support (Polynomial.support_nonempty.2 hP)
    (fun k => ‖P.coeff k‖₊ * ρ ^ k)
  unfold gaussR
  rw [hk']
  exact mul_pos (nnnorm_pos.2 (Polynomial.mem_support_iff.1 hk)) (pow_pos hρ k)
end Formalism.GM
