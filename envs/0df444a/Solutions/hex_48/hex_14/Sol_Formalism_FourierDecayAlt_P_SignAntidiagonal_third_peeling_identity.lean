-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.third_peeling_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:53:40.158936+00:00
-- url     : https://prove2.me/submissions/a7ce8c68-e587-49ea-80a7-6a2e68677f47

import Definitions.hex_de.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstPeelingMinorMemIdeal
import Definitions.hex_f1.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThirdPeelingMinorMemIdeal
import Theorems.hex_a9.hex_c6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_third_peeling_minor_mem_ideal
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_6f.hex_b0.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_succAbove_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val


section
open Matrix Finset
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
private theorem sR_eq_ps (k r j : ℕ) (hj : j ≤ r) : sR k r j hj = fun l : Fin j => ps k r l.val := by
  funext l
  apply Fin.ext
  simp only [sR, Formalism.QuantumDeterminants.esI, Fin.coe_castLE, ps_val]
private theorem sR_succAbove_eq_ps (k r m : ℕ) (hm : m + 1 ≤ r) (i : Fin (m + 1)) :
    (fun l : Fin m => sR k r (m + 1) hm (i.succAbove l)) =
      fun l : Fin m => ps k r (if l.val < i.val then l.val else l.val + 1) := by
  funext l
  apply Fin.ext
  simp only [sR, Formalism.QuantumDeterminants.esI, Fin.coe_castLE, ps_val, succAbove_val]
end Formalism.FourierDecayAlt.P.SignAntidiagonal
end

set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution : PeelingDualColumn := by
  intro A _ _ k r z' E hG m hm i ell
  rw [sR_succAbove_eq_ps, sR_eq_ps, sR_eq_ps]
  exact third_peeling_minor_mem_ideal k r z' E hG ell m i.val (by have := i.isLt; omega) hm
end Formalism.FourierDecayAlt.P.SignAntidiagonal
