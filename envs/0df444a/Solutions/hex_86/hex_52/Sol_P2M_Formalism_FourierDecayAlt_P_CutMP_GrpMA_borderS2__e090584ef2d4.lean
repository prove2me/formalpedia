-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_GrpMA_borderS2__e090584ef2d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:24.740267+00:00
-- url     : https://prove2.me/submissions/b48b24a8-fd6d-4a06-9267-23da6ad268a0

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_7e.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_GrpMA_quantum_minor_border_expansion
import Theorems.hex_72.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_commute_Tm_qminor
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.GrpMA
open Formalism.FourierDecayAlt.P.Qx6
namespace Formalism.FourierDecayAlt.P.CutMP.GrpMA
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E) (es : Fin n)
    (v v' : Fin m → Fin n) (hv : ∀ j, v j ≠ es) (hv' : ∀ j, v' j ≠ es) (u : ℂ) :
    qminor E (bS v es) (bS v' es) u = Tm E (u - (m : ℂ)) es es * qminor E v v' u -
      ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
        (E es (v' x) * qminor E (v ∘ skip1 w) (v' ∘ skip1 x) u * E (v w) es) := by
  rw [quantum_minor_border_expansion E hE es v v' hv hv' u, (commute_Tm_qminor hE (u - (m : ℂ)) u hv hv').eq]
end Formalism.FourierDecayAlt.P.CutMP.GrpMA
