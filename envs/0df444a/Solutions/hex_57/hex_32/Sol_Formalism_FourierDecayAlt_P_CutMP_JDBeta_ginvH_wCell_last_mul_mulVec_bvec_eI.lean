-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JDBeta.ginvH_wCell_last_mul_mulVec_bvec_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:35.907523+00:00
-- url     : https://prove2.me/submissions/e12422e0-ea2a-47cf-83bf-0a186674b6bd

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_ginvH_mul
import Theorems.hex_1f.hex_53.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_x_esI
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
variable {c : Fin r → ℂ} {g : Q.Mx k r}
namespace Formalism.FourierDecayAlt.P.CutMP.JDBeta
theorem _root_.solution (hc : c ∈ OmX r) (hg : g ∈ Q.Glev k r (Fin.last r)) (a : Fin r) :
    ginvH k r (Q.wCell k r (Fin.last r) c * g) *ᵥ bvec (eI k r a) = star (c a) • bvec (esI k r a) := by
  have hca : star (c a) ≠ 0 := star_ne_zero.2 (hc a)
  have e : bvec (eI k r a) = (Q.wCell k r (Fin.last r) c * g) *ᵥ (star (c a) • bvec (esI k r a)) := by
    rw [Matrix.mulVec_smul, x_esI hg a, smul_smul, mul_inv_cancel₀ hca, one_smul]
  rw [e, Matrix.mulVec_mulVec, ginvH_mul hc hg, Matrix.one_mulVec]
end Formalism.FourierDecayAlt.P.CutMP.JDBeta
