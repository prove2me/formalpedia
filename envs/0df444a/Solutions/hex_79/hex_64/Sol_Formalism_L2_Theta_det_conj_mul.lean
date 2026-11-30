-- Prove2me | solution 1 for Formalism.L2.Theta.det_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:38:45.177575+00:00
-- url     : https://prove2.me/submissions/99e969f5-89e4-4122-9d4f-a93aa1a62935

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Theorems.hex_e9.hex_a2.Thm_Formalism_L2_Theta_mt_rel
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Theta
theorem _root_.solution (V : HSp D) (g : GA D V) : cA D (mt V g).det * (mt V g).det = 1 := by
  have h := congrArg Matrix.det (mt_rel V g)
  have hd1 : ((mt V g).map (cA D)).det = cA D (mt V g).det := (RingHom.map_det (cA D) (mt V g)).symm
  have hd2 : (V.gram.map (incA D)).det = incA D V.gram.det := (RingHom.map_det (incA D) V.gram).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd1, hd2] at h
  have hu : IsUnit (incA D V.gram.det) := (IsUnit.mk0 _ (gram_det_ne V)).map (incA D)
  apply hu.mul_left_cancel
  rw [mul_one]
  calc incA D V.gram.det * (cA D (mt V g).det * (mt V g).det)
      = cA D (mt V g).det * incA D V.gram.det * (mt V g).det := by ring
    _ = incA D V.gram.det := h
end Formalism.L2.Theta
