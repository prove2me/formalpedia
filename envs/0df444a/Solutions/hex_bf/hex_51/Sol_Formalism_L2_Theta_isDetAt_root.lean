-- Prove2me | solution 1 for Formalism.L2.Theta.isDetAt_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:18:16.122+00:00
-- url     : https://prove2.me/submissions/9896bdb8-ac5e-4c1d-a7d4-6fd5dce224a7

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Theorems.hex_ce.hex_be.Thm_Formalism_L2_Theta_idempotent_det_conj_identity
import Theorems.hex_79.hex_64.Thm_Formalism_L2_Theta_det_conj_mul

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
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) (V : HSp D) (g : GA D V) (hs : SuppAt e V g) (x : (AE D)ˣ)
    (hx : IsDetAt e V g x) : IsDetRoot V g x := by
  unfold IsDetRoot
  unfold IsDetAt at hx
  unfold SuppAt at hs
  unfold IsSplitIdem at he
  rw [hx]
  exact idempotent_det_conj_identity (cA D) e he.1 he.2.1 (mt V g) hs (det_conj_mul V g)
end Formalism.L2.Theta
