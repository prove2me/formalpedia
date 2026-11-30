-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedLocSec.cd_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:08:02.397636+00:00
-- url     : https://prove2.me/submissions/5d49faf2-6c9a-4e65-932a-8862c08d3476

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Theorems.hex_9f.hex_98.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_star
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedLocSec
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞} {s : Set X} {m : ℕ}
namespace Formalism.FourierDecayAlt.P.NFRadRedLocSec
theorem _root_.solution (H : Matrix (Fin m) (Fin m) ℂ) {A B : X → Fin m → ℂ} (hA : ContDiffOn ℝ n A s)
    (hB : ContDiffOn ℝ n B s) : ContDiffOn ℝ n (fun x => herm H (A x) (B x)) s := by
  have hHA : ContDiffOn ℝ n (fun x => H *ᵥ A x) s := by
    refine contDiffOn_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun j _ => contDiffOn_const.mul (contDiffOn_pi.1 hA j)
  simp only [herm, dotProduct, Pi.star_apply]
  exact ContDiffOn.sum fun i _ => (cd_star (contDiffOn_pi.1 hB i)).mul (contDiffOn_pi.1 hHA i)
end Formalism.FourierDecayAlt.P.NFRadRedLocSec
