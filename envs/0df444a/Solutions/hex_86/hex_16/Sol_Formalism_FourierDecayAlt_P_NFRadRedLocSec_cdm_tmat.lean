-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedLocSec.cdm_tmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:12:27.117063+00:00
-- url     : https://prove2.me/submissions/83ca1ff4-e1e2-4f22-9865-e5c89b78e49d

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Theorems.hex_9a.hex_41.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdm_mul
import Theorems.hex_9f.hex_98.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_star
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_ofReal
import Theorems.hex_ba.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_div
import Theorems.hex_95.hex_51.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdv_smul
import Theorems.hex_62.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cd_herm
import Theorems.hex_8d.hex_16.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_cdm_qrefl
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add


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
theorem _root_.solution (H : Matrix (Fin m) (Fin m) ℂ) {A B : X → Fin m → ℂ} {Q : X → ℝ} (hA : ContDiffOn ℝ n A s)
    (hB : ContDiffOn ℝ n B s) (hQ : ContDiffOn ℝ n Q s) (hs : ∀ x ∈ s, herm H (A x) (B x) ≠ 0)
    (hq : ∀ x ∈ s, 0 < Q x) : ContDiffOn ℝ n (fun x => tmat H (A x) (B x) (Q x)) s := by
  have hh : ContDiffOn ℝ n (fun x => herm H (A x) (B x)) s := cd_herm H hA hB
  have hn : ContDiffOn ℝ n (fun x => ‖herm H (A x) (B x)‖) s := hh.norm ℝ hs
  have htth : ContDiffOn ℝ n (fun x => tth H (A x) (B x)) s := by
    unfold tth
    refine (cd_div hh (cd_ofReal hn) fun x hx => ?_).neg
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hs x hx))
  unfold tmat
  refine cdm_mul (cdm_qrefl H hB ?_) (cdm_qrefl H (hA.add (cdv_smul htth.neg hB)) ?_)
  · exact cd_div ((cd_star htth).sub contDiffOn_const) (cd_ofReal hQ)
      fun x hx => Complex.ofReal_ne_zero.2 (hq x hx).ne'
  · refine cd_div contDiffOn_const ((cd_ofReal hQ).sub (cd_ofReal hn.neg)) fun x hx => ?_
    have h1 := hq x hx
    have h2 := norm_nonneg (herm H (A x) (B x))
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (ne_of_gt (by linarith))
end Formalism.FourierDecayAlt.P.NFRadRedLocSec
