-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.e_mem_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:52.177059+00:00
-- url     : https://prove2.me/submissions/88217b5d-d952-4185-996f-141e5197d7f6

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem
import Theorems.hex_60.hex_42.Thm_Formalism_MainNotions_G_Joints_polProj_of_mem
import Theorems.hex_1f.hex_52.Thm_Formalism_MainNotions_G_Joints_polProj_glAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
variable {e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K)}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (sys : DecSys (fun mu => isoSub (glOps K r LL S) mu) e) (d : ι → ℕ) (mu : Fin r → ℤ)
    (F : MvPolynomial (ι × Fin r) K) (hF : F ∈ Pol K r d) : e mu F ∈ Pol K r d := by
  have h := sys.comm_of_preserve (polProj K d)
    (fun nu => isoSub_map_of_comm (glOps K r LL S) (polProj K d) (fun a b x => polProj_glAct d LL S a b x) nu) mu F
  rw [polProj_of_mem d F hF] at h
  rw [← h]
  exact polProj_mem d _
end Formalism.MainNotions.G.Joints
