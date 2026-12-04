-- Prove2me | solution 1 for GlobalTheory.AdelicU.SplitFrame.mem_lamHat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:35:58.23181+00:00
-- url     : https://prove2.me/submissions/8d16b113-5a3c-4613-af98-2b9d8db3cd77

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLatHatIffOfSupport
import Theorems.hex_80.hex_62.Thm_GlobalTheory_AdelicU_SplitFrame_mem_latHat_iff_of_support
import Theorems.hex_38.hex_ec.Thm_GlobalTheory_AdelicU_SplitFrame_vecLoc_self
import Theorems.hex_7d.hex_e0.Thm_GlobalTheory_AdelicU_SplitFrame_vecLoc_ne
import Theorems.hex_b4.hex_d1.Thm_GlobalTheory_AdelicU_SplitFrame_lamHat_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_df.hex_35.Thm_GlobalTheory_AdelicU_frameLat_fg
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SplitFrame
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
namespace GlobalTheory.AdelicU.SplitFrame
theorem _root_.solution (he : IsSplitIdem D e) (hπ : Chart e v π) (V : HSp D) (y : Fin V.rank → AE D) :
    (fun i => finPart D (e * y i)) ∈ LamHat V ↔ (fun k => π (y k)) ∈ splitLat (chartEmb hπ) (frameLat V) := by
  rw [lamHat_eq]
  exact mem_latHat_iff_of_support (isCMExt_host D) _ (frameLat_fg V) (vecLoc_self he hπ y) (vecLoc_ne he hπ y)
end GlobalTheory.AdelicU.SplitFrame
