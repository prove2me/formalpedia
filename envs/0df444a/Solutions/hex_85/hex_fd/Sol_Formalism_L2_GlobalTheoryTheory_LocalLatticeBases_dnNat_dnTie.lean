-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dnNat_dnTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:40:10.364054+00:00
-- url     : https://prove2.me/submissions/8aa26ced-86ad-46fa-b9bf-d52799a21559

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Theorems.hex_74.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_natTr_adFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (h : DnNat Tf) (i : ℕ) (hi : i ≤ D.R.m) :
    DnTie (Tf.lv i hi) (Tf.cls i hi) (Tf.val i hi) := by
  intro v c g hg0
  obtain ⟨γ, η, κ, h1, h2, h3, h4, h5⟩ := h i hi v c g hg0
  exact ⟨γ, η, κ, h1, h2, h3, h4, fun f hf => by rw [h5]; exact natTr_adFun Tf i hi hf _ _ η γ κ h2⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
