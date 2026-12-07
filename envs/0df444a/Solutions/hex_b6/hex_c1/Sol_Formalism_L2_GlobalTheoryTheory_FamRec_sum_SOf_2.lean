-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.sum_SOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:56:41.304977+00:00
-- url     : https://prove2.me/submissions/95f78f7e-6c09-4372-87a6-5aee9b5c460f

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_11.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_injective
import Theorems.hex_c0.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_mem_of_supp
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (g : D.what₂.places.Pl → ℝ) (hg : ∀ w, w ∉ L.supp → g w = 0) :
    ∑ z ∈ SOf L, g (plB D z) = ∑ w ∈ L.supp, g w := by
  classical
  have h1 : ∑ w ∈ L.supp, g w = ∑ z ∈ L.supp.image (plF D), g (plB D z) := by
    rw [Finset.sum_image (fun a _ b _ h => plF_injective D h)]
    exact Finset.sum_congr rfl (fun w _ => by rw [plB_plF])
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact plF_mem_of_supp L hw
  · intro z _ hz
    apply hg
    intro h
    exact hz (Finset.mem_image.2 ⟨plB D z, h, plF_plB D z⟩)
end Formalism.L2.GlobalTheoryTheory.FamRec
