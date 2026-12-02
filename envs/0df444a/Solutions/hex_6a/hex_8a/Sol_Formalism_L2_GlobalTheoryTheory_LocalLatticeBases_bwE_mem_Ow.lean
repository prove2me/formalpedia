-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_mem_Ow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:09:36.203353+00:00
-- url     : https://prove2.me/submissions/2a231fb0-77f7-4bf1-b8e4-b887892e9e8e

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_embT_eq
import Theorems.hex_1a.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_val_locInt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (w : D.what₂.places.Pl) (hw : OverT D u w) (τ : D.what₂.Tau) (y : D.host.E) (s : ℕ)
    (hs : ¬ (D.mem u).A.T ∣ s) (hy : (s : D.host.E) * y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) :
    embT D τ y ∈ bwA_Ow D w := by
  rw [bwA_embT_eq]
  exact Subring.mem_map.2 ⟨_, bwA_val_locInt D w ((D.host.sigmaOf (D.eTau τ : D.R.GG) : D.host.E →+* D.host.E)) y s
    (by rw [hw]; exact hs) hy, rfl⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
