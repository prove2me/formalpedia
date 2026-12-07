-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.Pse.sphEmb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:26:17.215561+00:00
-- url     : https://prove2.me/submissions/aa4af809-2389-436b-8163-8d69c6ed24e9

import Definitions.hex_ed.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseSat
import Definitions.hex_a1.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseAsm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b3.hex_50.Thm_GroundTheory_Automorphic_injective_of_ne_zero
import Theorems.hex_16.hex_19.Thm_PositivityTheory_Rg_BcB_N3_PseSat_injective_of_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3 GlobalTheory.SmGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.BcB.N3.Pse
theorem _root_.solution (hG : GL2SphericalSwap k) (hS : StageLift k) (hE : ExpSph k) (hP : SatPerm k) (hB : Bubble k) : SphEmb k := by
  intro n ξ hm V _ _ π hs hi hsph hq
  obtain ⟨η, f, hf⟩ := hE n V π hs hi hsph
  obtain ⟨σ, rfl⟩ := hP n ξ η V π hs hi hsph hq ⟨f, hf⟩
  exact hB hS hG n ξ hm σ V π hi hsph ⟨f, PositivityTheory.Rg.BcB.N3.PseSat.injective_of_ne_zero hi f hf⟩
end PositivityTheory.Rg.BcB.N3.Pse
