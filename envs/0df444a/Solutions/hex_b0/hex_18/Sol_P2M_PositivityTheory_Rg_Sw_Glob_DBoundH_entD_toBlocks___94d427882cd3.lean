-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___94d427882cd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:48.223307+00:00
-- url     : https://prove2.me/submissions/ffbf8b7f-d047-407b-8128-38bb4bc29b1b

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.Rg.Sw.Glob.DBoundH
theorem _root_.solution {S : Set ℂ} {f : ℂ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hf : EntD S f) : EntD S (fun z => (f z).toBlocks₂₂) :=
  fun i j => hf (Sum.inr i) (Sum.inr j)
end PositivityTheory.Rg.Sw.Glob.DBoundH
