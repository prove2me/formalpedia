-- Prove2me | solution 1 for PaperI.Sanity.K3_model_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:26.54617+00:00
-- url     : https://prove2.me/submissions/aabdc640-7ced-473c-a6f2-13482cb88b9a

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).n = 3 := by decide
end PaperI.Sanity
