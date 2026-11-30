-- Prove2me | solution 1 for SumsDifferences.CoupledForms.Det.mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:10.450663+00:00
-- url     : https://prove2.me/submissions/6f875fae-41e1-4df3-ad6f-d569800210d8

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_c3.hex_d7.Thm_SumsDifferences_CoupledForms_lookup_zip_map

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledForms
namespace Det
theorem _root_.solution {Γ : Finset (G × G)} {l : List V4} {f : V4} (hf : f ∈ l) : Det Γ l f :=
  letI : BEq V4 := instBEqOfDecidableEq
  ⟨fun y => ((l.zip y).lookup f).getD 0, fun q _ => lookup_zip_map l (fun c => form c q) hf⟩
end Det
end SumsDifferences.CoupledForms
