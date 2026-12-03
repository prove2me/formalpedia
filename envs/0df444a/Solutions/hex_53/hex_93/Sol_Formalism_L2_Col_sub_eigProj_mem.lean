-- Prove2me | solution 1 for Formalism.L2.Col.sub_eigProj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:03:05.392975+00:00
-- url     : https://prove2.me/submissions/def8458b-35a5-44e6-93fd-c697287f4dbd

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_b7.hex_e6.Thm_Formalism_L2_Col_eigProj_apply_of_mem
import Theorems.hex_80.hex_aa.Thm_Formalism_L2_Col_eigProj_apply_of_mem_not

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → K) → Prop) (v : V) : v - eigProj hc hs C v ∈ eigSum op fun x => ¬ C x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_eigSum hc hs C).sup_eq_top ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule K V)))
  rw [map_add, eigProj_apply_of_mem hc hs ha, eigProj_apply_of_mem_not hc hs hb, add_zero,
    add_sub_cancel_left]
  exact hb
end Formalism.L2.Col
