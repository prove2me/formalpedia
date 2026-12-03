-- Prove2me | solution 1 for Formalism.L2.Col.eigSum_eq_span_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:25.829453+00:00
-- url     : https://prove2.me/submissions/a8c09021-5a1f-4db5-a2b6-10b2f226368a

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_cd.hex_ed.Thm_Formalism_L2_Col_pairComm_of_basis
import Theorems.hex_82.hex_75.Thm_Formalism_L2_Col_span_le_eigSum
import Theorems.hex_9d.hex_0c.Thm_Formalism_L2_Col_span_sup_span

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
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V] {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (b : Basis J K V) (e : J → I → K)
    (h : ∀ i j, op i (b j) = e j i • b j) (C : (I → K) → Prop) :
    eigSum op C = Submodule.span K (b '' {j | C (e j)}) := by
  have hc := pairComm_of_basis b e h
  have hd : Disjoint (eigSum op C) (Submodule.span K (b '' {j | ¬ C (e j)})) :=
    (disjoint_eigSum hc (C := C) (C' := fun y => ¬ C y) fun _ h h' => h' h).mono_right
      (span_le_eigSum b e h fun y => ¬ C y)
  apply le_antisymm _ (span_le_eigSum b e h C)
  have e1 : eigSum op C = (Submodule.span K (b '' {j | C (e j)}) ⊔
        Submodule.span K (b '' {j | ¬ C (e j)})) ⊓ eigSum op C := by
    rw [span_sup_span b e C, top_inf_eq]
  rw [e1, sup_inf_assoc_of_le _ (span_le_eigSum b e h C), hd.symm.eq_bot, sup_bot_eq]
end Formalism.L2.Col
