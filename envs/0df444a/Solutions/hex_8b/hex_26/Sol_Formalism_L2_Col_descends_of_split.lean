-- Prove2me | solution 1 for Formalism.L2.Col.descends_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:57.10116+00:00
-- url     : https://prove2.me/submissions/f8a61c05-7d35-4dc6-b6e3-a99c6c6fadca

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_4a.hex_50.Thm_Formalism_L2_Col_eigSumOver_eq_eigSum
import Theorems.hex_ef.hex_52.Thm_Formalism_L2_Col_baseChange_le_of_le_eigSumOver
import Theorems.hex_e1.hex_79.Thm_Formalism_L2_Col_baseChange_sup_eq_top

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
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → L) → Prop) : Descends L op C := by
  apply le_antisymm (baseChange_le_of_le_eigSumOver le_rfl)
  have hA := baseChange_le_of_le_eigSumOver (L := L) (op := op) (C := C) le_rfl
  have hB := baseChange_le_of_le_eigSumOver (L := L) (op := op) (C := fun y => ¬ C y) le_rfl
  have htop : (eigSumOver L op C).baseChange L ⊔ (eigSumOver L op fun y => ¬ C y).baseChange L = ⊤ := by
    rw [eigSumOver_eq_eigSum hc hs, eigSumOver_eq_eigSum hc hs]
    exact baseChange_sup_eq_top (isCompl_eigSum hc hs _).sup_eq_top
  have hd : Disjoint (eigSum (opL L op) C) ((eigSumOver L op fun y => ¬ C y).baseChange L) :=
    (disjoint_eigSum (hc.opL (L := L)) (C := C) (C' := fun y => ¬ C y) fun _ h h' => h' h).mono_right hB
  calc eigSum (opL L op) C = ((eigSumOver L op C).baseChange L ⊔
        (eigSumOver L op fun y => ¬ C y).baseChange L) ⊓ eigSum (opL L op) C := by
        rw [htop, top_inf_eq]
    _ = (eigSumOver L op C).baseChange L := by
        rw [sup_inf_assoc_of_le _ hA, hd.symm.eq_bot, sup_bot_eq]
    _ ≤ _ := le_rfl
end Formalism.L2.Col
