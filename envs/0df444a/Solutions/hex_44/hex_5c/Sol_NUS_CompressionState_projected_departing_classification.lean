-- Prove2me | solution 1 for NUS.CompressionState.projected_departing_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:02:43.846046+00:00
-- url     : https://prove2.me/submissions/50aa6631-2d97-4d4b-8c42-69b55a1ba88b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_04.hex_f8.Thm_NUS_departing_classification
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.CompressionState
theorem _root_.solution (st : CompressionState S P C V)
    {i j : V} (hij : i ≠ j) {t : Sym2 (Fin n)}
    (ht : t ∈ MinimalNUS.rectangle (st.blocks.block i) (st.blocks.block j))
    (hout : P.μ t ∉ MinimalNUS.rectangle (st.blocks.block i) (st.blocks.block j)) :
    IsUnitRelation (fun v => st.projectedRow t (Sum.inr v)) ∨
      IsEasyDeparture i j (liveLabels st.blocks (P.μ t)) ∨
      IsProperDeparture i j (liveLabels st.blocks (P.μ t)) := by
  rw [st.projectedRow_live hij ht]
  apply departing_classification
  · exact liveLabels_card_le_two st.blocks _
  · exact liveLabels_departing_ne st.blocks hij hout
end NUS.CompressionState
