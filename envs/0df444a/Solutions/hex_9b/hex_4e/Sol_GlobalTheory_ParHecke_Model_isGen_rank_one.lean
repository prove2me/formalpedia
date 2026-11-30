-- Prove2me | solution 1 for GlobalTheory.ParHecke.Model.isGen_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:41:43.665892+00:00
-- url     : https://prove2.me/submissions/88a936b7-aad3-4faf-9ce4-53eb7f27b6c3

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
import Theorems.hex_d0.hex_62.Thm_GlobalTheory_ParHecke_Model_isTOp_central
import Theorems.hex_00.hex_12.Thm_GlobalTheory_ParHecke_Model_comm_one
import Theorems.hex_7a.hex_4e.Thm_GlobalTheory_ParHecke_Model_det_one_block
import Theorems.hex_a9.hex_4e.Thm_GlobalTheory_ParHecke_Model_one_mem_type
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.ParHecke.Model
theorem _root_.solution (χ : kˣ →* ℂˣ) (ϖ : kˣ) (b : ℂˣ) :
    IsGen (detRep (Empty ⊕ Unit) χ) χ ϖ {b} (1 : ℂ) ↔ b = χ ϖ := by
  have hd : ∀ s : Finset Unit, GeneralLinearGroup.det (mtor (A := Empty) ϖ (indic s)) = ϖ ^ s.card := by
    intro s
    ext
    rw [GeneralLinearGroup.val_det_apply, det_one_block, mtor, val_torusElt]
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp [indic]
    · have : s = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun _ _ => rfl⟩
      subst this
      simp [indic]
  constructor
  · rintro ⟨-, -, h⟩
    have := (isTOp_central _ χ (fun j => comm_one j _) (one_mem_type χ) _).1 (h {()})
    ext
    simpa [detRep, hd, genVal, Multiset.esymm, Multiset.powersetCard_one] using this
  · rintro rfl
    refine ⟨one_mem_type χ, by simp, fun s => ?_⟩
    rw [isTOp_central _ χ (fun j => comm_one j _) (one_mem_type χ)]
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp [detRep, hd, genVal, Multiset.esymm]
    · have : s = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun _ _ => rfl⟩
      subst this
      simp [detRep, hd, genVal, Multiset.esymm, Multiset.powersetCard_one]
end GlobalTheory.ParHecke.Model
