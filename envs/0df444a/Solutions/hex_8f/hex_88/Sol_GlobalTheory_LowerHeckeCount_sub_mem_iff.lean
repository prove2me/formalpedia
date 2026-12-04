-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.sub_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:37:55.856568+00:00
-- url     : https://prove2.me/submissions/2e2c9d23-1502-465c-bced-62fd2c9b5cdd

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
import Theorems.hex_a2.hex_51.Thm_GlobalTheory_LowerHecke_mem_mLat
import Theorems.hex_5c.hex_0e.Thm_GlobalTheory_LowerHecke_mem_preLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]
variable {A : Type} [Fintype A] [DecidableEq A]
namespace GlobalTheory.LowerHeckeCount
theorem _root_.solution (g : GL D k) (ν ν' : Matrix D A k) :
    (∃ μ : Matrix D A k, (∀ i a, valuation k (μ i a) < 1) ∧ ν - ν' = g.1 * μ) ↔
      ∀ a, (fun i => (ν - ν') i a) ∈ preLat (g⁻¹).1 := by
  constructor
  · rintro ⟨μ, hμ, he⟩ a
    rw [mem_preLat, he]
    have e : (fun i => (g.1 * μ) i a) = g.1 *ᵥ (fun i => μ i a) := rfl
    rw [e, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec, mem_mLat]
    exact fun i => hμ i a
  · intro h
    refine ⟨(g⁻¹).1 * (ν - ν'), fun i a => mem_mLat.1 (mem_preLat.1 (h a)) i, ?_⟩
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
end GlobalTheory.LowerHeckeCount
