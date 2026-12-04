-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.cond_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:34:01.161041+00:00
-- url     : https://prove2.me/submissions/04530487-af0a-4f08-8770-f318b109bf90

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
import Theorems.hex_3e.hex_77.Thm_GlobalTheory_LowerHeckeCount_ko_mulVec_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
theorem _root_.solution (m g y κ'' : GL D k) (hκ'' : κ'' ∈ KO k D) (hy : y = m * g * κ'') (ν : Matrix D A k) :
    (∃ ν₁ ν₂ : Matrix D A k, (∀ i a, valuation k (ν₁ i a) < 1) ∧ (∀ i a, valuation k (ν₂ i a) < 1) ∧
      m.1 * ν = ν₁ + y.1 * ν₂) ↔ ∀ a, (fun i => ν i a) ∈ preLat m.1 ⊔ preLat (g⁻¹).1 := by
  constructor
  · rintro ⟨ν₁, ν₂, h1, h2, he⟩ a
    have e1 : m.1 *ᵥ (fun i => ν i a) = (fun i => ν₁ i a) + y.1 *ᵥ (fun i => ν₂ i a) := by
      funext i; exact congrArg (fun M : Matrix D A k => M i a) he
    have hmy : (m⁻¹).1 * y.1 = g.1 * κ''.1 := by
      rw [← Units.val_mul, ← Units.val_mul, hy]; congr 1; group
    refine AddSubgroup.mem_sup.2 ⟨(m⁻¹).1 *ᵥ (fun i => ν₁ i a), ?_, (g.1 * κ''.1) *ᵥ (fun i => ν₂ i a), ?_, ?_⟩
    · rw [mem_preLat, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, mem_mLat]
      exact fun i => h1 i a
    · rw [mem_preLat, mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul]
      exact ko_mulVec_mem κ'' hκ'' _ (mem_mLat.2 fun i => h2 i a)
    · calc (m⁻¹).1 *ᵥ (fun i => ν₁ i a) + (g.1 * κ''.1) *ᵥ (fun i => ν₂ i a)
          = (m⁻¹).1 *ᵥ (m.1 *ᵥ (fun i => ν i a)) := by
            rw [e1, mulVec_add, mulVec_mulVec, hmy]
        _ = fun i => ν i a := by
            rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  · intro h
    choose t ht u hu htu using fun a => AddSubgroup.mem_sup.1 (h a)
    let ν₁ : Matrix D A k := fun i a => (m.1 *ᵥ t a) i
    let ν₂ : Matrix D A k := fun i a => ((κ''⁻¹).1 *ᵥ ((g⁻¹).1 *ᵥ u a)) i
    refine ⟨ν₁, ν₂, fun i a => mem_mLat.1 (mem_preLat.1 (ht a)) i,
      fun i a => mem_mLat.1 (ko_mulVec_mem κ''⁻¹ (inv_mem hκ'') _ (mem_preLat.1 (hu a))) i, ?_⟩
    have key : ∀ a, y.1 *ᵥ ((κ''⁻¹).1 *ᵥ ((g⁻¹).1 *ᵥ u a)) = m.1 *ᵥ u a := by
      intro a
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      congr 2
      rw [hy]; group
    ext i a
    have hc : (fun j => ν j a) = t a + u a := (htu a).symm
    show (m.1 *ᵥ (fun j => ν j a)) i = (m.1 *ᵥ t a) i + (y.1 *ᵥ ((κ''⁻¹).1 *ᵥ ((g⁻¹).1 *ᵥ u a))) i
    rw [key, hc, mulVec_add]
    rfl
end GlobalTheory.LowerHeckeCount
