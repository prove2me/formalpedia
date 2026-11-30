-- Prove2me | solution 1 for GlobalTheory.InertZeta.bijective_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T18:07:11.233837+00:00
-- url     : https://prove2.me/submissions/79086ad0-456f-4017-b14f-d72fd091cdef

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_2e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumSpherical
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_InertZeta_blk_last
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_InertZeta_blk_mid
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_InertZeta_blk_zero
import Theorems.hex_94.hex_6b.Thm_GlobalTheory_InertZeta_val_mid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.InertZeta.blk_last
attribute [local simp] GlobalTheory.InertZeta.blk_mid
attribute [local simp] GlobalTheory.InertZeta.blk_zero
attribute [local simp] GlobalTheory.InertZeta.val_mid



set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {ϖ : L} {q N : ℕ}
namespace GlobalTheory.InertZeta
theorem _root_.solution (hS : CosetSurj) (hI : CosetInj) (hU : IsUnramInv ϖ σ q)
    (m : ℤ → GU σ N ⧸ KU σ N → GU σ (N + 2)) (hm : ∀ a y, IsLeviElt ϖ a y.out (m a y)) :
    Function.Bijective fun p : (ℤ × (GU σ N ⧸ KU σ N)) × RadQuot σ N =>
      (QuotientGroup.mk (m p.1.1 p.1.2 * (p.2.out : radQ σ N).1) : GU σ (N + 2) ⧸ KU σ (N + 2)) := by
  constructor
  · rintro ⟨⟨a, y⟩, c⟩ ⟨⟨a', y'⟩, c'⟩ h
    have h' := QuotientGroup.eq.mp h
    obtain ⟨rfl, hy⟩ := hI L ϖ σ q N hU a a' y.out y'.out (m a y) (m a' y') (hm a y) (hm a' y')
      _ (c.out : radQ σ N).2 _ (c'.out : radQ σ N).2 h'
    have hyy : y = y' := by
      rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y']
      exact QuotientGroup.eq.mpr hy
    subst hyy
    have hc : c = c' := by
      rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      simpa [mul_assoc] using h'
    rw [hc]
  · intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨a, y, hay⟩ := hS L ϖ σ q N hU g
    obtain ⟨u, hu, k, hk, rfl⟩ := hay (m a y) (hm a y)
    refine ⟨((a, y), (QuotientGroup.mk ⟨u, hu⟩ : RadQuot σ N)), ?_⟩
    dsimp only
    apply QuotientGroup.eq.mpr
    have h1 := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk ⟨u, hu⟩ : RadQuot σ N))
    rw [Subgroup.mem_subgroupOf] at h1
    have e : (m a y * ((QuotientGroup.mk ⟨u, hu⟩ : RadQuot σ N).out : radQ σ N).1)⁻¹ * (m a y * u * k) =
        (((QuotientGroup.mk ⟨u, hu⟩ : RadQuot σ N).out)⁻¹ * ⟨u, hu⟩ : radQ σ N).1 * k := by
      simp [mul_assoc]
    rw [e]
    exact mul_mem h1 hk
end GlobalTheory.InertZeta
