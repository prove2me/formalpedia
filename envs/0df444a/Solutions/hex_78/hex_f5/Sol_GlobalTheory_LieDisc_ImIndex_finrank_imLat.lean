-- Prove2me | solution 1 for GlobalTheory.LieDisc.ImIndex.finrank_imLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:50:17.028593+00:00
-- url     : https://prove2.me/submissions/a63d98ca-ec95-4554-bd40-09c530367551

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
import Theorems.hex_5f.hex_d3.Thm_GlobalTheory_LieDisc_ImIndex_mem_imSp
import Theorems.hex_74.hex_94.Thm_GlobalTheory_LieDisc_ImIndex_finrank_imSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.ImIndex
open NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.LieDisc.ImIndex
theorem _root_.solution : Module.finrank ℤ (imLat E) = fdeg E := by
  rw [← finrank_imSp]
  let b := Module.Free.chooseBasis ℤ (imLat E)
  let v : Module.Free.ChooseBasisIndex ℤ (imLat E) → E := fun i => (b i : E)
  have hz : LinearIndependent ℤ v :=
    b.linearIndependent.map' (imLat E).subtype.toIntLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hq : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hz
  have hspan : Submodule.span ℚ (Set.range v) = imSp E := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b i).2.2
    · intro x hx
      have halg : IsAlgebraic ℤ x :=
        (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic x)
      obtain ⟨n, hn, hint⟩ := halg.exists_integral_multiple
      have hy : n • x ∈ imLat E := by
        refine ⟨hint, ?_⟩
        rw [mem_imSp] at hx
        simp only [cc, map_zsmul] at hx ⊢
        rw [hx, smul_neg]
      have hsum := b.sum_repr ⟨n • x, hy⟩
      have hmem : n • x ∈ Submodule.span ℚ (Set.range v) := by
        rw [show n • x = ((⟨n • x, hy⟩ : imLat E) : E) from rfl, ← hsum, AddSubgroup.val_finset_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [AddSubgroup.coe_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hx' : x = ((n : ℚ)⁻¹) • (n • x) := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
      rw [hx']
      exact Submodule.smul_mem _ _ hmem
  rw [← hspan, finrank_span_eq_card hq, Module.finrank_eq_card_chooseBasisIndex]
end GlobalTheory.LieDisc.ImIndex
