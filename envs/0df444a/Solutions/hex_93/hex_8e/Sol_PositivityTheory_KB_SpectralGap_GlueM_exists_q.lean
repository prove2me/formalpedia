-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueM.exists_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:54.885359+00:00
-- url     : https://prove2.me/submissions/6d6d4375-1f70-4e67-a649-0484ec6e57cd

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_63.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueM
import Theorems.hex_6e.hex_6f.Thm_PositivityTheory_KB_SpectralGap_GlueM_det_dg_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueM
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueM
theorem _root_.solution (π : 𝓞 L) (hπ : π ≠ 0) (r : ℕ) (hN : 0 < N) : ∃ (q : Sp L N) (s : InfinitePlace L → ℂˣ),
    ∀ w, (q w : Matrix (Fin N) (Fin N) ℂ) = (s w : ℂ) • (dg L N π r).map w.embedding := by
  have hc : ∀ w : InfinitePlace L, ((dg L N π r).map w.embedding).det ≠ 0 := fun w => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 (det_dg_ne L N π hπ r)
  choose t ht using fun w : InfinitePlace L => IsAlgClosed.exists_pow_nat_eq (((dg L N π r).map w.embedding).det) hN
  have ht0 : ∀ w, t w ≠ 0 := fun w h0 => hc w (by rw [← ht w, h0, zero_pow hN.ne'])
  let s : InfinitePlace L → ℂˣ := fun w => Units.mk0 (t w)⁻¹ (inv_ne_zero (ht0 w))
  refine ⟨fun w => ⟨(s w : ℂ) • (dg L N π r).map w.embedding, ?_⟩, s, fun w => rfl⟩
  rw [Matrix.det_smul, Fintype.card_fin, ← ht w]
  simp only [s, Units.val_mk0, inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (ht0 w))
end PositivityTheory.KB.SpectralGap.GlueM
