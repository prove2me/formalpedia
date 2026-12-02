-- Prove2me | solution 1 for UnitaryProducts.Paper.inverse_level_variation_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:02.726936+00:00
-- url     : https://prove2.me/submissions/e692f2d1-26f9-4799-ba4a-0ad6481b2271

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_22.hex_80.Thm_UnitaryProducts_inverseLevelTime_variation_eq
public import Theorems.hex_5a.hex_e9.Thm_UnitaryProducts_inverseLevelTime_variation_mono
public import Theorems.hex_dc.hex_c2.Thm_UnitaryProducts_inverseLevelTime_variation_norm_sub_le
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hfin : (variationCheckpoints H T 0).1 T < ⊤) (n : ℕ) (hn : 1 ≤ n) :
    let ℓ := fun t ↦ ((variationCheckpoints H T 0).1 t).toReal
    let t := UnitaryProducts.inverseLevelTime ℓ T n
    (variationCheckpoints H T n).2.1 t ∧
    (∀ j, 0 < j → j < n →
      t j = sInf {x ∈ Icc 0 T | (j : ℝ)*ℓ T/n ≤ ℓ x}) ∧
    ∀ j < n, ∀ x y, t j < x → x ≤ y → y < t (j+1) →
      ‖H y-H x‖ ≤ ℓ T/n := by
  have hbv : BoundedVariationOn H (Icc 0 T) := ne_of_lt hfin
  have hn' : 0 < n := hn
  -- After unfolding, `(eVariationOn H (Icc 0 t)).toReal` is definitionally `variationGauge H 0 t`,
  -- the form in which the `inverseLevelTime_variation_*` lemmas below are stated.
  dsimp only [variationCheckpoints]
  refine ⟨⟨UnitaryProducts.inverseLevelTime_variation_mono H hT.le,
    UnitaryProducts.inverseLevelTime_zero _ T n, UnitaryProducts.inverseLevelTime_last _ T hn'⟩,
    ?_, ?_⟩
  · intro j hj hjn
    exact UnitaryProducts.inverseLevelTime_variation_eq H T (Nat.ne_of_gt hj) hjn
  · intro j hj x y hx hxy hy
    exact UnitaryProducts.inverseLevelTime_variation_norm_sub_le hbv hT.le hj
      ⟨hx.trans_le hxy, hy⟩ ⟨hx, hxy.trans_lt hy⟩
end UnitaryProducts.Paper
