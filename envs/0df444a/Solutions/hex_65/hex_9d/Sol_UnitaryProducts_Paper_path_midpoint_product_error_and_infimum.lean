-- Prove2me | solution 1 for UnitaryProducts.Paper.path_midpoint_product_error_and_infimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:46.530295+00:00
-- url     : https://prove2.me/submissions/b502d4cf-63fe-49de-afd1-006c96cccb81

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Theorems.hex_d0.hex_d5.Thm_UnitaryProducts_Paper_midpointProductOver_rescale
public import Theorems.hex_97.hex_31.Thm_UnitaryProducts_Paper_osc_rescale
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale
public import Theorems.hex_33.hex_5e.Thm_UnitaryProducts_Paper_checkpoints_rescale
public import Theorems.hex_e8.hex_bf.Thm_UnitaryProducts_Paper_checkpoints_unscale
public import Theorems.hex_bb.hex_1f.Thm_UnitaryProducts_Paper_midpoint_product_error_and_infimum
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    let osc := fun (n : ℕ) (s : ℕ → ℝ) ↦
      ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), ‖H x - H ((s j + s (j + 1)) / 2)‖
    (∀ F : ℝ → ℝ, (∀ x, F (-x) = -F x) →
      ∀ (n : ℕ) (s : ℕ → ℝ), (variationCheckpoints H 1 n).2.1 s →
      ‖midpointProductOver ((levelFunctionData F).2 H) T n s - U T‖ ≤
        T * (osc n s + ⨆ j : Fin n, ‖H ((s j + s (j + 1)) / 2) -
          (levelFunctionData F).1 (H ((s j + s (j + 1)) / 2))‖)) ∧
    sInf {x : ℝ | ∃ (n : ℕ) (s : ℕ → ℝ), (variationCheckpoints H 1 n).2.1 s ∧
      x = osc n s} = 0 := by
  intro osc
  have hG := midpoint_product_error_and_infimum hT (regulated_rescale hT hreg)
    (fun t ht ↦ hH (t / T) ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩) hU
  dsimp only at hG
  refine ⟨fun F hodd n s hs ↦ ?_, ?_⟩
  · have hb := hG.1 F hodd n (fun j ↦ T * s j) (checkpoints_rescale hT hs _)
    have hW : midpointProduct ((levelFunctionData F).2 (fun t ↦ H (t / T))) n
        (fun j ↦ T * s j) = midpointProductOver ((levelFunctionData F).2 H) T n s :=
      midpointProductOver_rescale ((levelFunctionData F).2 H) hT.ne' n s
    have hm : ∀ j, (T * s j + T * s (j + 1)) / 2 / T = (s j + s (j + 1)) / 2 := fun j ↦ by
      field_simp
    rw [hW, osc_rescale H hT n s] at hb
    simpa only [hm, mul_add] using hb
  · have hset : {x : ℝ | ∃ (n : ℕ) (t : ℕ → ℝ),
        (variationCheckpoints (fun t ↦ H (t / T)) T n).2.1 t ∧
        x = ∑ j ∈ Finset.range n, ∫ x in t j..t (j + 1),
          ‖H (x / T) - H ((t j + t (j + 1)) / 2 / T)‖} =
        T • {x : ℝ | ∃ (n : ℕ) (s : ℕ → ℝ), (variationCheckpoints H 1 n).2.1 s ∧
          x = osc n s} := by
      ext x
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨n, t, ht, rfl⟩
        refine ⟨osc n (fun j ↦ t j / T),
          ⟨n, fun j ↦ t j / T, checkpoints_unscale hT ht H, rfl⟩, ?_⟩
        simpa only [mul_div_cancel₀ _ hT.ne', smul_eq_mul] using
          (osc_rescale H hT n (fun j ↦ t j / T)).symm
      · rintro ⟨y, ⟨n, s, hs, rfl⟩, rfl⟩
        exact ⟨n, fun j ↦ T * s j, checkpoints_rescale hT hs _,
          by rw [smul_eq_mul]; exact (osc_rescale H hT n s).symm⟩
    have h2 := hG.2
    rw [hset, Real.sInf_smul_of_nonneg hT.le, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left hT.ne'
end UnitaryProducts.Paper
