-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_factor_count_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:40.797386+00:00
-- url     : https://prove2.me/submissions/1184fe5c-b5a1-4540-8899-d308819bf73b

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {error : ℕ → ℝ} {K ε g : ℝ}
    (hK : 0 ≤ K) (hε : 0 < ε) (hg : 0 < g) (hsmall : ε * g ≤ 1)
    (herror : ∀ T : ℕ, 0 < T → error T ≤ K / ((T : ℝ) * g)) :
    ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ (K + 2) / (ε * g) ∧ error T ≤ ε := by
  let T := ⌈K / (ε * g)⌉₊ + 1
  have hT : 0 < T := Nat.succ_pos _
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hratio : 0 ≤ K / (ε * g) := div_nonneg hK (mul_pos hε hg).le
  have hceil := Nat.le_ceil (K / (ε * g))
  have hceilupper := Nat.ceil_lt_add_one hratio
  have hbudget : K / (ε * g) ≤ T := by dsimp only [T]; push_cast; linarith
  have hcount : (T : ℝ) ≤ (K + 2) / (ε * g) := by
    have hcount' : (T : ℝ) ≤ K / (ε * g) + 2 := by dsimp only [T]; push_cast; linarith
    calc
      (T : ℝ) ≤ K / (ε * g) + 2 := hcount'
      _ ≤ (K + 2) / (ε * g) := by
        apply (le_div_iff₀ (mul_pos hε hg)).mpr
        have he : (K / (ε * g) + 2) * (ε * g) = K + 2 * (ε * g) := by
          field_simp
        rw [he]
        linarith
  refine ⟨T, hT, hcount, (herror T hT).trans ?_⟩
  apply (div_le_iff₀ (mul_pos hTr hg)).mpr
  have h := (div_le_iff₀ (mul_pos hε hg)).mp hbudget
  linarith [show (T : ℝ) * (ε * g) = ε * ((T : ℝ) * g) by ring]
end UnitaryProducts.PaperProof
