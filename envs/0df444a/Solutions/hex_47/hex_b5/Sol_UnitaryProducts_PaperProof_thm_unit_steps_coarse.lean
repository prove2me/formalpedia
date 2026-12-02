-- Prove2me | solution 1 for UnitaryProducts.PaperProof.thm_unit_steps_coarse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:45.984623+00:00
-- url     : https://prove2.me/submissions/b76d3b34-c656-41c0-8688-06eb7cb7ad15

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_7d.hex_fc.Thm_UnitaryProducts_PaperProof_centered_endpoint_average_le
public import Theorems.hex_4c.hex_62.Thm_UnitaryProducts_PaperProof_thm_unit_steps_endpoint_max
public import Theorems.hex_c8.hex_0b.Thm_UnitaryProducts_PaperProof_thm_unit_steps
public import Theorems.hex_bb.hex_61.Thm_UnitaryProducts_PaperProof_unitCenteredNorm_attained
public import Theorems.hex_94.hex_d4.Thm_UnitaryProducts_PaperProof_unitLip_spec
public import Theorems.hex_4c.hex_7f.Thm_UnitaryProducts_Paper_UnitStepsProse_center_bound_nonneg
public import Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H U V : ℝ → 𝕄) (T : ℕ) (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) :
    ∀ (w : ℝ) (_ : w < 2 * π)
      (_ : ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1))
      (_ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ M * |t - s|)
      (_ : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hj)).eigenvalues p -
          (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
      (F : ℝ → ℝ) (_ : ∀ x, F (-x) = -F x),
      let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
      let c₀ := Nf w - Nf (w / 2) / 2
      let c₁ := c₀ / 4 + 1 / 64
      let A := fun s ↦ scalarEntryMap F (H s)
      let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖
      let Hd := derivWithin H (Icc (0 : ℝ) 1)
      let Φ := fun s ↦ frameOp (H s) (Hd s)
      let J := ∑ j ∈ Finset.range T, ‖Φ (((j : ℝ) + 1) / T) - Φ ((j : ℝ) / T)‖
      let L := unitCenteredNorm Hd
      let M := unitLip Hd
      ∀ b : ℝ,
        let B := ‖centeredUnitFrameIntegral H V T b T‖ +
          ∫ t in (0 : ℝ)..T,
            ‖deriv (centeredUnitFrameIntegral H V T b) t * centeredUnitFrameIntegral H V T b t‖
        ‖evol (H 1) (1 / 2) * (unitProduct A T).1 * evol (H 0) (-(1 / 2)) - U T‖ ≤
          ε + min B ((1 / T : ℝ) * (2 * c₀ * L + M / 24 + c₁ * L ^ 2 + J)) ∧
        ε + min B ((1 / T : ℝ) * (2 * c₀ * L + M / 24 + c₁ * L ^ 2 + J)) ≤
          ε + (1 / T : ℝ) * (2 * c₀ * L + (1 / 24 + Nf w) * M +
            (c₁ + 2 * deriv Nf w) * L ^ 2) := by
  intro w hw hc hlip hwidth F hF Nf c₀ c₁ A ε Hd Φ J L M
  have hdc := hc.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  obtain ⟨bstar, hbstar⟩ := (unitCenteredNorm_attained hdc).1
  let Lbar := (‖Hd 0 - bstar • (1 : 𝕄)‖ + ‖Hd 1 - bstar • (1 : 𝕄)‖) / 2
  have hbar : Lbar ≤ L := centered_endpoint_average_le Hd hdc bstar hbstar
  have hfine := thm_unit_steps H U V T hT hH hU hV w hw hc hlip hwidth F hF bstar hbstar
  intro b B
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    have hL : L = 0 := by simp [L, unitCenteredNorm, unitSupNorm, hz]
    have hm := unitLip_spec Hd (M := 0) (by intros; simp [hz])
    have hM : M = 0 := le_antisymm hm.2.1 hm.1
    simp [hz, hL, hM, ε, J, Φ, B]
  letI : NeZero d := ⟨hdpos.ne'⟩
  have hw0 : 0 ≤ w := by simpa using hwidth 0 (Nat.zero_le T) (0 : Fin d) (0 : Fin d)
  have hc₀ : 0 ≤ c₀ := by
    dsimp only [c₀, Nf]
    rw [(paper_series_eq hw0 hw).1,
      (paper_series_eq (by linarith : 0 ≤ w / 2) (by linarith : w / 2 < 2 * π)).1]
    exact UnitStepsProse.center_bound_nonneg hw0 hw
  have hlinear := mul_le_mul_of_nonneg_left hbar (show 0 ≤ 2 * c₀ by positivity)
  have hscale : 0 ≤ (1 / T : ℝ) := by positivity
  constructor
  · apply (hfine b).1.trans
    apply add_le_add (le_refl ε)
    apply min_le_min_left
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hlinear (le_refl (M / 24)))
        (le_refl (c₁ * L ^ 2))) (le_refl J)) hscale
  · calc
      _ ≤ ε + (1 / T : ℝ) * (2 * c₀ * L + M / 24 + c₁ * L ^ 2 + J) :=
        add_le_add (le_refl ε) (min_le_right _ _)
      _ ≤ _ := by
        -- The endpoint term cancels from the closed inequality.
        obtain ⟨a₀, a₁, hcs, hall⟩ := thm_unit_steps_endpoint_max (d := d) w hw
        have hs := (hall H U T hT hH hc hlip hwidth hU F hF bstar hbstar).2
        have ha₀ : a₀ = c₀ := hcs.1
        have ha₁ : a₁ = c₁ := by rw [hcs.2, ha₀]
        rw [ha₀, ha₁] at hs
        dsimp only at hs
        have hshift := add_le_add_left hs ((1 / T : ℝ) * (2 * c₀ * (L - Lbar)))
        convert hshift using 1 <;> dsimp only [Lbar] <;> ring
end UnitaryProducts.PaperProof
