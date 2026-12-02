-- Prove2me | solution 1 for UnitaryProducts.PaperProof.introthm_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:31.654803+00:00
-- url     : https://prove2.me/submissions/d2c9bb4d-d5e3-4cba-88fd-4f2004b449c8

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_3c.hex_be.Def_UnitaryProducts_PaperProof_IntroTheorems
public import Theorems.hex_29.hex_c2.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_pi_le
public import Theorems.hex_43.hex_0a.Thm_UnitaryProducts_PaperProof_products_pi
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Real
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution
    (H : ℝ → 𝕄) (T : ℕ) (hT : 1 ≤ T) (hH : IsTimeDepHamiltonian H)
    (L : ℝ) (hder : HasLipschitzDerivative H (derivWithin H (Icc (0 : ℝ) 1)) L)
    (hwidth : HasSampleWidth H T π) :
    let D := unitSupNorm (derivWithin H (Icc (0 : ℝ) 1))
    ‖UnitaryProducts.evol (H 1) (1 / 2) * (unitProduct H T).1 *
      UnitaryProducts.evol (H 0) (-(1 / 2)) - evolution H T T‖ ≤
      ((116 / 1000 : ℝ) * D + (143 / 1000 : ℝ) * L + (61 / 1000 : ℝ) * D ^ 2) / T := by
  let U := evolution H T
  have hU := evolution_spec (Nat.cast_pos.mpr (show 0 < T by omega)) hH
    (UnitaryProducts.Prose.regulated_of_continuousOn hder.continuousOn)
  obtain ⟨hd, hlip⟩ := hder
  have hdiff : DifferentiableOn ℝ H (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hd s hs).differentiableWithinAt
  have hwidth := (hasSampleWidth_iff hH).1 hwidth
  let Hd := derivWithin H (Icc (0 : ℝ) 1)
  have hL : 0 ≤ L := by
    have h := hlip 0 (by norm_num) 1 (by norm_num)
    simp only [sub_zero, abs_one, mul_one] at h
    exact (norm_nonneg _).trans h
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    simp only [hz, norm_zero]
    have hsup : unitSupNorm (derivWithin H (Icc (0 : ℝ) 1)) = 0 := by
      simp [unitSupNorm, hz]
    rw [hsup]
    positivity
  letI : NeZero d := ⟨hdpos.ne'⟩
  have hb := products_pi (by omega) H Hd U hH
    (fun s hs ↦ (hdiff s hs).hasDerivWithinAt) hlip hwidth hU
  have hcoeff := hamiltonianEnergy_pi_le H Hd
    ⟨fun s hs ↦ (hdiff s hs).hasDerivWithinAt, hlip⟩
  exact hb.trans (div_le_div_of_nonneg_right hcoeff.2.2.2 (by positivity))
end UnitaryProducts.PaperProof
