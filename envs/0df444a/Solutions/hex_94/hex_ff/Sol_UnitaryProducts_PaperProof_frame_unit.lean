-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:17:41.819748+00:00
-- url     : https://prove2.me/submissions/35a3dcbd-ae07-445c-80e3-60965179e10e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Theorems.hex_ba.hex_65.Thm_UnitaryProducts_PaperProof_frame_bound_of_primitive_eq
public import Theorems.hex_98.hex_89.Thm_UnitaryProducts_PaperProof_centered_evolution_pair
public import Theorems.hex_16.hex_ad.Thm_UnitaryProducts_PaperProof_centered_frame_integrand
public import Theorems.hex_85.hex_0d.Thm_UnitaryProducts_Paper_regulated_evolution_rounded
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_3e.hex_a7.Thm_UnitaryProducts_Prose_regulated_sub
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H U V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hHr : IsRegulated H 0 1)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) (b : ℝ) :
    |‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ -
        ‖centeredUnitFrameIntegral H V T b T‖| ≤
      ∫ t in (0 : ℝ)..T,
        ‖deriv (centeredUnitFrameIntegral H V T b) t * centeredUnitFrameIntegral H V T b t‖ := by
  have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTn : (T : ℝ) ≠ 0 := hTp.ne'
  let Hb := fun s ↦ H s - (b * s) • (1 : 𝕄)
  have hHbr : IsRegulated Hb 0 1 := Prose.regulated_sub hHr
    (Prose.regulated_of_continuousOn (by fun_prop))
  have hs (t : ℝ) : sample T (t / T) = (clock t : ℝ) / T := by
    simp only [sample, show (T : ℝ) * (t / T) = t by field_simp]
  have hKbr : IsRegulated (fun t ↦ Hb (t / T)) 0 T := regulated_rescale hTp hHbr
  have hGbr : IsRegulated (fun t ↦ Hb (sample T (t / T))) 0 T := by
    simpa only [hs, clock] using rounded_hamiltonian_regulated Hb T
  obtain ⟨Ub, Vb, hUb, hVb, hdist, hphase⟩ := centered_evolution_pair hT hU hV b
  have hprimitive : EqOn (centeredUnitFrameIntegral H V T b)
      (frameIntegral (fun t ↦ Hb (t / T)) (fun t ↦ Hb (sample T (t / T))) Vb 0)
      (Icc (0 : ℝ) T) := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1, hu.2.trans ht.2⟩
    dsimp only [frameIntegrand, Hb]
    rw [hphase]
    have he := centered_frame_integrand (H (u / T)) (H (sample T (u / T))) (V u)
      (b * (u / T)) (b * sample T (u / T))
      ((b / T) * ∫ x in (0 : ℝ)..u, (clock x : ℝ)) (hV.2.2.1 u huT)
    simp only [Complex.coe_smul, hs] at he
    simp only [hs]
    rw [he]
    congr 2
    ring
  have hbound := frame_bound_of_primitive_eq hTp.le hKbr hGbr hUb hVb hprimitive
  rw [hdist] at hbound
  have hproduct := regulated_evolution_rounded.2 H hH (T : ℝ) T hTp hT V
    (by simpa only [sample, clock, mul_div_assoc] using hV)
  have hhalf : (T : ℝ) / (2 * T) = 1 / 2 := by field_simp
  simp only [div_self hTn, one_smul, hhalf] at hproduct
  rw [hproduct] at hbound
  exact hbound
end UnitaryProducts.PaperProof
