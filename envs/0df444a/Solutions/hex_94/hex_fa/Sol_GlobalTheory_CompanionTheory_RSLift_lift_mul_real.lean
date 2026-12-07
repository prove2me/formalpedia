-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.lift_mul_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:55.021258+00:00
-- url     : https://prove2.me/submissions/cd31f411-087e-4cca-9172-b4de650b5a3b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_CompanionTheory_RSLift_decU_spec
import Theorems.hex_0e.hex_87.Thm_GlobalTheory_CompanionTheory_RSLift_lift_apply
import Theorems.hex_35.hex_b9.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_mul_finEmb_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
variable (χ : DirichletCharacter ℂ N)
variable {χ} {A : GL (Fin 2) ℝ → ℂ}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (hA : Auto χ A) (g : AdelicGL ℚ 2) {y : GL (Fin 2) ℝ} (hy : 0 < y.det.val) {c : ℂ}
    (hc : ∀ h : GL (Fin 2) ℝ, 0 < h.det.val → A (h * y) = c * A h) :
    lift χ A (g * realEmb y) = c * lift χ A g := by
  obtain ⟨hu, γ, hg⟩ := decU_spec (N := N) g
  have hpos := (decompGL_spec N g).1
  have e : g * realEmb y = diagonal ℚ 2 γ * realEmb (decompGL N g * y) * finEmb ℚ 2 (decU N g) := by
    conv_lhs => rw [hg]
    rw [map_mul, mul_assoc _ (finEmb ℚ 2 (decU N g)), ← realEmb_mul_finEmb_comm, ← mul_assoc,
      mul_assoc (diagonal ℚ 2 γ)]
  have hpos' : 0 < (decompGL N g * y).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hpos hy
  rw [e, lift_apply hA _ hpos' hu, hc _ hpos, lift]
  ring
end GlobalTheory.CompanionTheory.RSLift
