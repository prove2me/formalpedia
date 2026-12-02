-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centeredDuhamel_eq_centeredSymmetrize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:48.781396+00:00
-- url     : https://prove2.me/submissions/a3394b33-a1f3-48cd-812e-dfae5e79cf9d

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_4a.hex_9c.Thm_UnitaryProducts_PaperProof_centered_evolDeriv_duhamel
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (Θ Ωd : 𝕄) :
    centeredDuhamel Θ Ωd = centeredSymmetrize Θ (evolDeriv Θ Ωd) := by
  let F : ℝ → 𝕄 := fun σ ↦ evol Θ σ * Ωd * evol Θ (1 - σ)
  let L := ContinuousLinearMap.mulLeftRight ℂ 𝕄 (evol Θ (-1 / 2))
    (evol Θ (-1 / 2))
  have hF : Continuous F := ((continuous_evol Θ).mul continuous_const).mul
    ((continuous_evol Θ).comp (continuous_const.sub continuous_id))
  have hL (σ : ℝ) : L (F σ) =
      evol Θ (-(1 / 2 - σ)) * Ωd * evol Θ (1 / 2 - σ) := by
    change evol Θ (-1 / 2) * (evol Θ σ * Ωd * evol Θ (1 - σ)) *
      evol Θ (-1 / 2) = _
    calc
      _ = (evol Θ (-1 / 2) * evol Θ σ) * Ωd *
          (evol Θ (1 - σ) * evol Θ (-1 / 2)) := by simp only [mul_assoc]
      _ = _ := by
        rw [← evol_add, ← evol_add,
          show -1 / 2 + σ = -(1 / 2 - σ) by ring,
          show (1 - σ) + -1 / 2 = 1 / 2 - σ by ring]
  have hphase : I * -I = (1 : ℂ) := by simp
  rw [centeredSymmetrize, centered_evolDeriv_duhamel, mul_smul_comm, smul_mul_assoc,
    smul_smul, hphase, one_smul]
  change centeredDuhamel Θ Ωd = L (∫ σ in (0 : ℝ)..1, F σ)
  rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable 0 1)]
  simp_rw [hL]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ evol Θ (-τ) * Ωd * evol Θ τ) (1 / 2) (a := 0) (b := 1)
  norm_num at hsub
  simpa only [centeredDuhamel, neg_div, neg_sub] using hsub.symm
end UnitaryProducts.PaperProof
