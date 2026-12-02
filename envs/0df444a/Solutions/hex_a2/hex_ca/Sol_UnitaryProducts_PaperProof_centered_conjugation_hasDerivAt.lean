-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_conjugation_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:20:34.55617+00:00
-- url     : https://prove2.me/submissions/075a1558-3ad4-4957-b7ee-4a8137eddfb0

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply
public import Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol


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
theorem _root_.solution (Ω D : 𝕄) (σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t)
      (I • adL Ω (evol Ω (-σ) * D * evol Ω σ)) σ := by
  let f : ℝ → 𝕄 := fun t ↦ evol Ω (-t) * D * evol Ω t
  have hcomm (t : ℝ) : Ω * evol Ω t = evol Ω t * Ω := by
    have hh := (commute_evol Ω t).eq
    simp only [smul_mul_assoc, mul_smul_comm] at hh
    exact (smul_right_injective 𝕄 (neg_ne_zero.mpr I_ne_zero)) hh
  change HasDerivAt f (I • adL Ω (f σ)) σ
  have hn : HasDerivAt (fun s : ℝ ↦ evol Ω (-s))
      (I • (Ω * evol Ω (-σ))) σ := by
    have hchain := (hasDerivAt_evol Ω (-σ)).scomp σ (hasDerivAt_neg σ)
    refine hchain.congr_deriv ?_
    rw [neg_one_smul, smul_mul_assoc, neg_smul, neg_neg]
  have hprod : HasDerivAt (fun t : ℝ ↦ evol Ω (-t) * D * evol Ω t)
      (I • adL Ω (f σ)) σ :=
    ((hn.mul_const D).mul (hasDerivAt_evol Ω σ)).congr_deriv (by
      simp only [f, adL_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
        neg_smul, neg_mul, mul_neg, mul_assoc]
      rw [hcomm σ]
      module)
  exact hprod
end UnitaryProducts.PaperProof
