-- Prove2me | solution 1 for UnitaryProducts.continuous_log_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:18.572469+00:00
-- url     : https://prove2.me/submissions/3a0bda40-3546-4c8d-b1b6-995da66368ad

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
section
@[expose] public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
namespace UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem phase_unitary (c : ℝ) : Complex.exp (I*(c:ℂ)) ∈ unitary ℂ := by
  rw [Unitary.mem_iff_star_mul_self, Complex.star_def, Complex.conj_mul',
    Complex.norm_exp_I_mul_ofReal]
  norm_num
private theorem evol_scalar_sub (c : ℝ) (A : 𝕄) :
    evol (((c:ℂ) • 1)-A) 1 = Complex.exp (-I*(c:ℂ)) • NormedSpace.exp (I • A) := by
  have he : -I • (((c:ℂ) • (1:𝕄))-A) = algebraMap ℂ 𝕄 (-I*(c:ℂ))+I • A := by
    rw [Algebra.algebraMap_eq_smul_one]; module
  let +nondep : NormedAlgebra ℚ 𝕄 := .restrictScalars ℚ ℂ 𝕄
  rw [evol,one_smul,he,NormedSpace.exp_add_of_commute (Algebra.commutes _ _)]
  rw [← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
end UnitaryProducts
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {X : Type*} [TopologicalSpace X] [NeZero d]
    (W : X → unitary 𝕄) (α : X → ℝ) (hW : Continuous W) (hα : Continuous α)
    (hcut : ∀ s, Complex.exp (-I * (α s : ℂ)) ∉ spectrum ℂ (W s : 𝕄)) :
    ∃ G : X → 𝕄, Continuous G ∧ (∀ s, (G s).IsHermitian) ∧
      ∀ s, evol (G s) 1 = (W s:𝕄) ∧ ‖G s-((α s+π:ℝ):ℂ) • 1‖ < π := by
  -- Step 1: rotate by `e^{i(α+π)}`; the cut moves to `-1`, so `u = e^{i(α+π)} W` avoids `-1`.
  let z : X → ℂ := fun s ↦ Complex.exp (I*((α s+π:ℝ):ℂ))
  let u : X → unitary 𝕄 := fun s ↦ ⟨z s • (W s:𝕄),
    Unitary.smul_mem_of_mem (phase_unitary (α s+π)) (W s).property⟩
  have huc : Continuous u := ((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (hα.add continuous_const)))).smul
      (continuous_subtype_val.comp hW)).subtype_mk _
  have hu : ∀ s, ‖((u s:unitary 𝕄):𝕄)-1‖ < 2 := by
    intro s
    apply (Unitary.norm_sub_one_lt_two_iff (u s).property).mpr
    intro hneg
    have hs : (-1:ℂ) ∈ z s • spectrum ℂ (W s:𝕄) := by
      rwa [← spectrum.smul_eq_smul (z s) (W s:𝕄) (spectrum.nonempty _)]
    obtain ⟨y,hy,he⟩ := hs
    have hz : z s*Complex.exp (-I*(α s:ℂ)) = -1 := by
      dsimp only [z]; rw [← Complex.exp_add]
      convert Complex.exp_pi_mul_I using 1 ; push_cast ; ring_nf
    have hye : y=Complex.exp (-I*(α s:ℂ)) :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) (he.trans hz.symm)
    exact hcut s (hye ▸ hy)
  have hu' : ∀ s, u s ∈ Metric.ball (1:unitary 𝕄) 2 := fun s ↦ by
    simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, OneMemClass.coe_one] using hu s
  -- Step 2: Mathlib's principal logarithm, `u = e^{iA}` with `A` continuous and `‖A‖ < π`.
  let A : X → selfAdjoint 𝕄 := fun s ↦ Unitary.argSelfAdjoint (u s)
  have hAc : Continuous A := Unitary.continuousOn_argSelfAdjoint.comp_continuous huc hu'
  have hAn : ∀ s, ‖(A s:𝕄)‖ < π := fun s ↦ by
    have hmem := (Unitary.openPartialHomeomorph (A := 𝕄)).map_source' (hu' s)
    rw [Unitary.openPartialHomeomorph_target, Metric.mem_ball, dist_zero_right] at hmem
    exact hmem
  -- Step 3: undo the rotation, `G = (α + π) - A`; it is continuous, Hermitian, and `e^{-iG} = W`.
  let G : X → 𝕄 := fun s ↦ ((α s+π:ℝ):ℂ) • 1-(A s:𝕄)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact ((Complex.continuous_ofReal.comp (hα.add continuous_const)).smul continuous_const).sub
      (continuous_subtype_val.comp hAc)
  · refine fun s ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.sub ?_ (A s).property)
    exact (show IsSelfAdjoint ((α s+π:ℝ):ℂ) from by simp [isSelfAdjoint_iff]).smul
      (show IsSelfAdjoint (1:𝕄) from by simp [isSelfAdjoint_iff])
  · intro s
    refine ⟨?_, ?_⟩
    · have he : NormedSpace.exp (I • (A s:𝕄)) = (u s:𝕄) := by
        exact congrArg (fun v : unitary 𝕄 ↦ (v:𝕄)) (expUnitary_argSelfAdjoint (hu s))
      change evol (((α s+π:ℝ):ℂ) • 1-(A s:𝕄)) 1 = _
      rw [evol_scalar_sub,he]
      change Complex.exp (-I*((α s+π:ℝ):ℂ)) • (Complex.exp (I*((α s+π:ℝ):ℂ)) • (W s:𝕄)) = _
      rw [smul_smul, ← Complex.exp_add, show -I*((α s+π:ℝ):ℂ)+I*((α s+π:ℝ):ℂ)=0 by ring,
        Complex.exp_zero, one_smul]
    · rw [show G s-((α s+π:ℝ):ℂ) • 1 = -(A s:𝕄) by dsimp [G]; abel, norm_neg]
      exact hAn s
end UnitaryProducts
