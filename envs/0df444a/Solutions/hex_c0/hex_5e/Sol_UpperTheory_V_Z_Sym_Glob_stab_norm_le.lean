-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:23:05.467125+00:00
-- url     : https://prove2.me/submissions/3df759af-89b9-4770-9ed0-388cb1b9be64

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (γ : U3 Δ) (i j : Fin 3) (σ : F →+* ℝ) :
    σ (((γ : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j).re ^ 2 - Δ * ((γ : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j).im ^ 2) ≤ 1 := by
  set A : Matrix (Fin 3) (Fin 3) (Lsq F Δ) := (γ : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) with hA
  have hu : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp γ.2
  have hjj := congrArg QuadraticAlgebra.re (congrFun (congrFun hu j) j)
  have resum : ∀ (s : Finset (Fin 3)) (f : Fin 3 → Lsq F Δ), (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have key : ∀ z : Lsq F Δ, (star z * z).re = z.re ^ 2 - Δ * z.im ^ 2 := by
    intro z
    simp
    ring
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply, resum, key] at hjj
  have hnn : ∀ z : Lsq F Δ, 0 ≤ σ (z.re ^ 2 - Δ * z.im ^ 2) := by
    intro z
    have := hneg σ
    rw [map_sub, map_mul, map_pow, map_pow]
    nlinarith [sq_nonneg (σ z.re), sq_nonneg (σ z.im)]
  have hs := congrArg σ hjj
  rw [map_sum] at hs
  have hsum : ∑ k, σ ((A k j).re ^ 2 - Δ * (A k j).im ^ 2) = 1 := by
    rw [hs]
    exact (congrArg σ (QuadraticAlgebra.re_one)).trans (map_one σ)
  rw [← hsum]
  exact Finset.single_le_sum (f := fun k => σ ((A k j).re ^ 2 - Δ * (A k j).im ^ 2))
    (fun k _ => hnn (A k j)) (Finset.mem_univ i)
end UpperTheory.V.Z.Sym.Glob
