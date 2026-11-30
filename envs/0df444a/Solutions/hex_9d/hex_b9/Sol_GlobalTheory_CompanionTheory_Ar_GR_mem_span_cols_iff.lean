-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.mem_span_cols_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:38.646798+00:00
-- url     : https://prove2.me/submissions/427e1e9a-e261-430e-9309-40b9cd006fa0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace GlobalTheory.CompanionTheory.Ar.GR
private theorem sum_smul_cols_eq_mul_vec {C R X : Type} [Field C] [CommRing R] [Algebra R C]
    [Fintype X] (B : Matrix X X C) (c : X → R) :
    (∑ j, c j • fun x => B x j) = B *ᵥ fun j => algebraMap R C (c j) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]
end GlobalTheory.CompanionTheory.Ar.GR
end

set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
namespace GlobalTheory.CompanionTheory.Ar.GR
theorem _root_.solution {C R X : Type} [Field C] [CommRing R] [Algebra R C] [Fintype X]
    [DecidableEq X] (B : Matrix X X C) (hB : IsUnit B.det) (u : X → C) :
    u ∈ Submodule.span R (Set.range fun j x => B x j) ↔
      ∀ j, ∃ r : R, algebraMap R C r = (B⁻¹ *ᵥ u) j := by
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have hinv' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ j
    refine ⟨c j, ?_⟩
    rw [sum_smul_cols_eq_mul_vec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    have e : (fun j => algebraMap R C (c j)) = B⁻¹ *ᵥ u := funext hc
    rw [sum_smul_cols_eq_mul_vec, e, Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.Ar.GR
