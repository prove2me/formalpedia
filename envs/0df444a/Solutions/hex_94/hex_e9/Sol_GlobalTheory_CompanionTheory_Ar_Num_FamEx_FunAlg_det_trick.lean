-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.det_trick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:45.4819+00:00
-- url     : https://prove2.me/submissions/c6dd6ee8-dbb0-4c35-9ee7-be24981803bc

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
theorem _root_.solution {B : Type} [CommRing B] (J : Ideal B) (hfg : J.FG) (c : B) (h : ∀ x ∈ J, c * x ∈ J ^ 2) :
    ∃ (u : B) (k : ℕ), (∀ x ∈ J, u * x = 0) ∧ u - c ^ k ∈ J := by
  haveI : Module.Finite B J := Module.Finite.iff_fg.2 hfg
  let fJ : Module.End B J := algebraMap B (Module.End B J) c
  have hfx : ∀ x : J, fJ x = c • x := fun x => Module.algebraMap_end_apply B B J c x
  have hrange : LinearMap.range fJ ≤ J • (⊤ : Submodule B J) := by
    rintro _ ⟨x, rfl⟩
    have h1 : ((fJ x : J) : B) ∈ Submodule.map J.subtype (J • (⊤ : Submodule B J)) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul, ← sq, hfx]
      exact h x x.2
    obtain ⟨y, hy, hxy⟩ := h1
    have : y = fJ x := Subtype.ext hxy
    exact this ▸ hy
  obtain ⟨q, hmon, -, hcoef, hq⟩ :=
    LinearMap.exists_monic_and_coeff_mem_pow_and_aeval_eq_zero_of_range_le_smul B fJ J hrange
  refine ⟨q.eval c, q.natDegree, fun x hx => ?_, ?_⟩
  · have h2 : Polynomial.aeval fJ q = algebraMap B (Module.End B J) (q.eval c) := by
      change Polynomial.aeval (algebraMap B (Module.End B J) c) q = _
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    have h3 := LinearMap.congr_fun (h2.symm.trans hq) ⟨x, hx⟩
    have h4 : q.eval c • (⟨x, hx⟩ : J) = 0 := by simpa [Module.algebraMap_end_apply] using h3
    simpa using congrArg Subtype.val h4
  · rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, _root_.one_mul, add_sub_cancel_right]
    refine sum_mem fun i hi => Ideal.mul_mem_right _ _ ?_
    have hi' : i < q.natDegree := Finset.mem_range.1 hi
    exact Ideal.pow_le_self (by omega) (hcoef i)
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
