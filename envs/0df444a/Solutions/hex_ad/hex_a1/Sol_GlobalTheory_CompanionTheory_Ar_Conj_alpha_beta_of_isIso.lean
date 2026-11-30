-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.alpha_beta_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:58.724149+00:00
-- url     : https://prove2.me/submissions/b5093ad1-20ed-4964-9bf0-b13b4cfa0158

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Theorems.hex_e5.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_hw_rel
import Theorems.hex_82.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_am_rel
import Theorems.hex_6d.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_frob_mul_eq_one
import Theorems.hex_26.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Conj_dotProduct_beta
import Theorems.hex_38.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_transH_apply
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_T_formal_isomorphism_transport
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type)
    [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R d O) (φ ψ : Pt R 1 d) (lam : PS R 2 d),
    IsIso B B₂ φ ψ lam →
      (∀ u, alpha B p (((lin φ 1).map (· ^ p)).mulVec u) = transH φ ψ lam (alpha B₂ p u)) ∧
        ∀ y, beta B p (transH φ ψ lam y) = ((lin ψ 1).transpose.map (· ^ p)).mulVec (beta B₂ p y) := by
  intro R _ p _ _ d O _ _ B B₂ φ ψ lam h
  obtain ⟨i1, -, -, -, -, hpair⟩ := GlobalTheory.T.formal_isomorphism_transport R d O B B₂ φ ψ lam h
  have H1 := IsoAlpha.hw_rel p h
  have H2 := IsoAlpha.am_rel p h
  have A : ∀ u, alpha B p (((lin φ 1).map (· ^ p)).mulVec u) = transH φ ψ lam (alpha B₂ p u) := by
    intro u
    rw [alpha_apply, alpha_apply, transH_apply]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.mulVec_mulVec, H1]
    · change (am B p).transpose.mulVec (((lin φ 1).map (· ^ p)).mulVec u) =
        (lin ψ 1).transpose.mulVec ((am B₂ p).transpose.mulVec u +
          (bil lam 1 1).transpose.mulVec ((hw B₂ p).mulVec u))
      have t : (am B₂ p).transpose + (bil lam 1 1).transpose * hw B₂ p =
          (lin φ 1).transpose * ((am B p).transpose * (lin φ 1).map (· ^ p)) := by
        have := congrArg Matrix.transpose H2
        simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc] using this
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mulVec_mulVec, t,
        ← Matrix.mul_assoc, ← Matrix.transpose_mul, i1, Matrix.transpose_one, Matrix.one_mul]
  refine ⟨A, fun y => ?_⟩
  have key : ∀ v, ((lin φ 1).map (· ^ p)).mulVec v ⬝ᵥ beta B p (transH φ ψ lam y) = v ⬝ᵥ beta B₂ p y := fun v => by
    rw [dotProduct_beta, A, hpair, ← dotProduct_beta]
  have k2 : ((lin φ 1).map (· ^ p)).transpose.mulVec (beta B p (transH φ ψ lam y)) = beta B₂ p y := by
    have k3 : ∀ v, v ⬝ᵥ ((lin φ 1).map (· ^ p)).transpose.mulVec (beta B p (transH φ ψ lam y)) =
        v ⬝ᵥ beta B₂ p y := fun v => by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, key]
    funext i
    simpa using k3 (Pi.single i 1)
  rw [← k2, Matrix.mulVec_mulVec, Matrix.transpose_map, ← Matrix.transpose_mul,
    IsoAlpha.frob_mul_eq_one p i1, Matrix.transpose_one, Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.Ar.Conj
