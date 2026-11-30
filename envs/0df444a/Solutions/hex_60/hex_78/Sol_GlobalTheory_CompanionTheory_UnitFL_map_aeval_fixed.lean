-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.map_aeval_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:00.374604+00:00
-- url     : https://prove2.me/submissions/60b71086-23d2-43b3-bd75-0a895f7693ff

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {n : ℕ} (σ : E ≃ₐ[k] E) (Γ : Matrix (Fin n) (Fin n) E)
    (hΓ : Γ.map σ = Γ) (p : E[X]) :
    (aeval Γ p).map σ = aeval Γ (p.map (σ : E →+* E)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, ← hp, ← hq]
    ext i j
    simp
  | monomial m a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def]
    have h : ((Γ ^ m).map σ) = Γ ^ m := by
      have := (RingHom.mapMatrix (σ : E →+* E)).map_pow Γ m
      have h2 : RingHom.mapMatrix (σ : E →+* E) Γ = Γ := hΓ
      rw [h2] at this
      exact this
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, RingHom.coe_coe] at this ⊢
    rw [map_mul, this]
end GlobalTheory.CompanionTheory.UnitFL
