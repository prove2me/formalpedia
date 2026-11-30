-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.not_sq_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:54.090554+00:00
-- url     : https://prove2.me/submissions/dce0d2aa-c7eb-445f-ad27-9ce60fff67b5

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution {E : Type} [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] (δ : E) (hδ0 : δ ≠ 0)
    (hδ : ∀ φ : E →+* ℂ, starRingEnd ℂ (φ δ) = -φ δ) (Δ : F) (hΔ : algebraMap F E Δ = δ * δ)
    (w : InfinitePlace F) (s : w.Completion) : s * s ≠ algebraMap F w.Completion Δ := by
  intro hs
  let ρ : w.Completion →+* ℝ := InfinitePlace.Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal w)
  let ψ : F →+* ℂ := Complex.ofRealHom.comp (ρ.comp (algebraMap F w.Completion))
  let φ : E →+* ℂ := ComplexEmbedding.lift E ψ
  have h1 : φ δ * φ δ = ((ρ s * ρ s : ℝ) : ℂ) := by
    rw [← map_mul, ← hΔ, ← map_mul, hs]
    exact ComplexEmbedding.lift_algebraMap_apply E ψ Δ
  have h2 : (φ δ).re = 0 := by
    have := congrArg Complex.re (hδ φ)
    rw [Complex.conj_re, Complex.neg_re] at this
    linarith
  have h3 : (φ δ).im = 0 := by
    have := congrArg Complex.re h1
    rw [Complex.mul_re, h2, Complex.ofReal_re] at this
    nlinarith [mul_self_nonneg (ρ s), mul_self_nonneg (φ δ).im]
  exact (map_ne_zero φ).2 hδ0 (Complex.ext h2 h3)
end Formalism.IndefR.Fin.Refl
