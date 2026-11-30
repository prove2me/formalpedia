-- Prove2me | solution 1 for PI.VolStabS.FibUniq.fib_eq_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:32:39.271733+00:00
-- url     : https://prove2.me/submissions/6b461c02-220d-4763-b163-f70ce74044dc

import Mathlib
import Definitions.hex_4f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensGen
import Definitions.hex_d9.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibDis
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibUniq
import Theorems.hex_a0.hex_ad.Thm_PI_VolStabS_FibUniq_fib_eq
import Theorems.hex_95.hex_1d.Thm_PI_VolStabS_TensAllW_isOpen_linIndep
import Theorems.hex_c7.hex_c7.Thm_PI_VolStabS_continuous_gramH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.FibUniq
open MeasureTheory Topology Set Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped ENNReal
open scoped TensorProduct
open PI.VolStabS PI.VolStabS.TensAllW
namespace PI.VolStabS.FibUniq
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (hJ : ∀ i j, σ (J j i) = J i j) (a : ℕ) (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R] [T2Space R]
    [SecondCountableTopology R] (hU : IsOpen {r : R | IsUnit r}) (hL : LIP R)
    (μ : Measure (Fin a → Fin M → R ⊗[F] E)) (ν : Measure (HermR R σ a))
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (fib1 fib2 : HermR R σ a → Measure (Fin a → Fin M → R ⊗[F] E))
    (h1 : IsFibreFamily μ (gramR R σ J) Subtype.val {X | LinearIndependent (R ⊗[F] E) X} ν
      univ fib1)
    (h2 : IsFibreFamily μ (gramR R σ J) Subtype.val {X | LinearIndependent (R ⊗[F] E) X} ν
      univ fib2) : fib1 = fib2 :=
  fib_eq h1 h2 (continuous_gramH R σ hσ J hJ) (fun _ => rfl) Subtype.val_injective
    (isOpen_linIndep (Module.finBasis F E) R hU hL)
end PI.VolStabS.FibUniq
