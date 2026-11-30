-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_chart_t4_current_for_core_ratio_P
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T09:18:28.136622+00:00
-- url     : https://prove2.me/submissions/f7db90c2-bd7e-48b4-b97e-40d4e9f0df37
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_04.hex_09.Def_HodgeComputerFourPlusTwoWormholeBridge
import Definitions.hex_76.hex_da.Def_HodgeComputerFourPlusTwoRatioChartFrame
import Theorems.hex_c6.hex_54.Thm_HodgeComputer_FourPlusTwoResidual_exists_ratio_chart_derivations_from_delta_frame
import Theorems.hex_83.hex_bf.Thm_HodgeComputer_FourPlusTwoResidual_exists_t4_current_on_core_dehomogenized_P
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

theorem solution
    {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 4) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin 4) ℂ) K]
    (δ : Fin 4 → Derivation ℤ K K)
    (hδ : ∀ (i : Fin 4) (p : MvPolynomial (Fin 4) ℂ),
      δ i (algebraMap (MvPolynomial (Fin 4) ℂ) K p) =
        algebraMap (MvPolynomial (Fin 4) ℂ) K (MvPolynomial.pderiv i p))
    (a s t P : K)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hP : a ^ 6 * P = algebraMap (MvPolynomial (Fin 4) ℂ) K core)
    (hSrc : a ^ 6 * t ^ 3 = algebraMap (MvPolynomial (Fin 4) ℂ) K coreSource) :
    ∃ (Dr Ds Dt : Derivation ℤ K K) (qr qs qt : K),
      RatioChartT4Witness Dr Ds Dt a s t P qr qs qt ∧
        (∀ z : K, δ 1 z = Dr z / a) ∧
        (∀ z : K, δ 2 z = (Dt z - s / t * Ds z) / a) ∧
        (∀ z : K, δ 3 z = Ds z / (a * t)) := by
  obtain ⟨Dr, Ds, Dt, hFrame⟩ :=
    exists_ratio_chart_derivations_from_delta_frame δ a s t ha ht
  obtain ⟨qr, qs, qt, hW⟩ :=
    exists_t4_current_on_core_dehomogenized_P δ Dr Ds Dt a s t P ha ht hP hSrc hFrame
  -- Unpack frame conjuncts for the three operator identities.
  obtain ⟨_, _, h1, h2, h3⟩ := hFrame
  exact ⟨Dr, Ds, Dt, qr, qs, qt, hW, h1, h2, h3⟩
