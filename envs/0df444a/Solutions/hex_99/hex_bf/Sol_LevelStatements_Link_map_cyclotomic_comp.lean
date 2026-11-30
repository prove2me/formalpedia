-- Prove2me | solution 1 for LevelStatements.Link.map_cyclotomic_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:54.173328+00:00
-- url     : https://prove2.me/submissions/f146834d-18a1-4a7d-9966-a33faeb20f59

import Mathlib
import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Definitions.hex_ed.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PowValMemPrimitiveRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Link
open PowerSeries
namespace LevelStatements.Link
theorem _root_.solution {O LL : Type} [CommRing O] [Field LL] [CharZero LL] [Algebra O LL]
    (ρ : PowerSeries O →ₐ[O] PowerSeries LL) (ζ : LL) (hρ : 1 + ρ X = C ζ * exp LL) (m : ℕ) :
    ρ (((Polynomial.cyclotomic m O).comp (Polynomial.X + 1) : Polynomial O) : PowerSeries O) =
      Polynomial.aeval (C ζ * exp LL) (Polynomial.cyclotomic m LL) := by
  have key : ∀ p : Polynomial O, ρ (p : PowerSeries O) = Polynomial.aeval (ρ X) p := by
    intro p
    have h := Polynomial.algHom_ext (f := ρ.comp (Polynomial.coeToPowerSeries.algHom O))
      (g := Polynomial.aeval (ρ X)) (by simp)
    have hp := AlgHom.congr_fun h p
    simpa using hp
  rw [key, Polynomial.aeval_comp]
  have h1 : Polynomial.aeval (ρ X) (Polynomial.X + 1 : Polynomial O) = C ζ * exp LL := by
    rw [map_add, Polynomial.aeval_X, map_one, add_comm, hρ]
  rw [h1, ← Polynomial.map_cyclotomic m (algebraMap O LL), Polynomial.aeval_map_algebraMap]
end LevelStatements.Link
