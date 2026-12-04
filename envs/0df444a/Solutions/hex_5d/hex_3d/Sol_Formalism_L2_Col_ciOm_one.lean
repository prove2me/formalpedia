-- Prove2me | solution 1 for Formalism.L2.Col.ciOm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:23:23.659736+00:00
-- url     : https://prove2.me/submissions/a10c4ca7-cfc2-4c15-83ab-e52796b38a40

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a b : ℕ} (mu : E → K) (v : E → ℤ) (sq : K) (Φ : Loc.SF E K a b) (x : (Fin a → E) →ₗ[E] (Fin b → E)) :
    Loc.om mu v sq (1 : (Fin a → E) ≃ₗ[E] (Fin a → E)) (1 : (Fin b → E) ≃ₗ[E] (Fin b → E)) Φ x =
      (mu 1 * (mu 1)⁻¹ * sq ^ (-(v 1) * b) * sq ^ (v 1 * a)) * Φ x := by
  unfold Loc.om
  have e : ((1 : (Fin b → E) ≃ₗ[E] (Fin b → E)).symm.toLinearMap ∘ₗ x ∘ₗ (1 : (Fin a → E) ≃ₗ[E] (Fin a → E)).toLinearMap) = x :=
    LinearMap.ext fun _ => rfl
  rw [e, map_one, map_one, Units.val_one]
end Formalism.L2.Col
