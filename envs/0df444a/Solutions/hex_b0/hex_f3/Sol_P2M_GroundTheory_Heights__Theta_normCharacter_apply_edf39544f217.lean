-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_normCharacter_apply_edf39544f217
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:59:37.14373+00:00
-- url     : https://prove2.me/submissions/3dc266dc-331f-4d12-9298-49a65e732030

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  ComplexConjugate WithZero
open GroundTheory.Global
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E] [IsTotallyComplex E]
variable (LL : Type*) [Field LL] [CharZero LL] (ι : LL →+* ℂ)
variable {E LL ι}
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (I : idealsPrimeTo ((normCharacter E LL ι).modulus)) :
    (((normCharacter E LL ι).toHom I : LLˣ) : LL) =
      ((FractionalIdeal.absNorm ((I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
        FractionalIdeal (𝓞 E)⁰ E) : ℚ) : LL) := by
  change algebraMap ℚ LL ((absNormUnits E (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : ℚˣ) : ℚ) = _
  rw [absNormUnits_apply, eq_ratCast]
end GroundTheory.Heights₂.Theta
