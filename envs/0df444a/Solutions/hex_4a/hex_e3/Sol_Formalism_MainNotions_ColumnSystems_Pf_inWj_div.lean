-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.inWj_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:58:35.977616+00:00
-- url     : https://prove2.me/submissions/4152c401-4f24-408a-af00-669e9fad9c50

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n o : ℕ} {σ : RHH O X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hw : w ≠ 0) {τ : Type} {P : MvPolynomial τ (KK O)} {a b : ℕ} (h : InWj w P (a + b)) :
    InWj w (C ((algebraMap O (KK O) w ^ a)⁻¹) * P) b := by
  intro m
  obtain ⟨c, hc⟩ := h m
  refine ⟨c, ?_⟩
  have hw' : algebraMap O (KK O) w ≠ 0 := fun h0 =>
    hw (IsFractionRing.injective O (KK O) (h0.trans (map_zero _).symm))
  rw [MvPolynomial.coeff_C_mul, hc, map_mul, map_mul, map_pow, map_pow, pow_add, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ hw')]
end Formalism.MainNotions.ColumnSystems.Pf
