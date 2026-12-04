-- Prove2me | solution 1 for GlobalTheory.UU.Eqv.mem_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:54.757131+00:00
-- url     : https://prove2.me/submissions/8876846a-26f1-477c-97b3-0c449d1074dd

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RedIffReduction
import Definitions.hex_58.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsZeroOfRed
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionTranslationActsOnExpansionsStatement
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusTorsionToAbelianTorsionThetaAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.Eqv
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UU.Eqv
theorem _root_.solution {W : Type} [CommRing W] [IsDomain W] [Algebra R W] [Module.Finite R W]
    (φ : TF (R := R) F ⟶ TA R W) (z : (TF (R := R) F).left) (U : (TA R W).left.Opens)
    (hU : (U : Set (TA R W).left).Nonempty) : φ.left z ∈ U := by
  obtain ⟨x, hx⟩ := hU
  let p : PrimeSpectrum W := φ.left z
  have e : (TA R W).hom (φ.left z) = (TF (R := R) F).hom z := by
    rw [← Scheme.Hom.comp_apply, Over.w]
  have hp : p.asIdeal = ⊥ := by
    refine Ideal.eq_bot_of_comap_eq_bot (R := R) (eq_bot_iff.2 fun r hr => ?_)
    have h0 : r ∈ PrimeSpectrum.asIdeal (R := R) ((TA R W).hom (φ.left z)) := hr
    rw [e] at h0
    have h1 : algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r) ∈ PrimeSpectrum.asIdeal (R := F) z := h0
    have hz : PrimeSpectrum.asIdeal (R := F) z = ⊥ := @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime _)
    rw [hz, Ideal.mem_bot, map_eq_zero,
      map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))] at h1
    exact Ideal.mem_bot.2 h1
  have hle : p.asIdeal ≤ PrimeSpectrum.asIdeal (R := W) x := hp ▸ bot_le
  exact ((PrimeSpectrum.le_iff_specializes _ _).1 hle).mem_open U.isOpen hx
end GlobalTheory.UU.Eqv
