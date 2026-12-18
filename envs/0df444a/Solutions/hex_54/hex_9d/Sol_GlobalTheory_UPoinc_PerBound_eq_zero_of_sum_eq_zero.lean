-- Prove2me | solution 1 for GlobalTheory.UPoinc.PerBound.eq_zero_of_sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:17:36.297467+00:00
-- url     : https://prove2.me/submissions/25711c40-2a1a-4eaa-a037-f63f7cdac9c6

import Mathlib
import Definitions.hex_6b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupRegularOverModuliPointStatement
import Definitions.hex_a6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRegularThetaSetupCoverStatement
import Definitions.hex_c5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicTraitLiftFiniteThroughPointStatement
import Definitions.hex_21.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSingletonOfIsFiniteOfIsClosedImageStatement
import Definitions.hex_b8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassicalTraitPeriodsBoundedBelowStatement
import Definitions.hex_a5.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowNormValLeUnitaryThetaFiniteModelsStatement
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_73.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalTraitPeriodsBoundedBelowClosedPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_2b.hex_18.Thm_GlobalTheory_CharRank_finrank_le_min
import Theorems.hex_59.hex_86.Thm_GlobalTheory_UPoinc_UTrait_finrank_le_min
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.PerBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {C : UCompact Xo c} {X₁ : USetup C} {p : ℕ} [Fact p.Prime] {z₁ : X₁.M.Z}
namespace GlobalTheory.UPoinc.PerBound
theorem _root_.solution (hpq : ¬ 1 ≤ Dw.p + Dw.q) (T : UTrait Xo c) (x : T.P.D.toPre.X) : x = 0 := by
  have hr := UTrait.finrank_le_min E H Dw l Xo c T
  have h0 : Module.finrank (𝓞 E) T.P.D.toPre.X = 0 := by omega
  have : Module.Finite (𝓞 E) T.P.D.toPre.X := Module.Finite.of_restrictScalars_finite ℤ _ _
  obtain ⟨a, ha, hax⟩ := Module.finrank_eq_zero_iff.1 h0 x
  obtain ⟨n, hn, b, hb⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha)
  have h : n • x = 0 := by
    rw [← algebraMap_smul (𝓞 E) n x, hb, mul_comm, mul_smul, hax, smul_zero]
  exact (smul_eq_zero.1 h).resolve_left hn
end GlobalTheory.UPoinc.PerBound
