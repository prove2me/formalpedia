-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_______cc_98fda44dbcc3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:38:39.413794+00:00
-- url     : https://prove2.me/submissions/8db9517f-ff02-4edb-a8cc-8c985a62e6a0

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
theorem _root_.solution (hR : RD W) : constantCoeff (W.γ₀ W.gam W.π₀₁) = 0  := by
  obtain ⟨⟨w1, hw1⟩, _, ⟨w3, hw3⟩, _⟩ := hR
  have hp1 : 1 ≤ PD.p - 1 := by have := PD.hp.two_le; omega
  have hc0 : PowerSeries.constantCoeff W.π₀₁ = 0 := by
    have h1 : PowerSeries.constantCoeff W.π₀₁ =
        PowerSeries.constantCoeff (((w1 : LetA O n) 0) * PowerSeries.X ^ (PD.p - 1)) :=
      congrArg PowerSeries.constantCoeff (congrFun hw1 0)
    rw [h1, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
  have h3 : PowerSeries.constantCoeff (W.γ₀ W.gam W.π₀₁ - W.π₀₁) =
      PowerSeries.constantCoeff (((w3 : LetA O n) 0) * W.π₀₁ * (W.π₀₁ + (PD.p : PowerSeries O))) :=
    congrArg PowerSeries.constantCoeff (congrFun hw3 0)
  simpa [map_sub, map_mul, hc0] using h3



