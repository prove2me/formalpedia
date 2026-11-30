-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.charZero_of_prime_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:04:03.837046+00:00
-- url     : https://prove2.me/submissions/d42edfb3-37aa-4ed9-8292-7a700dccbc2b

import Definitions.hex_27.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaOnLevels
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_e1.hex_78.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentStep
import Definitions.hex_e9.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsCyclotomicCharQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_c3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_l_mem_max
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_N_Ln17_GammaOnLevels_hl0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution [IsDomain O] [IsLocalRing O] (W : LocWach PD LL O v n)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (hl0 : ((PD.p : ℕ) : O) ≠ 0) : CharZero O := by
  obtain ⟨m, hm⟩ := CharP.exists O
  rcases CharP.char_is_prime_or_zero O m with hmp | hm0
  · exfalso
    by_cases hml : m = PD.p
    · subst hml
      exact hl0 (CharP.cast_eq_zero O _)
    · have hcop : Nat.Coprime PD.p m := (Nat.coprime_primes PD.hp hmp).2 (fun h => hml h.symm)
      have hu : IsUnit ((PD.p : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime PD.p m).2 hcop
      have hu' := hu.map (ZMod.castHom (dvd_refl m) O)
      rw [map_natCast] at hu'
      exact (IsLocalRing.mem_maximalIdeal _).1 (ArcLengthOneTwo.l_mem_max W hO) hu'
  · subst hm0
    exact CharP.charP_to_charZero O
end Formalism.MainNotions.N.FrobeniusPowerSeries
