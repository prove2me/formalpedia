-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_res_C___34e7b40e9189
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:21.019878+00:00
-- url     : https://prove2.me/submissions/1a4f66de-a111-4a75-9b92-460c6a55af97

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9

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
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) : (C ϖ : PowerSeries O).map (IsLocalRing.residue O) = 0 := by
  have h0 : IsLocalRing.residue O ϖ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  rw [PowerSeries.map_C, h0, map_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
