-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries__A_memA__GG_551bff441285
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:58.631133+00:00
-- url     : https://prove2.me/submissions/c7bf1dfa-ad86-418b-80db-865fac00c5e8

import Definitions.hex_38.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AevalDopMap
import Definitions.hex_00.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoefStep
import Definitions.hex_c9.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_StepOneGG
import Theorems.hex_db.hex_b8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries__A_comm_GG_fad1dc2c4176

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {a : LetA O n} (ha : a ∈ W.AΔ) : W.γA W.gam a ∈ W.AΔ := by
  show ∀ δ ∈ W.DelF, W.γA δ (W.γA W.gam a) = W.γA W.gam a
  intro δ hδ
  rw [γA_comm_GG W, ha δ hδ]
end Formalism.MainNotions.N.FrobeniusPowerSeries
