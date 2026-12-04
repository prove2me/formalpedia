-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.saturation_fraction_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:25.829102+00:00
-- url     : https://prove2.me/submissions/7dd58cd5-424c-4db1-b18c-4e41f1843a9d

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_4c.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsBis
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Theorems.hex_4d.hex_93.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_piPs_mem
import Theorems.hex_96.hex_44.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_smul_mem_N__7abbbfbe613b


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
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hSat : SATcore W) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ)
    (f₁ f₂ f' : LetA O n) (h₁ : f₁ ∈ PiPs W) (h₂ : f₂ ∈ PiPs W) (h' : f' ∈ PiPs W) (x : W.DD T)
    (hx : f' • x ∈ W.NΔ T) (hk : ∃ k : ℕ, InFN W T f₁ (lA W ^ k • (f₂ • x))) :
    InFN W T f₁ (f₂ • x) := by
  have hx' : f' • (f₂ • x) ∈ W.NΔ T := by
    rw [smul_smul, mul_comm, ← smul_smul]
    exact GS.smul_mem_NΔ W T (GS.piPs_mem W h₂) hx
  exact hSat hcase T f₁ f' hT h₁ h' (f₂ • x) hx' hk
end Formalism.MainNotions.N.FrobeniusPowerSeries
