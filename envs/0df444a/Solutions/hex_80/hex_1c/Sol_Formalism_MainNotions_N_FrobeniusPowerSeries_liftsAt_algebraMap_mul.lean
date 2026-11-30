-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.liftsAt_algebraMap_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:27:49.410137+00:00
-- url     : https://prove2.me/submissions/fb2ae29b-4dab-41fb-8aa7-6cb1611b9f08

import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsAlt
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_4f.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TruncatedCoefficientPoly
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Theorems.hex_bf.hex_fa.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_algebraMap_mem_invariants
import Theorems.hex_94.hex_ab.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_inI_algebraMap_smul
import Theorems.hex_21.hex_e2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_repVV_smul_invariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_b5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_InFNc_smul
import Theorems.hex_d2.hex_e8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_RepVV_congr
import Theorems.hex_58.hex_2e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_inMultiple_smul
import Theorems.hex_b9.hex_02.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_smulA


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
open TypesA
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (A : ArcP n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {d : ℕ} (bb : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (k₀ : Fin d) {g : W.EE}
    {e : ℕ} (t : O) (h : LiftsAt W A F c bb sol k₀ g e) :
    LiftsAt W A F c bb sol k₀ (algebraMap O W.EE t * g) e := by
  obtain ⟨w₁, z, h1, ⟨Λ', hΛ', h2⟩, h3, h4, h5⟩ := h
  set a := algebraMap O (LetA O n) t with ha_def
  have ha : a ∈ W.AΔ := algebraMap_mem_invariants W t
  refine ⟨a • w₁, a • z, inI_algebraMap_smul W t h1, ⟨Λ', hΛ', ?_⟩, ?_, InFNc_smul W ha h4, ?_⟩
  · rw [smul_comm]
    exact InFNc_smul W ha h2
  · rw [map_smulA, smul_comm]
    exact inMultiple_smul W ha h3
  · have h6 := repVV_smul_invariant W a ha h5
    rw [map_smulA, ← smul_sub]
    refine RepVV_congr W h6 rfl fun k => ?_
    have hat : algebraMap (LetA O n) W.EE a = algebraMap O W.EE t := by
      rw [ha_def, ← IsScalarTower.algebraMap_apply]
    split_ifs
    · rw [hat]; ring
    · rw [mul_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries
