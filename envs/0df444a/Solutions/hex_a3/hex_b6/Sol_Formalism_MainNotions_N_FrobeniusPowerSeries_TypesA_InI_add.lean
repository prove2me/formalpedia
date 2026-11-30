-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA.InI_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:18.949185+00:00
-- url     : https://prove2.me/submissions/f9b4a6b8-4712-40d0-8a70-a13bdde5eb84

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Theorems.hex_89.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_InFNc_add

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
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
variable (W : LocWach PD LL O v n)
variable {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
theorem _root_.solution {c : ZMod n} {w w' : W.DD T} (h : InI W T c w) (h' : InI W T c w') :
    InI W T c (w + w') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have h1 : (letE (O := O) c : LetA O n) • w = w := h1
  have h1' : (letE (O := O) c : LetA O n) • w' = w' := h1'
  have h2 : ∀ δ ∈ W.DelF, W.γD T δ w = w := h2
  have h2' : ∀ δ ∈ W.DelF, W.γD T δ w' = w' := h2'
  refine ⟨?_, ?_, ?_⟩
  · show (letE (O := O) c : LetA O n) • (w + w') = w + w'
    rw [smul_add, h1, h1']
  · show ∀ δ ∈ W.DelF, W.γD T δ (w + w') = w + w'
    intro δ hδ; rw [map_add, h2 δ hδ, h2' δ hδ]
  · have : W.γ T (w + w') - (w + w') = (W.γ T w - w) + (W.γ T w' - w') := by rw [map_add]; abel
    rw [this]; exact InFNc_add W h3 h3'
end Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
