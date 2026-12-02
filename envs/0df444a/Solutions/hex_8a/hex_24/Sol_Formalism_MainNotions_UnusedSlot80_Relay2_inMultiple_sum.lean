-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:19:21.035038+00:00
-- url     : https://prove2.me/submissions/810178ee-4fa3-4ce5-aa92-b24e54c8a9fa

import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (e : ℕ) (f : LetA O n) {ι : Type}
    (s : Finset ι) (g : ι → W.DD T) (hg : ∀ i ∈ s, Formalism.MainNotions.ArcLiftingSetup.InFP W T c e f (g i)) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T c e f (∑ i ∈ s, g i)  := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, (smul_zero _).symm⟩ 
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨y1, hy1, h1⟩ := hg a (Finset.mem_insert_self a s)
    obtain ⟨y2, hy2, h2⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [h1, h2]
    exact ⟨y1 + y2, add_mem hy1 hy2, (smul_add _ _ _).symm⟩

