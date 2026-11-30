-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.horizontal_frame_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:32.263552+00:00
-- url     : https://prove2.me/submissions/5d20d060-136a-49f1-a24c-0103ca20a027

import Mathlib
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_42.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinrankEqOneOfBijectiveBis
import Theorems.hex_91.hex_19.Thm_Formalism_MainNotions_N_Ln17_finrank_eq_one_of_bijective_bis
import Theorems.hex_d8.hex_42.Thm_Formalism_MainNotions_N_Ln17_exists_horizontal_solutions
import Theorems.hex_b6.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frame_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) :
    Formalism.MainNotions.N.FrobeniusPowerSeries.HorFrameCore W := by
  intro hCA _ A _ T hT c
  have hmod := ((hP9 T hT.1 hCA.2.1 hCA.2.2).2.2 (finrank_eq_one_of_bijective_bis hCA.1)).2
  obtain ⟨d, b, hb⟩ := Formalism.MainNotions.UnusedSlot80.Relay2.frame_exists W T c hmod
  obtain ⟨sol, hsol⟩ := exists_horizontal_solutions W hH hCA T hT.1 c b hb
  exact ⟨d, b, sol, hsol⟩
end Formalism.MainNotions.N.Ln17
