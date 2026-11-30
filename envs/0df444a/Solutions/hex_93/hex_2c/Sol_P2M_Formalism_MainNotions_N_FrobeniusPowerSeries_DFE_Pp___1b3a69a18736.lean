-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFE_Pp___1b3a69a18736
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:02.830436+00:00
-- url     : https://prove2.me/submissions/4587e78a-35ef-41e2-b73f-0c542a30948c

import Mathlib
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Definitions.hex_4e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PpLeHLD
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_73.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeRepresentationOf
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_64.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_ind
import Theorems.hex_08.hex_82.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DYB__D_smulA_ffae23e9ec19
import Theorems.hex_ba.hex_ac.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_mem_A__82981b02288a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DFE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL] (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.DFE
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (j : ℕ) :
    ∀ y ∈ Pp W T c j, W.φD T y ∈ Pp W T c (j + 1) := by
  refine Formalism.MainNotions.UnusedSlot80.Relay2.Pp_ind W T c j _ (by rw [map_zero]; exact (Pp W T c (j + 1)).zero_mem)
    (fun x y hx hy => by rw [map_add]; exact (Pp W T c (j + 1)).add_mem hx hy)
    (fun x hx => by rw [map_neg]; exact (Pp W T c (j + 1)).neg_mem hx) ?_
  intro a ha x hx
  have e : W.φD T (((W.φD T) ^ j) x) = ((W.φD T) ^ (j + 1)) x := by
    rw [pow_succ', Module.End.mul_apply]
  rw [DYB.φD_smulA, e]
  exact Formalism.MainNotions.UnusedSlot80.Relay2.Pp_gen W T c (j + 1) (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_mem_AΔ W ha) hx
end Formalism.MainNotions.N.FrobeniusPowerSeries.DFE
