-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.cocycle_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:19:14.377744+00:00
-- url     : https://prove2.me/submissions/a56108cc-e4bf-4d28-8c04-400bc6738b61

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Theorems.hex_18.hex_b4.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot___e5607a617508
import Theorems.hex_09.hex_e3.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_inj
import Theorems.hex_68.hex_1c.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__753441a3469d
import Theorems.hex_6d.hex_56.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__979835256bf3
import Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {W}
variable (W)
attribute [instance] Coord.acg Coord.mod
variable {W}
variable {I : BaseId W} {T : LocLat G Qp LL O}
variable [NeZero n]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (C : Coord W I T) (y z : ZMod n → C.V) :
    (latOf C).IsCocycle y z ↔ (tot C y, tot C z) ∈ W.wachCocyclesDelta T := by
  rw [mem_Z1DΔ]
  constructor
  · intro h
    refine ⟨?_, fun δ hδ => tot_Δ C y δ hδ, fun δ hδ => tot_Δ C z δ hδ⟩
    rw [← tot_dγ, ← tot_dφ]
    exact congrArg (tot C) h
  · rintro ⟨h, -, -⟩
    exact tot_inj C (by rw [tot_dγ, tot_dφ]; exact h)
end Formalism.MainNotions.WachCoordinates.Br
