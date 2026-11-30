-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.mem_sm_latD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:11:10.983599+00:00
-- url     : https://prove2.me/submissions/cf1a0911-6858-4e0a-9244-cd4703eaac61

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Theorems.hex_cc.hex_99.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_mem_Nl__f44c1f9e72b7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
theorem _root_.solution (I : BaseId W) (T : LocLat G Qp LL O) (i : ZMod n) (a : PowerSeries O) (x : DV I T) :
    x ∈ Formalism.ExponentWindows.E.sm a ((latD I T).N i) ↔
      ∃ y ∈ W.NΔ T, (letE i : LetA O n) • y = y ∧ x.d = I.d a • y := by
  show x ∈ Submodule.map (LinearMap.lsmul (PowerSeries O) (DV I T) a) (NlΔ I T i) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_NlΔ] at hz
    exact ⟨z.d, hz.1, hz.2, rfl⟩
  · rintro ⟨y, hy, hy', hx⟩
    refine ⟨toDV I y, (mem_NlΔ I T i _).2 ⟨hy, hy'⟩, ?_⟩
    apply DV.d_inj
    rw [LinearMap.lsmul_apply, DV.d_smul, hx]
    rfl
end Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
