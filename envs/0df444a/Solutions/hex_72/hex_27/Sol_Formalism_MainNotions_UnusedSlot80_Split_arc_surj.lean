-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split.arc_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:11:06.727804+00:00
-- url     : https://prove2.me/submissions/5b6a1b71-6710-40c0-bbef-d57223db7a19

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len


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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split
theorem _root_.solution [NeZero n] (A : ArcP n) (hA : A.OK) (i : ZMod n) :
    ∃ c ∈ A.cuts, ∃ k < A.len c, c - ((A.len c : ℕ) : ZMod n) + (k : ZMod n) = i := by
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ i + (d : ZMod n) ∈ A.cuts := by
    obtain ⟨c0, hc0⟩ := hA.1
    refine ⟨(c0 - i).val + n, by have := NeZero.pos n; omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, add_sub_cancel]
    exact hc0
  have hd1 := (Nat.find_spec hex).1
  have hdc := (Nat.find_spec hex).2
  obtain ⟨hl1, -, hprev, -⟩ := hA.2.2.1 _ hdc
  have hdl : Nat.find hex ≤ A.len (i + (Nat.find hex : ZMod n)) := by
    by_contra hcon
    push_neg at hcon
    apply Nat.find_min hex (m := Nat.find hex - A.len (i + (Nat.find hex : ZMod n))) (by omega)
    refine ⟨by omega, ?_⟩
    have e : i + ((Nat.find hex - A.len (i + (Nat.find hex : ZMod n)) : ℕ) : ZMod n) =
        i + (Nat.find hex : ZMod n) - ((A.len (i + (Nat.find hex : ZMod n)) : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hcon.le]
      ring
    rw [e]
    exact hprev
  refine ⟨i + (Nat.find hex : ZMod n), hdc, A.len (i + (Nat.find hex : ZMod n)) - Nat.find hex, by omega, ?_⟩
  rw [Nat.cast_sub hdl]
  ring
end Formalism.MainNotions.UnusedSlot80.Split
