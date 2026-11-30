-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split.sum_arcs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:02:37.172238+00:00
-- url     : https://prove2.me/submissions/43a3e88a-5be3-4764-bf02-6769dda292cf

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_51.hex_54.Thm_Formalism_MainNotions_UnusedSlot80_Split_arc_inj
import Theorems.hex_72.hex_27.Thm_Formalism_MainNotions_UnusedSlot80_Split_arc_surj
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
theorem _root_.solution [NeZero n] (A : ArcP n) (hA : A.OK) {M : Type} [AddCommMonoid M] (f : ZMod n → M) :
    ∑ c ∈ A.cuts, ∑ k ∈ Finset.range (A.len c), f (c - ((A.len c : ℕ) : ZMod n) + (k : ZMod n)) =
      ∑ i, f i := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => x.1 - ((A.len x.1 : ℕ) : ZMod n) + (x.2 : ZMod n))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨c₁, k₁⟩ h₁ ⟨c₂, k₂⟩ h₂ h
    rw [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := arc_inj A hA h₁.1 h₂.1 h₁.2 h₂.2 h
    rfl
  · intro i _
    obtain ⟨c, hc, k, hk, h⟩ := arc_surj A hA i
    exact ⟨⟨c, k⟩, Finset.mem_sigma.2 ⟨hc, Finset.mem_range.2 hk⟩, h⟩
end Formalism.MainNotions.UnusedSlot80.Split
