-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_Split_InFN__pow_23ebe3656539
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:13:28.1952+00:00
-- url     : https://prove2.me/submissions/1f815f23-b79b-4e66-a8b8-b6dfad9da543

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_e0.hex_cd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_pow_apply_succ
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9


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
theorem _root_.solution (T : LocLat G Qp LL O) (M : ℕ) (hq : qA W ∈ W.AΔ)
    (h1 : ∀ x ∈ W.NΔ T, InFN W T (W.π₀ ^ M * qA W) (W.φD T (W.π₀ ^ M • x)))
    {m : W.DD T} (hm : m ∈ W.NΔ T) (k : ℕ) :
    InFN W T (W.π₀ ^ M) (((W.φD T) ^ k) (W.π₀ ^ M • m)) := by
  induction k with
  | zero => exact ⟨m, hm, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, hyeq⟩ := ih
    rw [PhiPowers.pow_apply_succ, hyeq]
    obtain ⟨y', hy', hy'eq⟩ := h1 y hy
    rw [hy'eq, mul_smul]
    exact ⟨qA W • y', PhiPowers.smul_mem_NΔ (W := W) T hq hy', rfl⟩
end Formalism.MainNotions.UnusedSlot80.Split
