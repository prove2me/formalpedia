-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.exists_eO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:02:37.161147+00:00
-- url     : https://prove2.me/submissions/d19ff939-aa93-47f3-a0da-fb8637586c36

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Theorems.hex_07.hex_ba.Thm_Formalism_MainNotions_WachCoordinates_Br_p_ne_zero_O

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
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] (W : LocWach PD LL O v n) {ϖ : O}
    (hϖ : Irreducible ϖ) (hu : ¬ IsUnit (((PD.p : ℕ) : O))) :
    ∃ eO : ℕ, 1 ≤ eO ∧ Associated (((PD.p : ℕ) : O)) (ϖ ^ eO) := by
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible (p_ne_zero_O W) hϖ
  refine ⟨m, Nat.one_le_iff_ne_zero.mpr ?_, hm⟩
  rintro rfl
  exact hu (hm.isUnit_iff.mpr (by rw [pow_zero]; exact isUnit_one))
end Formalism.MainNotions.WachCoordinates.Br
