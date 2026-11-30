-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.kills_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:16.171269+00:00
-- url     : https://prove2.me/submissions/1fbcca07-8047-445b-a332-22da77386bc9

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (i : ZMod n) {a b x : LetA O n} (ha : Formalism.MainNotions.LiftingTheory.Kills W F i a)
    (hb : Formalism.MainNotions.LiftingTheory.Kills W F i b) (hx : x ∈ Ideal.span {a, b}) : Formalism.MainNotions.LiftingTheory.Kills W F i x := by
  obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.1 hx
  intro y hy
  rw [add_smul, mul_smul, mul_smul]
  exact (Formalism.MainNotions.LiftingTheory.Nimg W F i).add_mem ((Formalism.MainNotions.LiftingTheory.Nimg W F i).smul_mem r (ha y hy))
    ((Formalism.MainNotions.LiftingTheory.Nimg W F i).smul_mem s (hb y hy))
end Formalism.MainNotions.CrystallineLiftingInputs
