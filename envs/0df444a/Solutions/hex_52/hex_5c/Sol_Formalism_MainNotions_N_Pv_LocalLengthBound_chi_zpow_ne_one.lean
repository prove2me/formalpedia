-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.chi_zpow_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:42.902379+00:00
-- url     : https://prove2.me/submissions/62e56bb1-0b36-4943-9727-e05390307a40

import Mathlib
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Definitions.hex_74.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSZeroSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_ad.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_zpow_ne_one_of_close
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL' : Type} [Field LL'] {V : Type} [AddCommGroup V] [Module LL' V]
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (k : ℤ) (hk : k ≠ 0) :
    (algebraMap O LL (W.χΓ W.gam : O)) ^ k ≠ 1 := by
  have hs : W.s = 1 := hA.2.1
  have hg := W.gam_gen
  rw [hs, Nat.cast_one] at hg
  have h1 : (1 : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ W.gam : O) - 1) := le_of_eq hg.symm
  have hne : algebraMap O LL (W.χΓ W.gam : O) ≠ 1 := by
    intro h
    rw [h, sub_self, AddValuation.map_zero] at hg
    exact WithTop.top_ne_coe hg
  have hp3 : 3 ≤ PD.p := by have := PD.hp.two_le; have := hA.2.2; omega
  exact Val.zpow_ne_one_of_close v PD.hp W.v_l hp3 _ h1 hne k hk
end Formalism.MainNotions.N.Pv.LocalLengthBound
