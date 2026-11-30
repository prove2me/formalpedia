-- Prove2me | solution 1 for UpperTheory.V.PropA.exists_centres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:36:46.329132+00:00
-- url     : https://prove2.me/submissions/4d413f0d-1328-447c-b841-b71203296891

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_b1.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsAlt
import Definitions.hex_3b.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DetBound
import Definitions.hex_49.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_Growth
import Definitions.hex_30.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsFurther
import Definitions.hex_01.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ImportsBis
import Definitions.hex_d6.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_LteNorm
import Definitions.hex_80.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_NormVal
import Definitions.hex_69.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ExistsCentresLevel
import Theorems.hex_7a.hex_6e.Thm_UpperTheory_V_PropA_twLen_le_growth
import Theorems.hex_40.hex_37.Thm_UpperTheory_V_PropA_exists_centres_level
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d



set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA
open UpperTheory UpperTheory.V UpperTheory.V.PropA
variable {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Module ℤ_[l] X]
namespace UpperTheory.V.PropA
theorem _root_.solution {R c : ℕ} {γ : Module.End ℤ_[l] X} {u : ℤ_[l]} (hX : GenBy l R X) (hγ : Unip γ) (hu : IsLevel l u c) :
    ∃ s : Fin R → ℤ_[l], ∀ e m : ℕ,
      twLen γ u e m ≤ ∑ i, (((max m (jZero l R) + c : ℕ) : ℕ∞) + vl l (s i - e)) := by
  obtain ⟨s, hs⟩ := exists_centres_level γ hX hu (jZero l R)
  refine ⟨s, fun e m => ?_⟩
  refine (twLen_le_growth hX hγ hu e m).trans ?_
  have hm : max m (jZero l R) + c = (jZero l R + c) + (m - jZero l R) := by omega
  have key : ∑ i, (((max m (jZero l R) + c : ℕ) : ℕ∞) + vl l (s i - e))
      = ∑ i, (((jZero l R + c : ℕ) : ℕ∞) + vl l (s i - e)) + ((R * (m - jZero l R) : ℕ) : ℕ∞) := by
    rw [hm]
    simp only [Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [key]
  gcongr
  exact hs e
end UpperTheory.V.PropA
