-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.posTL_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:12.043713+00:00
-- url     : https://prove2.me/submissions/54d463f1-7f9e-4017-892e-3bf7e253b7d4

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Theorems.hex_65.hex_ff.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_mem
import Theorems.hex_2b.hex_a7.Thm_Formalism_MainNotions_Proposition5Numerics_mem_LLset
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
section Letters
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
variable {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
private theorem fr_mono_of_valid (hV : Fr.Valid L₁ N₁) (j : ℤ) :
    ∀ i i' : ℕ, i ≤ i' → i' < r → Fr.fr j i ≤ Fr.fr j i' := by
  intro i i' hii' hi'
  induction i' with
  | zero => rw [Nat.le_zero.mp hii']
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact le_trans (ih (by omega) (by omega)) (hV.2.2.1 j k (by omega)).le
    · rw [le_antisymm hii' h]
end Letters
section Reals
end Reals
section Sizes
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
end Sizes
end Formalism.MainNotions.Proposition5Numerics
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
variable {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (x : TL J nL r) :
    Fr.fr (segZ x.1 - 1) (r - 1) < posTL Fr x ∧ posTL Fr x ≤ Fr.fr (segZ x.1) (r - 1) ∧
      posOf n' (posTL Fr x) ∈ Fr.TT := by
  obtain ⟨j, l | m⟩ := x
  · have hl : l.val < (Fr.LLset (segZ j)).card := by rw [← hnL j]; exact l.2
    have hm := llPos_mem Fr (segZ j) l.val hl
    rw [mem_LLset] at hm
    refine ⟨hm.1.1, ?_, hm.2⟩
    exact le_trans hm.1.2.le (fr_mono_of_valid Fr hV _ 0 (r - 1) (Nat.zero_le _) (by omega))
  · refine ⟨?_, ?_, (hV.2.2.2.2.1 _ _ (by omega)).1⟩
    · have h1 := hV.2.2.2.1 (segZ j - 1)
      rw [sub_add_cancel] at h1
      exact lt_of_lt_of_le h1 (fr_mono_of_valid Fr hV _ 0 _ (Nat.zero_le _) (by omega))
    · exact fr_mono_of_valid Fr hV _ _ _ (by omega) (by omega)
end Formalism.MainNotions.Proposition5Numerics
