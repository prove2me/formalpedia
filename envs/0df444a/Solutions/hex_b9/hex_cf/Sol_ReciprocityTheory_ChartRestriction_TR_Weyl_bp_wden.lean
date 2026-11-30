-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.bp_wden
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:49:03.851072+00:00
-- url     : https://prove2.me/submissions/7c35f159-70e3-4af4-b748-e388f3741f33

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
import Theorems.hex_63.hex_8e.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_split
import Theorems.hex_58.hex_47.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_blk_strictMono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {K : Type*} [Field K] {n : ℕ} (ε : Fin n → Bool) (t : Fin n → K) :
    wdenK ε t = wden (cnt ε true) (t ∘ blk ε true) * wden (cnt ε false) (t ∘ blk ε false) := by
  have hmem : ∀ (b : Bool) (s : Fin (cnt ε b)), ε (blk ε b s) = b := fun b s => by
    have := Finset.orderEmbOfFin_mem (univ.filter fun i : Fin n => ε i = b) rfl s
    simpa [blk] using this
  have hsame : ∀ (b : Bool) (r r' : Fin (cnt ε b)),
      (if blk ε b r < blk ε b r' ∧ ε (blk ε b r) = ε (blk ε b r') then t (blk ε b r) - t (blk ε b r') else 1) =
        (if r < r' then (t ∘ blk ε b) r - (t ∘ blk ε b) r' else 1) := by
    intro b r r'
    rw [hmem b r, hmem b r']
    simp only [and_true, Function.comp_apply, (blk_strictMono ε b).lt_iff_lt]
  have hother : ∀ (b b' : Bool), b ≠ b' → ∀ (r : Fin (cnt ε b)) (s : Fin (cnt ε b')),
      (if blk ε b r < blk ε b' s ∧ ε (blk ε b r) = ε (blk ε b' s) then t (blk ε b r) - t (blk ε b' s) else 1) = 1 := by
    intro b b' hbb r s
    rw [if_neg]
    rintro ⟨_, h⟩
    rw [hmem b r, hmem b' s] at h
    exact hbb h
  unfold wdenK wden
  rw [bp_split ε]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [bp_split ε]
    rw [Finset.prod_eq_one (fun s _ => hother true false (by decide) r s), mul_one]
    exact Finset.prod_congr rfl fun r' _ => hsame true r r'
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [bp_split ε]
    rw [Finset.prod_eq_one (fun s _ => hother false true (by decide) r s), one_mul]
    exact Finset.prod_congr rfl fun r' _ => hsame false r r'
end ReciprocityTheory.ChartRestriction.TR.Weyl
