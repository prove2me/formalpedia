-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.exists_enriched_executions
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T15:58:48.549601+00:00
-- url     : https://prove2.me/submissions/9ac0eb5b-98c4-40b7-a7eb-42432f17535b

import Mathlib
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.VPVNP.RAMSortRouting
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.StackLanguage
section

namespace OAI

namespace RationalHitting.TMTime
open Turing

lemma exec_add {α : Type*} (step : α → Option α) (s t : ℕ) (a : α) :
    exec step (s+t) a = (exec step s a).bind (exec step t) := by
  induction s generalizing a with
  | zero => simp [exec]
  | succ s ih =>
    simp only [Nat.succ_add,exec,ih,Option.bind_assoc]

lemma exec_trans {α : Type*} {step : α → Option α} {s t : ℕ} {a b c : α}
    (h : exec step s a = some b) (h' : exec step t b = some c) :
    exec step (s+t) a = some c := by rw [exec_add,h,Option.bind_some,h']

namespace OneToZero
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

end OneToZero
end RationalHitting.TMTime

namespace RationalHitting.StackLanguage
open Turing
open RationalHitting.TMTime
variable {K : Type} [DecidableEq K]

/-- Exact big-step correctness in real TM2 steps, with no unbounded internal
state or alphabet. -/
theorem eval_compiles {p : Program K} {s v : Store K} {t : ℕ}
    (h : Eval p s v t) (main : Program K) (ps : List (Program K)) :
    exec (TM2.step (machine main)) t (cfg (p::ps) s) = some (cfg ps v) := by
  induction h generalizing ps with
  | skip s => rfl
  | push k b s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | drop k s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | transfer a b s =>
    cases hh : s a with
    | nil => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
    | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
  | @seq p q s u v t w hp hq ihp ihq =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.seq p q::ps) s) =
        some (cfg (p::q::ps) s) := by rfl
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (q::ps)) (ihq ps))
  | @branchNone k p q r s v t hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (p::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchFalse k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (q::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchTrue k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (r::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @whileNil k p s hh =>
    simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
  | @whileCons k p s u v t w hh hp hw ihp ihw =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.loop k p::ps) s) =
        some (cfg (p::.loop k p::ps) s) := by
      cases hv : s k with
      | nil => exact (hh hv).elim
      | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hv]
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (.loop k p::ps)) (ihw ps))

/-- Entry and halting are one actual macrostep apiece. -/
theorem complete_run {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t) :
    exec (TM2.step (machine p)) (t+2) ⟨some none,none,s⟩ = some ⟨none,none,v⟩ := by
  have he : exec (TM2.step (machine p)) 1 ⟨some none,none,s⟩ = some (cfg [p] s) := rfl
  have hf : exec (TM2.step (machine p)) 1 (cfg [] v) = some ⟨none,none,v⟩ := rfl
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    exec_trans he (exec_trans (eval_compiles h p []) hf)

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.VPVNP.RAMSortNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortPulse
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

private theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- A rising segment at cut `a` followed by a falling segment at cut `b`
forms one cyclic pulse of length `n - a + b`. -/
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [ite_eq_left (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortLayers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

variable [LinearOrder α]

private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCorrect
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The network sorts every Boolean block into a single run of zeros and a
single run of ones in the requested order. -/
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

/-- Batcher's ascending network sorts the entire block. -/
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortPerm
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.Procedures
section

namespace OAI

namespace RationalHitting

namespace TimeBound

/-- These certificates imply an ordinary fixed positive-coefficient, positive-
degree power bound. This prevents any hidden superpolynomial time allowance. -/
theorem growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc p.eval n*q.eval n ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
         _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

end TimeBound
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

variable {K L : Type} [DecidableEq K] [DecidableEq L]

attribute [instance] Procedure.finite Procedure.decEq

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : B → C}

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Feasibility
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem fst (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) ca Prod.fst := ⟨Procedure.fst ca cb⟩
theorem snd (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) cb Prod.snd := ⟨Procedure.snd ca cb⟩

theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.TimeBound

end RationalHitting.TimeBound

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure
namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

end Feasible
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Tabulation
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

end Feasible

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem fst : Poly (Prod.fst : A×B → A) := Feasible.fst code code
@[fun_prop] theorem snd : Poly (Prod.snd : A×B → B) := Feasible.snd code code
@[fun_prop] theorem subtypeVal (P : A → Prop) : Poly (Subtype.val : {a // P a} → A) :=
  (Feasible.id (code : A → List Bool)).recode _ _ _ Subtype.val (by intro a; rfl) (by intro a; rfl)

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul




end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.TeamSorting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSorting

open VPVNP RAMSort

/-- Power-of-two padding requires strictly fewer than twice the original number of blocks. -/
theorem padding_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  by_cases he : r = 1
  · simp [he]
  · have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < r by omega)
    rw [Nat.pred_eq_sub_one] at hpred
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < r by omega)
    have h : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    calc
      _ = 2 ^ ((Nat.clog 2 r - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 ^ (Nat.clog 2 r - 1) * 2 := Nat.pow_succ ..
      _ < 2 * r := by omega

section BoundaryChecks

open TeamRecords

variable {Word : Type*} [Zero Word]

end BoundaryChecks

end TeamSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G I : Type*} [Group G]

variable (Γ : Subgroup G) (z : G)

/-- Evaluating a branch by the motion selected for its index. -/
theorem branch_step (x : G) (i : Cosets (intersection Γ z)) :
    branch Γ z x i = coset Γ (step Γ z i * x) := by
  rw [← Quotient.out_eq i] at ⊢
  change coset Γ (z * i.out * x) = _
  rw [Quotient.out_eq]
  rfl

variable [Fintype (Cosets (intersection Γ z))]

/-- The j-fold Hecke iterate on a frame is the uniform average over all words of length j. -/
theorem iterate_words (f : Cosets Γ → ℝ) (j : ℕ) (x : G) :
    (average Γ z)^[j] f (coset Γ x) =
      ((Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹)^j *
        ∑ w : Fin j → Cosets (intersection Γ z), f (coset Γ (motion (step Γ z) j w * x)) := by
  induction j generalizing x with
  | zero => simp [motion]
  | succ j ih =>
    let I := Cosets (intersection Γ z)
    rw [Function.iterate_succ_apply', average_coset]
    simp_rw [branch_step, ih, ← mul_sum]
    rw [← mul_assoc, pow_succ']
    congr 1
    let e := Fin.consEquiv (n := j) (fun _ => I)
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    apply sum_congr rfl
    rintro ⟨a, w⟩ _
    simp [motion, e, Fin.consEquiv, mul_assoc]

/-- The rational distribution acts on all frames by the same table of group elements. -/
theorem cesaro_words (f : Cosets Γ → ℝ) (n : ℕ) (x : G) :
    ((n : ℝ)+1)⁻¹ * ∑ j : Fin (n+1), (average Γ z)^[j.val] f (coset Γ x) =
      ∑ s : Samples (Cosets (intersection Γ z)) n,
        (weight _ n s : ℝ) * f (coset Γ (motion (step Γ z) s.1.val s.2 * x)) := by
  simp_rw [iterate_words, Fintype.sum_sigma, weight, Rat.cast_mul, Rat.cast_inv, Rat.cast_add,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, mul_sum, mul_assoc]
  push_cast
  rfl

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondenceDomain
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (Γ : Subgroup G)

private theorem mem_expanded (S : Subgroup Γ) (D : Set G) (x : G) :
    x ∈ expandedTile Γ S D ↔ ∃ i : Cosets S, (i.out : G)⁻¹ * x ∈ D := by
  simp [expandedTile, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The translates making up the expanded domain are disjoint as sets. -/
theorem disjoint_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) :
    Pairwise (fun i j : Cosets S => Disjoint ((i.out : G) • D) ((j.out : G) • D)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hi hj
  have e : i.out⁻¹ = j.out⁻¹ := (hd x).unique hi hj
  exact hij (Quotient.out_injective (inv_inj.mp e))

/-- The expanded domain has a unique representative for the action of the smaller group. -/
theorem exact_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) (x : G) :
    ∃! h : S, ((h : Γ) : G) * x ∈ expandedTile Γ S D := by
  obtain ⟨a, ha, hu⟩ := hd x
  let i := coset S a⁻¹
  have hi : i.out * a ∈ S := by
    have e : coset S a⁻¹ = coset S i.out := (Quotient.out_eq i).symm
    simpa using QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  let h : S := ⟨i.out * a, hi⟩
  refine ⟨h, (mem_expanded Γ S D _).mpr ⟨i, ?_⟩, ?_⟩
  · change (i.out : G)⁻¹ * (((i.out : G) * a) * x) ∈ D
    simpa [mul_assoc] using ha
  · intro k hk
    obtain ⟨j, hj⟩ := (mem_expanded Γ S D _).mp hk
    have he : j.out⁻¹ * (k : Γ) = a := hu _ (by simpa [mul_assoc] using hj)
    have hkj : (k : Γ) = j.out * a := by rw [← he]; simp
    have hji : j = i := by
      rw [← Quotient.out_eq j]
      apply Eq.symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [← hkj]
    apply Subtype.ext
    simpa [h, hji] using hkj

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- The expanded domain is Borel whenever the chosen tile is Borel. -/
theorem measurableSet_expandedTile (S : Subgroup Γ) [Countable (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) : MeasurableSet (expandedTile Γ S D) :=
  MeasurableSet.iUnion fun _ => hD.const_smul _

/-- The expanded domain is a measure-theoretic fundamental domain. -/
theorem fundamental_expandedTile (S : Subgroup Γ) [Countable (Cosets S)] {D : Set G}
    (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain S (expandedTile Γ S D) μ :=
  IsFundamentalDomain.mk' (measurableSet_expandedTile Γ S hD).nullMeasurableSet
    (exact_expandedTile Γ S hd)

/-- Translating the domain by `z` turns a domain for `H` into one for `z H z⁻¹`. -/
theorem fundamental_translatedTile (z : G) [Countable (Cosets (intersection Γ z))]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain (intersection Γ z⁻¹) (z • expandedTile Γ (intersection Γ z) D) μ := by
  apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ _ hD).const_smul z).nullMeasurableSet
  intro x
  obtain ⟨a, ha, hu⟩ := exact_expandedTile Γ (intersection Γ z) hd (z⁻¹ * x)
  let e := conjugateIndex Γ z
  have he (b : intersection Γ z) :
      e b • x ∈ z • expandedTile Γ (intersection Γ z) D ↔
        ((b : Γ) : G) * (z⁻¹ * x) ∈ expandedTile Γ (intersection Γ z) D := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change z⁻¹ * ((z * _ * z⁻¹) * x) ∈ _ ↔ _
    simp [mul_assoc]
  refine ⟨e a, (he a).mpr ha, ?_⟩
  intro b hb
  obtain ⟨b, rfl⟩ := e.surjective b
  exact congrArg e (hu b ((he b).mp hb))

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCorrespondenceHaar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Finset Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (μ : Measure G) [μ.IsMulLeftInvariant]

private theorem integral_expanded (S : Subgroup Γ) [Fintype (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (f : G → ℝ≥0∞) :
    ∫⁻ x in expandedTile Γ S D, f x ∂μ =
      ∑ i : Cosets S, ∫⁻ x in D, f ((i.out : G) * x) ∂μ := by
  rw [expandedTile, lintegral_iUnion (fun i : Cosets S => hD.const_smul (i.out : G))
    (disjoint_expandedTile Γ S hd), tsum_fintype]
  apply sum_congr rfl
  intro i _
  exact ((measurePreserving_smul (i.out : G) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) f D).symm

variable (z : G) [Countable Γ] [Fintype (Cosets (intersection Γ z))]
    [Fintype (Cosets (intersection Γ z⁻¹))]

private theorem integral_correspondence {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (f : G → ℝ≥0∞) (hf : ∀ (a : Γ) x, f ((a : G) * x) = f x) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (step Γ z i * x) ∂μ =
      (Fintype.card (Cosets (intersection Γ z⁻¹)) : ℝ≥0∞) * ∫⁻ x in D, f x ∂μ := by
  let E := expandedTile Γ (intersection Γ z) D
  let E' := expandedTile Γ (intersection Γ z⁻¹) D
  have hi := integral_expanded Γ μ (intersection Γ z) hD hd (fun x => f (z * x))
  have ht : ∫⁻ x in E, f (z * x) ∂μ = ∫⁻ x in z • E, f x ∂μ :=
    (measurePreserving_smul z μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _) f E
  have he : ∫⁻ x in z • E, f x ∂μ = ∫⁻ x in E', f x ∂μ :=
    (fundamental_translatedTile Γ z hD hd μ).setLIntegral_eq
      (fundamental_expandedTile Γ _ hD hd μ) f (fun a x => hf a.val x)
  have hj := integral_expanded Γ μ (intersection Γ z⁻¹) hD hd f
  simpa [step, mul_assoc, hf, E, E', nsmul_eq_mul] using hi.symm.trans (ht.trans (he.trans hj))

/-- Conjugate subgroups in the Hecke correspondence have equal indices in the lattice.
Here the ambient Haar measure is scaled to assign mass one to the base tile. -/
theorem card_intersection_inv {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) :
    Fintype.card (Cosets (intersection Γ z)) = Fintype.card (Cosets (intersection Γ z⁻¹)) := by
  have h := integral_correspondence Γ μ z hD hd (fun _ => 1) (fun _ _ => rfl)
  simpa [hn] using h

/-- Integrating the unnormalized Hecke sum over a fundamental domain multiplies the
integral of a nonnegative observable by the covering index. -/
theorem stationary_branch_integrals {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) (f : Cosets Γ → ℝ≥0∞) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (branch Γ z x i) ∂μ =
      (Fintype.card (Cosets (intersection Γ z)) : ℝ≥0∞) * ∫⁻ x in D, f (coset Γ x) ∂μ := by
  simp_rw [branch_step]
  rw [card_intersection_inv Γ μ z hD hd hn]
  apply integral_correspondence Γ μ z hD hd (fun x => f (coset Γ x))
  intro a x
  apply congrArg f
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp

/-- The finite branch images of a tile, counted with multiplicity, give exactly
the index times the quotient Haar measure. -/
theorem sum_map_branches {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) :
    ∑ i : Cosets (intersection Γ z), (μ.restrict D).map (fun x => branch Γ z x i) =
      Fintype.card (Cosets (intersection Γ z)) • tileHaar Γ μ D := by
  ext A hA
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hb (i : Cosets (intersection Γ z)) : Measurable (fun x => branch Γ z x i) := by
    simp_rw [branch_step]
    exact hc.comp (measurable_const_mul _)
  have hm := stationary_branch_integrals Γ μ z hD hd hn (A.indicator (fun _ => 1))
  have measure_preimage (g : G → Cosets Γ) (hg : Measurable g) :
      (∫⁻ x in D, A.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂μ) =
        μ.restrict D (g ⁻¹' A) := by
    have eqfn : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (g x)) =
        (g ⁻¹' A).indicator (fun _ => 1) := by
      ext x
      by_cases h : g x ∈ A <;> simp [Set.indicator, h]
    rw [eqfn, lintegral_indicator (hA.preimage hg)]
    simp
  rw [measure_preimage (coset Γ) hc] at hm
  simp_rw [measure_preimage (fun x => branch Γ z x _) (hb _)] at hm
  simpa [Measure.finsetSum_apply, Measure.map_apply, hb, hc, hA, tileHaar, Measure.smul_apply,
    nsmul_eq_mul] using hm

/-- Haar stationarity for the actual normalized real Hecke operator. -/
theorem integral_average {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) (f : Cosets Γ → ℝ) (hf : Measurable f)
    (hi : Integrable f (tileHaar Γ μ D)) :
    ∫ x, average Γ z f x ∂(tileHaar Γ μ D) = ∫ x, f x ∂(tileHaar Γ μ D) := by
  let I := Cosets (intersection Γ z)
  let ψ (i : I) (x : G) := branch Γ z x i
  let ν (i : I) := (μ.restrict D).map (ψ i)
  let m := tileHaar Γ μ D
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hψ (i : I) : Measurable (ψ i) := by
    simp only [ψ, branch_step]
    exact hc.comp (measurable_const_mul _)
  have hmeas : Measurable (average Γ z f) := by
    apply measurable_from_quotient.mpr
    change Measurable (fun x => (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x))
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => hf.comp (hψ i)))
  have hsum : ∑ i, ν i = (Fintype.card I : ℝ≥0∞) • m := by
    rw [Nat.cast_smul_eq_nsmul]
    exact sum_map_branches Γ μ z hD hd hn
  have hiν (i : I) : Integrable f (ν i) := by
    have h := hi.smul_measure (ENNReal.natCast_ne_top (Fintype.card I))
    change Integrable f ((Fintype.card I : ℝ≥0∞) • m) at h
    rw [← hsum, integrable_finsetSum_measure] at h
    exact h i (mem_univ i)
  have hind : Nonempty I := ⟨coset (intersection Γ z) 1⟩
  have hnI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  change ∫ x, average Γ z f x ∂((μ.restrict D).map (coset Γ)) = ∫ x, f x ∂m
  rw [integral_map hc.aemeasurable hmeas.aestronglyMeasurable]
  change ∫ x in D, (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x) ∂μ = _
  rw [integral_const_mul, integral_finsetSum (f := fun i x => f (ψ i x)) univ (fun i _ => (hiν i).comp_measurable (hψ i))]
  have hmap (i : I) : ∫ x in D, f (ψ i x) ∂μ = ∫ x, f x ∂(ν i) :=
    (integral_map (hψ i).aemeasurable (hiν i).aestronglyMeasurable).symm
  simp_rw [hmap]
  rw [← integral_finsetSum_measure (fun i _ => hiν i), hsum, integral_smul_measure]
  simp [hnI]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J : Type*} [Fintype G] [Fintype H] [DecidableEq H]

omit [Fintype H] in
private theorem nonempty_fiber (p : G → H) (hp : Function.Surjective p) (t : H) :
    (fiber p t).Nonempty := by
  obtain ⟨x, hx⟩ := hp t
  exact ⟨x, by simp [fiber, hx]⟩

section Group

variable [Group G] [Group H]

/-- Lemma 5.3. The expectation of the translated dot product on a fixed deck
residue is the dot product of two histograms divided by the kernel order. -/
theorem residueMean_correlation (π : G →* H) (hπ : Function.Surjective π)
    (A B : G → ℚ) (c : H) :
    residueMean π (fun h => ∑ x, A (h * x) * B x) c =
      (∑ v : H, histogram π A (c * v) * histogram π B v) / (fiber π 1).card := by
  unfold residueMean histogram
  rw [fiber_card_eq_kernel π hπ c]
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, sum_translate π A c]
  rw [← sum_fiberwise univ π (fun x => histogram π A (c * π x) * B x)]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  rfl

end Group

variable [DecidableEq J]

private theorem sum_children {R : Type*} [AddCommMonoid R] (π : G → H) (ρ : H → J)
    (f : G → R) (c : J) :
    (∑ v ∈ fiber ρ c, histogram π f v) = histogram (ρ ∘ π) f c := by
  unfold histogram fiber
  exact sum_fiberwise_eq_sum_filter univ _ π f |>.trans (by simp)

/-- Refining the residue of a uniform translation. Among the children of a
given residue one minimizes the exact rational conditional expectation and
attains a score at most the parent's. This applies to every level of the
congruence tower, including the last level of individual translations. -/
theorem exists_minimizing_child (π : G → H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (f : G → ℚ) (c : J) :
    ∃ v ∈ fiber ρ c,
      (∀ w ∈ fiber ρ c, residueMean π f v ≤ residueMean π f w) ∧
        residueMean π f v ≤ residueMean (ρ ∘ π) f c := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (fiber ρ c) (residueMean π f) (nonempty_fiber ρ hρ c)
  refine ⟨v, hv, hmin, ?_⟩
  have hcard (w : H) : 0 < ((fiber π w).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber π hπ w)
  have htotal : 0 < ((fiber (ρ ∘ π) c).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber _ (hρ.comp hπ) c)
  have hsum (w : H) (hw : w ∈ fiber ρ c) :
      histogram π (fun _ => residueMean π f v) w ≤ histogram π f w := by
    simpa [histogram, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ (hcard w)).mp (hmin w hw)
  have hall := sum_le_sum hsum
  rw [sum_children, sum_children] at hall
  apply (le_div_iff₀ htotal).2
  simpa [histogram, nsmul_eq_mul, mul_comm] using hall

end CoverDeck

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J B : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq H] [Fintype B]

omit [Fintype H] in
private theorem increment_expand (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) :
    increment prior candidate mean h = offset prior candidate mean +
      2 * ∑ b, ∑ x, candidate b (h * x) * prior b x := by
  simp only [increment, offset, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hinv :
      (∑ x, (candidate b (h * x) - mean b)^2) = ∑ x, (candidate b x - mean b)^2 :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun x => (candidate b x - mean b)^2)
  calc
    _ = (∑ x, (candidate b (h * x) - mean b)^2) -
        (∑ x, 2 * prior b x * mean b) +
        ∑ x, 2 * (candidate b (h * x) * prior b x) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hinv, ← sum_sub_distrib, ← sum_add_distrib]

/-- The computed score is the actual conditional expected increase of the
squared deviation used to choose motions in §6. -/
theorem conditionalScore_eq (π : G →* H) (hπ : Function.Surjective π)
    (prior candidate : B → G → ℚ) (mean : B → ℚ) (c : H) :
    conditionalScore π prior candidate mean c =
      residueMean π (increment prior candidate mean) c := by
  unfold conditionalScore
  simp_rw [← residueMean_correlation π hπ]
  simp_rw [residueMean, histogram, increment_expand]
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm]
  have hk : (fiber π c).card ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ c
    exact card_ne_zero.mpr ⟨x, by simp [fiber, hx]⟩
  have hn : ((fiber π c).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn, mul_div_assoc]
  simp only [div_eq_mul_inv, sum_mul]

/-- The deterministic choice computed from the histograms is a child and its
expected squared-deviation increment is no greater than at the previous level. -/
theorem chooseResidue_le_parent [DecidableEq J] (π : G →* H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : J) (children : List H) (hchildren : ∀ v, v ∈ children ↔ ρ v = c) :
    ∃ v, chooseResidue (conditionalScore π prior candidate mean) children = some v ∧
      ρ v = c ∧ residueMean π (increment prior candidate mean) v ≤
        residueMean (ρ ∘ π) (increment prior candidate mean) c := by
  obtain ⟨w, hw, _, hwle⟩ :=
    exists_minimizing_child (⇑π) hπ ρ hρ (increment prior candidate mean) c
  have hw' : w ∈ children := (hchildren w).2 (mem_filter.mp hw).2
  cases hh : children.argmin (conditionalScore π prior candidate mean) with
  | none =>
    exact False.elim (List.not_mem_nil (List.argmin_eq_none.mp hh ▸ hw'))
  | some v =>
    refine ⟨v, hh, (hchildren v).mp (List.argmin_mem hh), ?_⟩
    have hle := List.le_of_mem_argmin hw' hh
    rw [conditionalScore_eq π hπ, conditionalScore_eq π hπ] at hle
    exact hle.trans hwle

end CoverDeck

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckTower
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

private theorem reduction_comp (q : ℕ) {e d l : ℕ} (he : e ≤ d) (hd : d ≤ l) :
    (productReduction q he) ∘ (productReduction q hd) = productReduction q (he.trans hd) := by
  funext x i
  change deckReduction he (deckReduction hd (x i)) = deckReduction (he.trans hd) (x i)
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) (x i)
  rw [← ha]
  rfl

/-- The deterministic digit decision on p. 21 for the product tower: choosing
the first minimizing child in a supplied address ordering keeps the parent's
conditional expectation bound. -/
theorem choose_product_digit {B : Type*} [Fintype B] (q d l : ℕ) (hd : d+1 ≤ l)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ)
    (c : Fin q → Deck d) (children : List (Fin q → Deck (d+1)))
    (hchildren : ∀ v, v ∈ children ↔ productReduction q (Nat.le_succ d) v = c) :
    let π := productReduction q hd
    ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore π prior candidate mean) children =
        some v ∧ productReduction q (Nat.le_succ d) v = c ∧
      CoverDeck.residueMean π (CoverDeck.increment prior candidate mean) v ≤
        CoverDeck.residueMean (productReduction q ((Nat.le_succ d).trans hd))
          (CoverDeck.increment prior candidate mean) c := by
  have h := CoverDeck.chooseResidue_le_parent (productReduction q hd)
    (productReduction_surjective q hd) (productReduction q (Nat.le_succ d))
    (productReduction_surjective q (Nat.le_succ d)) prior candidate mean c children hchildren
  rwa [reduction_comp] at h

/-- From depth two onwards, every product residue has exactly the fixed
number of children stated in Lemma 5.3. -/
theorem product_children_card (q d : ℕ) (c : Fin q → Deck (d+2)) :
    (CoverDeck.fiber (productReduction q (show d+2 ≤ d+3 by omega)) c).card = 7^(3*q) := by
  let π := productReduction q (show d+2 ≤ d+3 by omega)
  have hs := productReduction_surjective q (show d+2 ≤ d+3 by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Fintype.card_fun,
    Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  have hg : tileCount (d+3) = (7^3)*tileCount (d+2) := by
    rw [tileCount_eq (d+1),tileCount_eq d,pow_succ]; ring
  rw [hg,mul_pow,← pow_mul] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs c]
  have hp : 0 < tileCount (d+2)^q := by
    rw [tileCount_eq]; exact pow_pos (Nat.mul_pos (by positivity) tileCount_two_bounds.1) _
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreMath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open CoverDeck Finset

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

omit [Fintype B] [Fintype H] in
private theorem shifted_hist (π : G →* H) (hπ : Function.Surjective π) (f : G → ℕ)
    (s : ℚ) (v : H) : histogram π (fun g => (f g : ℚ) - s) v =
      ((histogram π f v : ℕ) : ℚ) - (fiber π 1).card * s := by
  simp only [histogram, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum]
  rw [fiber_card_eq_kernel π hπ v]

omit [Fintype B] [Fintype H] in
private theorem cast_hist (π : G →* H) (f : G → ℕ) (v : H) :
    histogram π (fun g => (f g : ℚ)) v = ((histogram π f v : ℕ) : ℚ) := by
  simp [histogram]

private theorem dot_shift (π : G →* H) (hπ : Function.Surjective π) (A C : G → ℕ) (s : ℚ) (c : H) :
    (∑ v, histogram π (fun g => (C g : ℚ)) (c*v) * histogram π (fun g => (A g : ℚ) - s) v) =
      ((∑ v, histogram π C (c*v)*histogram π A v : ℕ) : ℚ) -
        (∑ v, ((histogram π C v : ℕ) : ℚ)) * ((fiber π 1).card * s) := by
  simp only [cast_hist, shifted_hist π hπ, mul_sub, sum_sub_distrib, ← sum_mul, Nat.cast_sum, Nat.cast_mul]
  have he : (∑ i, ((histogram π C (c*i) : ℕ) : ℚ)) = ∑ i, ((histogram π C i : ℕ) : ℚ) :=
    Equiv.sum_comp (Equiv.mulLeft c) (fun v => ((histogram π C v : ℕ) : ℚ))
  rw [he]

/-- For a fixed candidate the exact rational score equals a translation-independent
offset plus a positive multiple of the nonnegative integer numerator. -/
theorem score_affine (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) :
    ∃ K : ℚ, ∀ c, conditionalScore π (fun b g => (A b g : ℚ) - base b)
      (fun b g => (C b g : ℚ)) mean c = K + 2 * (numerator π A C c : ℚ) / (fiber π 1).card := by
  let den : ℚ := (fiber π 1).card
  refine ⟨offset (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean -
    2 * (∑ b, (∑ v, ((histogram π (C b) v : ℕ) : ℚ)) * (den * base b)) / den, ?_⟩
  intro c
  simp only [conditionalScore, dot_shift π hπ, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    numerator, Nat.cast_sum, Nat.cast_mul, den]
  ring

/-- The order computed from the unsigned dot products is exactly the order used by
the paper's conditional-expectation rule on centered arrays, ties included. -/
theorem score_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean c ≤
      conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean d ↔
      numerator π A C c ≤ numerator π A C d := by
  obtain ⟨K,h⟩ := score_affine π hπ A C base mean
  have hn : 0 < (fiber π 1).card := Finset.card_pos.mpr ⟨1, by simp [fiber]⟩
  rw [h c, h d, add_le_add_iff_left, div_le_div_iff_of_pos_right (show (0:ℚ) < (fiber π 1).card by exact_mod_cast hn),
    mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by norm_num), Nat.cast_le]

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateMath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open CoverDeck Finset

variable {B G : Type*} [Fintype B] [Fintype G] [Group G]

private theorem unshifted (A C : B → G → ℕ) (base mean : B → ℚ) :
    uniformScore A C base mean =
      ∑ t, ((∑ g, (((C t g : ℚ) - mean t)^2 - 2*((A t g : ℚ) - base t)*mean t)) +
        2*((∑ g, (C t g : ℚ)) * ((∑ g, (A t g : ℚ)) - Fintype.card G * base t) / Fintype.card G)) := by
  let π : G →* PUnit.{1} := 1
  have hπ : Function.Surjective π := fun v => ⟨1, Subsingleton.elim ..⟩
  have h := conditionalScore_eq π hπ (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean PUnit.unit
  have hf (u : PUnit.{1}) : fiber π u = Finset.univ := by ext; simp [fiber]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [uniformScore, conditionalScore, offset, residueMean, histogram, hf, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fintype.card_unique, Nat.cast_one, one_mul] using h.symm

omit [Fintype B] [Group G] in
private theorem squareSum (A C : G → ℕ) (base mean : ℚ) :
    (∑ g, (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean)) =
      (∑ g, (C g : ℚ)*(C g : ℚ)) - 2*(∑ g, (C g : ℚ))*mean +
        (Fintype.card G : ℚ)*mean^2 - 2*((∑ g, (A g : ℚ)) - Fintype.card G * base)*mean := by
  have term (g) : (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean) =
      ((C g : ℚ)*(C g : ℚ) - (C g : ℚ)*(2*mean) + mean^2) - ((A g : ℚ)-base)*(2*mean) := by ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The exact rational score after multiplication by the common positive denominator
differs from the signed integer numerator by a candidate-independent constant. -/
theorem scaled_eq (D : ℕ) (T : B → ℕ) (A : B → G → ℕ) (base mean : B → ℚ)
    (hT : ∀ t, (D : ℚ)*(base t + mean t) = (T t : ℚ)) :
    ∃ K : ℚ, ∀ C : B → G → ℕ,
      (D : ℚ)*Fintype.card G * uniformScore A C base mean =
        K + ((positive D A C : ℕ) : ℚ) - ((negative T C : ℕ) : ℚ) := by
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨∑ t, (D : ℚ)*n*(n*mean t^2 - 2*((∑ g, (A t g : ℚ))-n*base t)*mean t), ?_⟩
  intro C
  rw [unshifted, positive, negative]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [squareSum, ← hT t]
  change (D : ℚ)*n * (((∑ g, (C t g : ℚ)*(C t g : ℚ)) - 2*(∑ g, (C t g : ℚ))*mean t +
    n*mean t^2 - 2*((∑ g, (A t g : ℚ)) - n*base t)*mean t) +
    2*((∑ g, (C t g : ℚ))*((∑ g, (A t g : ℚ)) - n*base t)/n)) = _
  dsimp only [n] at hn ⊢
  field_simp
  ring

/-- Cross-addition of the two unsigned channels compares the complete rational scores. -/
theorem score_le_iff (D : ℕ) (hD : 0 < D) (T : B → ℕ) (A C C' : B → G → ℕ)
    (base mean : B → ℚ) (hT : ∀ t, (D : ℚ)*(base t+mean t) = T t) :
    uniformScore A C base mean ≤ uniformScore A C' base mean ↔
      positive D A C + negative T C' ≤ positive D A C' + negative T C := by
  obtain ⟨K,hK⟩ := scaled_eq D T A base mean hT
  have hn : (0:ℚ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  rw [← mul_le_mul_iff_right₀ (mul_pos hd hn), hK C, hK C']
  constructor
  · intro h
    exact_mod_cast (show ((positive D A C : ℕ) : ℚ) + negative T C' ≤
      ((positive D A C' : ℕ) : ℚ) + negative T C by linarith)
  · intro h
    have h' : ((positive D A C : ℕ) : ℚ) + negative T C' ≤ ((positive D A C' : ℕ) : ℚ) + negative T C := by
      exact_mod_cast h
    linarith

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeRotation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- Rotation through a full turn is the identity. -/
theorem rotation_two_pi : rotation (2*π) = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

/-- The frame rotation depends continuously on its real angle. -/
theorem continuous_rotation : Continuous rotation := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem irrational_angle : Irrational (arccos (-5/7) / (2*π)) := by
  rintro ⟨q,hq⟩
  have hx : cos (arccos (-5/7)) = -5/7 := cos_arccos (by norm_num) (by norm_num)
  have hy : arccos (-5/7) = ((2*q : ℚ):ℝ) * π := by
    push_cast
    rw [eq_div_iff (by positivity : (2*π:ℝ)≠0)] at hq
    linarith
  have nv := niven ⟨2*q,hy⟩ ⟨-5/7, by simpa using hx⟩
  rw [hx] at nv
  norm_num at nv

/-- Every closed subgroup of the real frame group containing the quaternion contains
all the rotations fixing its center. -/
theorem all_rotation_mem {H : Subgroup SL} (hclosed : IsClosed (H : Set SL))
    (hz : elliptic ∈ H) (t : ℝ) : rotation t ∈ H := by
  let angles : AddSubgroup ℝ :=
    { carrier := rotation ⁻¹' H
      zero_mem' := by change rotation 0 ∈ H; rw [rotation_zero]; exact H.one_mem
      add_mem' := fun {a b} ha hb => by
        change rotation (a+b) ∈ H; rw [rotation_add]; exact H.mul_mem ha hb
      neg_mem' := fun {a} ha => by change rotation (-a) ∈ H; rw [rotation_neg]; exact H.inv_mem ha }
  have hpair : AddSubgroup.closure {arccos (-5/7), 2*π} ≤ angles := by
    apply (AddSubgroup.closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨hz, ?_⟩
    change rotation (2*π) ∈ H
    rw [rotation_two_pi]; exact H.one_mem
  have hd := (dense_addSubgroupClosure_pair_iff.mpr irrational_angle).mono hpair
  have ht := hd t
  change t ∈ closure (rotation ⁻¹' (H : Set SL)) at ht
  rwa [(hclosed.preimage continuous_rotation).closure_eq] at ht

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCoverDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

private theorem gamma_add_le (d k : ℕ) : gamma (d+k) ≤ gamma d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (gamma_next _).trans ih

private theorem gamma_index (d k : ℕ) :
    (gamma (d+2+k)).relIndex (gamma (d+2)) = (7^3)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show d+2+(k+1) = d+2+k+1 by omega]
    rw [← Subgroup.relIndex_mul_relIndex _ (gamma (d+2+k)) _ (gamma_next _) (gamma_add_le _ _)]
    have h := layer_relIndex (d+k)
    have h₁ : d+k+3 = d+2+k+1 := by omega
    have h₂ : d+k+2 = d+2+k := by omega
    rw [h₁,h₂] at h
    rw [h,ih,pow_succ' (7^3) k]

/-- Exact relative index of the represented congruence subgroups in the stable range. -/
theorem lattice_index (d k : ℕ) :
    (lattice (d+2+k)).relIndex (lattice (d+2)) = (7^3)^k := by
  let e := MonoidHom.ofInjective (gammaSL_injective (d+2))
  let S := (gamma (d+2+k)).subgroupOf (gamma (d+2))
  have hm : S.map e.toMonoidHom = (lattice (d+2+k)).subgroupOf (lattice (d+2)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val,hy⟩,rfl⟩
    · rintro ⟨y, hy⟩
      let t : gamma (d+2) := ⟨y.val, gamma_add_le _ _ y.property⟩
      exact ⟨t,y.property,Subtype.ext hy⟩
  change ((lattice (d+2+k)).subgroupOf (lattice (d+2))).index = _
  rw [← hm]
  exact (Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective S).trans (gamma_index d k)

/-- The moved lattice is sandwiched between two principal levels separated by `4a`. -/
theorem movedLattice_bounds {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    lattice (l+4*a) ≤ movedLattice g (l+2*a) ∧ movedLattice g (l+2*a) ≤ lattice l := by
  constructor
  · intro x hx
    have hx' : x ∈ lattice (l+2*a+2*a) := by rwa [show l+2*a+2*a = l+4*a by omega]
    refine ⟨g⁻¹*x*g, ?_, ?_⟩
    · simpa using conjugate_lattice hg.inv (l+2*a) hx'
    · change g*(g⁻¹*x*g)*g⁻¹ = x
      simp [mul_assoc]
  · rintro _ ⟨x,hx,rfl⟩
    exact conjugate_lattice hg l hx

/-- The covering index is positive and bounded by a function of the denominator alone. -/
theorem movedLattice_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    0 < (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ∧
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ≤ (7^3)^(4*a) := by
  have hdiv := Subgroup.relIndex_dvd_of_le_left (lattice (d+2)) (movedLattice_bounds hg (d+2)).1
  rw [lattice_index] at hdiv
  have hpos : 0 < (7^3 : ℕ)^(4*a) := by positivity
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hpos.ne' hdiv), Nat.le_of_dvd hpos hdiv⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeDensity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

private theorem dilation_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    dilation (a*b) (mul_ne_zero ha hb) = dilation a ha * dilation b hb := by
  apply Subtype.ext
  change (dilation (a*b) _ : Mat) = (dilation a ha : Mat) * (dilation b hb : Mat)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dilation, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem dilation_pow (a : ℝ) (ha : a ≠ 0) (n : ℕ) :
    (dilation a ha)^n = dilation (a^n) (pow_ne_zero n ha) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [dilation]
  | succ n ih =>
    rw [pow_succ,ih,← dilation_mul]
    congr 1

private theorem dilation_inv (a : ℝ) (ha : a ≠ 0) :
    (dilation a ha)⁻¹ = dilation a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← dilation_mul]
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [dilation,ha]

/-- The expanding diagonal element `(3+2i)^3 = 99+70i` belongs to the base lattice. -/
theorem dilation_mem_gamma : dilation (99+70*√2) (by positivity) ∈ (gammaSL 1).range := by
  let x : Order := ⟨99,70,0,0⟩
  have hx : norm x = 1 := by norm_num [x,norm]
  let u := normUnit x hx
  have hu : u ∈ gamma 1 :=
    ⟨hx, ⟨14,10,0,0⟩, by change (⟨99,70,0,0⟩ : Order) = atDepth 1 ⟨14,10,0,0⟩; ext <;> decide⟩
  refine ⟨⟨u,hu⟩, ?_⟩
  apply Subtype.ext
  change split x = _
  have h : √(2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> simp [split,x,dilation]
  · ring
  · apply eq_inv_of_mul_eq_one_left
    nlinarith

private theorem dilation_rotation (a t : ℝ) (ha : a ≠ 0) :
    ((dilation a ha * rotation t * (dilation a ha)⁻¹ : SL) : Mat) =
      !![cos t, a^2 * √3 * sin t; -(a⁻¹)^2 * sin t / √3, cos t] := by
  rw [dilation_inv]
  change (dilation a ha : Mat) * (rotation t : Mat) * (dilation a⁻¹ _ : Mat) = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dilation, rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

/-- Conjugates of rotations by powers of any expanding dilation approximate every upper shear. -/
theorem upper_mem_of_dilation {H : Subgroup SL} (hc : IsClosed (H : Set SL))
    (hr : ∀ t, rotation t ∈ H) (a : ℝ) (ha : 1 < a)
    (hA : dilation a (by linarith) ∈ H) (b : ℝ) : upper b ∈ H := by
  have hpos : 0 < a := by linarith
  have hn := hpos.ne'
  let d (n : ℕ) := (a^n)⁻¹
  have hd : Tendsto d atTop (𝓝 0) := by
    simp only [d, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le) ((inv_lt_one₀ hpos).mpr ha)
  let s (n : ℕ) := b / √3 * (d n)^2
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (hd.pow 2).const_mul (b/√3)
  let θ (n : ℕ) := arcsin (s n)
  have ht : Tendsto θ atTop (𝓝 0) := by simpa [θ,Function.comp_def] using continuous_arcsin.continuousAt.tendsto.comp hs
  have hsin : ∀ᶠ n in atTop, sin (θ n) = s n := by
    filter_upwards [hs.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))] with n h
    exact sin_arcsin h.1.le h.2.le
  let v (n : ℕ) := (dilation a hn)^n * rotation (θ n) * ((dilation a hn)^n)⁻¹
  have hv (n : ℕ) : v n ∈ H := H.mul_mem (H.mul_mem (H.pow_mem hA n) (hr _)) (H.inv_mem (H.pow_mem hA n))
  refine hc.mem_of_tendsto (b := atTop) (f := v) ?_ (Eventually.of_forall hv)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [v, dilation_pow, dilation_rotation]
  have coslim : Tendsto (fun n => cos (θ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_cos.continuousAt.tendsto.comp ht
  have sinlim : Tendsto (fun n => sin (θ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_sin.continuousAt.tendsto.comp ht
  fin_cases i <;> fin_cases j <;> simp [upper]
  · exact coslim
  · apply (tendsto_const_nhds (x := b)).congr'
    filter_upwards [hsin] with n h
    simp [h,s,d]; field_simp
  · simpa [d] using (((hd.pow 2).neg.mul sinlim).div_const (√3))
  · exact coslim

/-- A quarter-turn converts upper shears into lower ones. -/
theorem lower_mem_of_rotations {H : Subgroup SL} (hr : ∀ t, rotation t ∈ H)
    (hu : ∀ x, upper x ∈ H) (x : ℝ) : lower x ∈ H := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  have he : rotation (π/2) * upper (-3*x) * rotation (-(π/2)) = lower x := by
    apply Subtype.ext
    change (rotation _ : Mat) * (upper _ : Mat) * (rotation _ : Mat) = (lower x : Mat)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotation, upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [← he]; exact H.mul_mem (H.mul_mem (hr _) (hu _)) (hr _)

private theorem mem_of_nonzero_entry (H : Subgroup SL) (hu : ∀ x, upper x ∈ H)
    (hl : ∀ x, lower x ∈ H) (A : SL) (hc : A 1 0 ≠ 0) : A ∈ H := by
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have he : upper ((A 0 0 - 1) / A 1 0) * lower (A 1 0) * upper ((A 1 1 - 1) / A 1 0) = A := by
    apply Subtype.ext
    change (upper _ : Mat) * (lower _ : Mat) * (upper _ : Mat) = (A : Mat)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith
  rw [← he]; exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)

/-- The two one-parameter shear families generate every determinant-one real matrix. -/
theorem eq_top_of_shears (H : Subgroup SL) (hu : ∀ x, upper x ∈ H) (hl : ∀ x, lower x ∈ H) :
    H = ⊤ := by
  apply eq_top_iff.mpr; intro A _
  by_cases h : A 1 0 = 0
  · have had := A.property
    rw [Matrix.det_fin_two] at had
    change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at had
    rw [h,mul_zero,sub_zero] at had
    have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hg : (lower 1 * A) 1 0 ≠ 0 := by
      change ((lower 1 : Mat) * (A : Mat)) 1 0 ≠ 0
      simpa [lower,Matrix.mul_apply,Fin.sum_univ_two,h] using ha
    exact (H.mul_mem_cancel_left (hl 1)).mp (mem_of_nonzero_entry H hu hl _ hg)
  · exact mem_of_nonzero_entry H hu hl A h

/-- The subgroup generated by the base congruence lattice and the paper's elliptic
quaternion is dense in the real frame group. -/
theorem dense_generated : Dense (Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL)) : Set SL) := by
  let H := Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL))
  let K := H.topologicalClosure
  have hc : IsClosed (K : Set SL) := H.isClosed_topologicalClosure
  have hz : elliptic ∈ K := H.le_topologicalClosure (Subgroup.subset_closure (mem_insert _ _))
  have ha : dilation (99+70*√2) (by positivity) ∈ K :=
    H.le_topologicalClosure (Subgroup.subset_closure (mem_insert_of_mem _ dilation_mem_gamma))
  have hr := all_rotation_mem hc hz
  have hu := upper_mem_of_dilation hc hr _ (by linarith [sqrt_nonneg (2:ℝ)] : (1:ℝ) < 99+70*√2) ha
  have hk := eq_top_of_shears K hu (lower_mem_of_rotations hr hu)
  change Dense (H : Set SL)
  rw [dense_iff_closure_eq]
  change (K : Set SL) = univ
  rw [hk]; rfl

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set

/-- Each compact matrix region eventually avoids every nonidentity member of a level group. -/
theorem eventually_identity_on_compact {K : Set Mat} (hK : IsCompact K) :
    ∃ l, ∀ d ≥ l, ∀ u : gamma d, split u.val.val ∈ K → u.val = 1 := by
  classical
  let E := {u : Orderˣ | split u.val ∈ K ∧ u ≠ 1}
  have hf : E.Finite := (split_preimage_compact_finite hK).preimage Units.val_injective.injOn
    |>.subset (fun _ hx => hx.1)
  have h (u : E) : ∃ d, u.val ∉ gamma (d+1) := by
    by_contra! hn
    exact u.property.2 (eq_one_of_mem_all hn)
  choose d hd using h
  let := hf.fintype
  let l := (Finset.univ.image d).sup id + 1
  refine ⟨l,?_⟩
  intro n hn u hu
  by_contra hne
  let v : E := ⟨u.val,hu,hne⟩
  have hi : d v ≤ (Finset.univ.image d).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem d (Finset.mem_univ v))
  exact hd v (gamma_antitone (show d v + 1 ≤ n by dsimp [l] at hn; omega) u.2)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzInjectivity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- For any fixed displacement bound, all sufficiently deep levels exclude nonidentity
translations of that size uniformly over the centers in the hyperbolic plane. -/
theorem eventually_no_short_move (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (u : gamma d) (z : ℍ), dist (gammaSL d u • z) z ≤ r → u = 1 := by
  obtain ⟨R,_,hR⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (r+R)
  let S := {g : SL(2,ℝ) | (g • dirichlet 1 ∩ B).Nonempty}
  have hS : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty (dirichlet_compact 1)
    (ProperSpace.isCompact_closedBall I (r+R))
  obtain ⟨l,hl⟩ := eventually_identity_on_compact (hS.image continuous_subtype_val)
  refine ⟨l,?_⟩
  intro d hd u z hu
  obtain ⟨v,hv⟩ := exists_mem_dirichlet 1 z
  let w : gamma d := ⟨v.val * u.val * v.val⁻¹, (gammaNormal d).conj_mem _ u.2 _⟩
  have hw : gammaSL d w * gammaSL 1 v = gammaSL 1 v * gammaSL d u := by
    apply Subtype.ext
    change split (↑(v.val*u.val*v.val⁻¹) : Order) * split v.val.val = split v.val.val * split u.val.val
    rw [← map_mul,← map_mul]
    apply congrArg split
    change (((v.val*u.val)*v.val⁻¹)*v.val : Orderˣ).val = (v.val*u.val).val
    rw [mul_assoc (v.val*u.val),inv_mul_cancel,mul_one]
  have hm : gammaSL d w ∈ S := by
    let y := gammaSL 1 v • z
    refine ⟨gammaSL d w • y,⟨y,hv,rfl⟩,?_⟩
    change dist (gammaSL d w • y) I ≤ r+R
    have he : gammaSL d w • y = gammaSL 1 v • (gammaSL d u • z) := by
      change gammaSL d w • (gammaSL 1 v • z) = _
      rw [← mul_smul,hw,mul_smul]
    have he' : dist (gammaSL d w • y) y ≤ r := by
      rw [he]
      exact (dist_smul (gammaSL 1 v) (gammaSL d u • z) z) ▸ hu
    exact (dist_triangle _ y I).trans (add_le_add he' (hR hv))
  have he := hl d hd w ⟨gammaSL d w,hm,rfl⟩
  change v.val * u.val * v.val⁻¹ = 1 at he
  exact Subtype.ext (by simpa [mul_assoc] using congrArg (fun a : Orderˣ => v.val⁻¹*a*v.val) he)

/-- In sufficiently deep quotients no translated copy of an endpoint shortens a distance
inside a ball of a prescribed radius. This is the distance-preservation part of lifting balls. -/
theorem eventually_ball_distances (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (o x y : ℍ), x ∈ Metric.closedBall o r → y ∈ Metric.closedBall o r →
      ∀ u : gamma d, dist x y ≤ dist x (gammaSL d u • y) := by
  obtain ⟨l,hl⟩ := eventually_no_short_move (4*r)
  refine ⟨l,?_⟩
  intro d hd o x y hx hy u
  by_contra! h
  have he : dist x y ≤ r+r := (dist_triangle x o y).trans
    (add_le_add hx (by simpa [dist_comm] using hy))
  have hm : dist (gammaSL d u • y) y ≤ 4*r := by
    have hh := dist_triangle (gammaSL d u • y) x y
    rw [dist_comm (gammaSL d u • y) x] at hh
    linarith
  have h1 := hl d hd u y hm
  simp [h1] at h

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameMixing
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open Filter Finset MeasureTheory Set
open scoped Topology

/-- A stationary finite correspondence fixes a harmonic function on every branch.
The assumptions concern the two symmetric sums that descend to the quotient. -/
theorem branch_eq_of_stationary {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (branch : X → I → ℝ) (hf : Continuous f)
    (hmean : ∀ x, ∑ i, branch x i = (Fintype.card I : ℝ) * f x)
    (hsecond : Continuous (fun x => ∑ i, (branch x i)^2))
    (hstationary : (∫ x, ∑ i, (branch x i)^2 ∂μ) =
      ∫ x, (Fintype.card I : ℝ) * (f x)^2 ∂μ) (x : X) (i : I) :
    branch x i = f x := by
  let gap (t : X) := (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2
  have hgap (t : X) : gap t = ∑ j, (branch t j - f t)^2 := by
    simp only [gap, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hmean]
    ring
  have hn : 0 ≤ gap := fun t => by rw [hgap]; positivity
  have hc : Continuous gap := hsecond.sub (continuous_const.mul (hf.pow 2))
  have hInt : ∫ t, gap t ∂μ = 0 := by
    rw [show gap = (fun t => (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2) from rfl,
      integral_sub, hstationary, sub_self]
    · exact hsecond.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hx : gap x = 0 := by
    by_contra hne
    exact (integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hne).ne'
      hInt
  have hi := single_le_sum (f := fun j => (branch x j - f x)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [← hgap, hx] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sum_displace (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (∑ j ∈ range n, P^[j] f) - ∑ j ∈ range n, P^[j] f = P^[n] f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, map_add, Function.iterate_succ_apply' P]
    rw [show P (∑ j ∈ range n, P^[j] f) = (P^[n] f - f) + ∑ j ∈ range n, P^[j] f from
      sub_eq_iff_eq_add.mp ih]
    abel

/-- Telescoping gives the difference of the last and first iterates divided by length. -/
theorem mean_displacement (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (mean P f n) - mean P f n = ((n : ℝ) + 1)⁻¹ • (P^[n+1] f - f) := by
  rw [mean, map_smul, ← smul_sub, sum_displace]

private theorem iter_bound (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖P^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hP _).trans ih

/-- A contraction has asymptotically fixed Cesàro averages. -/
theorem mean_asymptotically_fixed (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) :
    Tendsto (fun n => P (mean P f n) - mean P f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (‖f‖ + ‖f‖))
    (fun _ => norm_nonneg _)
  · intro n
    rw [mean_displacement, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (iter_bound P hP f (n+1)) le_rfl)) (by positivity)
  · simpa [mul_comm] using ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.const_mul (‖f‖ + ‖f‖)

/-- A continuous invariant statistic selects the limit of relatively compact
Cesàro averages. In the frame-space application the statistic is integration. -/
theorem mean_tendsto (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (A : E →L[ℝ] ℝ) (hA : ∀ x, A (P x) = A x) (f g : E)
    (hcompact : IsCompact (closure (range (mean P f))))
    (hfixed : ∀ x, P x = x → A x = A f → x = g) :
    Tendsto (mean P f) atTop (𝓝 g) := by
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro x _ hx
  obtain ⟨s, hs, hlim⟩ := hx.tendsto_subseq
  apply hfixed
  · have lim := ((P.continuous.continuousAt.tendsto.comp hlim).sub hlim)
    have lim0 := (mean_asymptotically_fixed P hP f).comp hs.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique lim lim0)
  · have hiter (j : ℕ) : A (P^[j] f) = A f := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', hA, ih]
    have hav (n : ℕ) : A (mean P f n) = A f := by
      simp [mean, map_smul, map_sum, hiter, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]
    apply tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlim)
    simp [Function.comp_def, hav]

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameCompactness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open BoundedContinuousFunction Filter Finset Set
open scoped Topology

private theorem norm_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (j : ℕ) :
    ‖P^[j] f‖ ≤ ‖f‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- Averages of iterates of a contraction preserve the sup-norm bound. -/
theorem norm_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖mean P f n‖ ≤ ‖f‖ := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ j ∈ range (n+1), ‖f‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_iter_le P hP f j))
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]

private theorem mean_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (f g : E) (n : ℕ) :
    mean P (f - g) n = mean P f n - mean P g n := by
  have h (i : ℕ) : P^[i] (f - g) = P^[i] f - P^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply' P, ih, map_sub]
  simp only [mean, h, sum_sub_distrib, smul_sub]

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G] [One G]

omit [One G] in
private theorem mean_translate (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f))
    (g : G) (f : X →ᵇ ℝ) (n : ℕ) :
    mean P (translate move hm g f) n = translate move hm g (mean P f n) := by
  have h (j : ℕ) : P^[j] (translate move hm g f) = translate move hm g (P^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply' P, ih, heq]
  ext x
  simp only [mean, h]
  simp [translate, BoundedContinuousFunction.sum_apply]

/-- Translation equivariance of the operator controls all translated Cesàro averages. -/
theorem averages_equicontinuous (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    Equicontinuous (fun (n : ℕ) (x : X) => mean P f n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let good : Set (X × G) := {p | dist (f p.1) (f (move p.1 p.2)) < ε}
  have ho : IsOpen good := isOpen_lt ((f.continuous.comp continuous_fst).dist
    (f.continuous.comp hm)) continuous_const
  obtain ⟨U, V, _, hv, hu, hone, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1:G))) ho (by
      rintro ⟨x,g⟩ ⟨_, rfl : g = 1⟩; simpa [good, h1] using hε)
  have hs : move x '' V ∈ 𝓝 x := (hop x V hv).mem_nhds ⟨1, hone rfl, h1 _⟩
  filter_upwards [hs] with y hy
  obtain ⟨g, hg, rfl⟩ := hy
  intro n
  have hdist : dist f (translate move hm g f) < ε :=
    (BoundedContinuousFunction.dist_lt_iff_of_compact hε).mpr
      (fun z => huv (show (z, g) ∈ U ×ˢ V from ⟨hu (mem_univ z), hg⟩))
  calc
    dist (mean P f n x) (mean P f n (move x g))
      ≤ dist (mean P f n) (translate move hm g (mean P f n)) :=
        BoundedContinuousFunction.dist_coe_le_dist (f := mean P f n) (g := translate move hm g (mean P f n)) x
    _ = ‖mean P (f - translate move hm g f) n‖ := by
      rw [← mean_translate move hm P heq, dist_eq_norm, mean_sub]
    _ ≤ ‖f - translate move hm g f‖ := norm_mean_le P hP _ _
    _ < ε := by rwa [← dist_eq_norm]

/-- Relative compactness in the uniform norm of all the frame averages. -/
theorem averages_compact (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    IsCompact (closure (Set.range (mean P f))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-‖f‖) ‖f‖) isCompact_Icc
  · rintro _ x ⟨n, rfl⟩
    have h := (BoundedContinuousFunction.norm_coe_le_norm (mean P f n) x).trans
      (norm_mean_le P hP f n)
    exact abs_le.mp h
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.equicontinuousAt_iff_right.mp
      (averages_equicontinuous move hm h1 hop P hP heq f x)) ε hε] with y h
    rintro ⟨_,n,rfl⟩
    exact h n

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameOperator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Set Finset
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G)

/-- Right translations vary continuously in both the frame and the translating group element. -/
theorem rightMul_continuous :
    Continuous (Function.uncurry (fun (x : Cosets Γ) (g : G) => rightMul Γ g x)) := by
  apply ((coset_openQuotient Γ).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact (coset_openQuotient Γ).continuous.comp continuous_mul

/-- Small right translations fill neighborhoods of each frame. -/
theorem rightMul_openOrbit (x : Cosets Γ) : IsOpenMap (fun g => rightMul Γ g x) := by
  obtain ⟨a,rfl⟩ := (coset_openQuotient Γ).surjective x
  exact (coset_open Γ).comp (isOpenMap_mul_left a)

variable [Fintype (Cosets (intersection Γ z))]

/-- The sup norm contracts. -/
theorem operator_norm_le [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    ‖operator Γ z f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  rintro ⟨x⟩
  exact sum_estimate Γ z f x

/-- The branches commute with a common right translation of the frame. -/
theorem operator_translate [CompactSpace (Cosets Γ)] (g : G) (f : Cosets Γ →ᵇ ℝ) :
    operator Γ z (CoverFrameMixing.translate _ (rightMul_continuous Γ) g f) =
    CoverFrameMixing.translate _ (rightMul_continuous Γ) g (operator Γ z f) := by
  ext ⟨x⟩
  change _ * (∑ i, f (rightMul Γ g (branch Γ z x i))) = _ * (∑ i, f (branch Γ z (x*g) i))
  congr 1
  apply sum_congr rfl
  rintro ⟨a⟩ _
  change f (coset Γ (z*a*x*g)) = f (coset Γ (z*a*(x*g)))
  rw [mul_assoc]

/-- The Cesàro averages of the Hecke operator are relatively compact in the uniform norm. -/
theorem average_compact [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    IsCompact (closure (Set.range (CoverFrameMixing.mean (operator Γ z) f))) := by
  apply CoverFrameMixing.averages_compact _ (rightMul_continuous Γ) _ (rightMul_openOrbit Γ)
    (operator Γ z) (operator_norm_le Γ z) (operator_translate Γ z)
  rintro ⟨x⟩
  change coset Γ (x*1) = coset Γ x
  rw [mul_one]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameConvergence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction MeasureTheory Set Finset Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem branch_sum (f : Cosets Γ → ℝ) (x : G) :
    ∑ i, f (branch Γ z x i) = (Fintype.card (Cosets (intersection Γ z)) : ℝ) *
      average Γ z f (coset Γ x) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [average_coset, mul_inv_cancel_left₀ (by positivity)]

private theorem invariants_closed (f : Cosets Γ →ᵇ ℝ) : IsClosed (leftInvariants Γ f : Set G) := by
  have h : (leftInvariants Γ f : Set G) = ⋂ x : G, {a | f (coset Γ (a*x)) = f (coset Γ x)} := by
    ext a; simp [leftInvariants]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (f.continuous.comp
    ((coset_openQuotient Γ).continuous.comp (continuous_id.mul continuous_const))) continuous_const

variable [CompactSpace (Cosets Γ)] [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]

/-- Harmonic functions of the finite Hecke correspondence are constant under density and stationarity. -/
theorem harmonic_const (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (f : Cosets Γ →ᵇ ℝ) (hfixed : operator Γ z f = f) :
    f = const (Cosets Γ) (f (coset Γ 1)) := by
  let value (x : Cosets Γ) i := f (branch Γ z x.out i)
  let card : ℝ := Fintype.card (Cosets (intersection Γ z))
  have hout (x : Cosets Γ) : coset Γ x.out = x := Quotient.out_eq x
  have hav (x : Cosets Γ) : ∑ i, value x i = card * f x := by
    rw [show (∑ i, value x i) = card * operator Γ z f (coset Γ x.out) from branch_sum Γ z _ _,
      hout, hfixed]
  have hs (x : Cosets Γ) : ∑ i, (value x i)^2 = card * operator Γ z (f*f) x := by
    calc
      _ = ∑ i, (f*f) (branch Γ z x.out i) := by simp [value, sq]
      _ = card * operator Γ z (f*f) (coset Γ x.out) := branch_sum Γ z _ _
      _ = _ := by rw [hout]
  have hv (x : Cosets Γ) (i) : value x i = f x := by
    apply CoverFrameMixing.branch_eq_of_stationary μ f value f.continuous hav
    · simp_rw [hs]
      exact continuous_const.mul (operator Γ z (f*f)).continuous
    · simp_rw [hs, integral_const_mul, hμ, sq, mul_apply]
      rfl
  have hzinv : z ∈ leftInvariants Γ f := by
    intro x
    have hx : coset Γ (coset Γ x).out = coset Γ x := Quotient.out_eq _
    obtain ⟨a,ha⟩ : ∃ a : Γ, x = (a:G) * (coset Γ x).out := by
      have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hx)
      exact ⟨⟨x * (coset Γ x).out⁻¹, hmem⟩, by simp⟩
    have h := hv (coset Γ x) (coset (intersection Γ z) a)
    change f (coset Γ (z * a * (coset Γ x).out)) = f (coset Γ x) at h
    rwa [mul_assoc, ← ha] at h
  have hsub : Subgroup.closure ((Γ:Set G) ∪ {z}) ≤ leftInvariants Γ f := by
    rw [Subgroup.closure_le]
    rintro a (ha|rfl)
    · intro x
      apply congrArg f
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using Γ.inv_mem ha)
    · exact hzinv
  have hall : ∀ a : G, a ∈ leftInvariants Γ f := fun a =>
    closure_minimal hsub (invariants_closed Γ f) (hdense a)
  ext ⟨a⟩
  change f (coset Γ a) = f (coset Γ 1)
  simpa only [mul_one] using (hall a : ∀ x, f (coset Γ (a*x)) = f (coset Γ x)) 1

omit [IsTopologicalGroup G] in
/-- The observable gives the ordinary real integral against the quotient measure. -/
theorem observable_apply (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] (f : Cosets Γ →ᵇ ℝ) :
    observable Γ μ f = ∫ x, f x ∂μ := rfl

/-- Uniform convergence of the finite Hecke means to the Haar integral. -/
theorem frame_means_tendsto (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) (f : Cosets Γ →ᵇ ℝ) :
    Tendsto (CoverFrameMixing.mean (operator Γ z) f) atTop
      (𝓝 (const (Cosets Γ) (∫ x, f x ∂μ))) := by
  apply CoverFrameMixing.mean_tendsto _ (operator_norm_le Γ z) (observable Γ μ)
    (fun u => by simpa [observable_apply] using hμ u) _ _ (average_compact Γ z f)
  intro g hg hi
  have hc := harmonic_const Γ z μ hμ hdense g hg
  rw [observable_apply, observable_apply, hc] at hi
  exact hc.trans (congrArg (const (Cosets Γ)) (by simpa using hi))

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Finset Filter MeasureTheory Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_mono {f h : Cosets Γ → ℝ} (le : f ≤ h) (n : ℕ) (x : G) :
    wordMean Γ z n x f ≤ wordMean Γ z n x h := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (le _) (Rat.cast_nonneg.mpr (weight_pos _ s).le)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_compl (n : ℕ) (x : G) (B : Set (Cosets Γ)) :
    wordMean Γ z n x (Bᶜ.indicator (fun _ => 1)) + wordMean Γ z n x (B.indicator (fun _ => 1)) = 1 := by
  classical
  have hind (y : Cosets Γ) :
      Bᶜ.indicator (fun _ => (1 : ℝ)) y + B.indicator (fun _ => (1 : ℝ)) y = 1 := by
    by_cases h : y ∈ B <;> simp [Set.indicator, h]
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp only [wordMean, ← sum_add_distrib, ← mul_add, hind, mul_one]
  exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n

variable [CompactSpace (Cosets Γ)]

/-- The bounded-function average and the finite rational word expectation agree at every frame. -/
theorem mean_eq_wordMean (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    CoverFrameMixing.mean (operator Γ z) f n (coset Γ x) = wordMean Γ z n x f := by
  have it (i : ℕ) : (fun y => (operator Γ z)^[i] f y) = (average Γ z)^[i] f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (average Γ z)]
      exact congrArg (average Γ z) ih
  rw [wordMean, ← cesaro_words]
  simp only [CoverFrameMixing.mean, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    BoundedContinuousFunction.sum_apply, sum_fin_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j hj
  simpa only [dite_eq_left (mem_range.mp hj)] using congrFun (it j) (coset Γ x)

variable [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

private theorem eventually_upper [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : Set (Cosets Γ)) (hB : μ (frontier B) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : G, wordMean Γ z n x (B.indicator (fun _ => 1)) < μ.real B + ε := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Cosets Γ)
  have hpos (j : ℕ) : 0 < (1:ℝ) / (j+1) := by positivity
  let f (j : ℕ) : Cosets Γ →ᵇ ℝ := mkOfCompact
    ⟨fun y => (thickenedIndicator (hpos j) (closure B) y : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hpos j) (closure B)).continuous⟩
  have hconv : Tendsto (fun j => ∫ y, f j y ∂μ) atTop (𝓝 (μ.real B)) := by
    have h := tendsto_integral_thickenedIndicator_of_isClosed μ (isClosed_closure (s:=B))
      hpos tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Measure.real_def, measure_closure_of_null_frontier hB] at h
  obtain ⟨j,hj⟩ := (hconv.eventually_lt_const (by linarith : μ.real B < μ.real B + ε / 2)).exists
  have hdom : B.indicator (fun _ => (1:ℝ)) ≤ f j := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact NNReal.coe_le_coe.mpr (one_le_thickenedIndicator_apply _ (hpos j) (subset_closure hy))
    · rw [indicator_of_notMem hy]
      exact (thickenedIndicator (hpos j) (closure B) y).coe_nonneg
  have hnear := Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hdense (f j)) (ε/2) (by linarith)
  filter_upwards [hnear] with n hn x
  have h := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (coset Γ x)) hn
  change dist (CoverFrameMixing.mean (operator Γ z) (f j) n (coset Γ x)) (∫ y, f j y ∂μ) < ε/2 at h
  rw [mean_eq_wordMean, Real.dist_eq] at h
  linarith [(abs_lt.mp h).2, wordMean_mono Γ z hdom n x]

/-- Lemma 5.2's uniform bin estimate on a compact metrizable frame quotient.
The same finite rational sample distribution works for every starting frame and every listed bin. -/
theorem finite_frame_bins [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    {I : Type*} [Finite I] (B : I → Set (Cosets Γ)) (hB : ∀ i, MeasurableSet (B i))
    (hnull : ∀ i, μ (frontier (B i)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (i : I) (x : G),
      |wordMean Γ z n x ((B i).indicator (fun _ => 1)) - μ.real (B i)| < ε := by
  rw [Filter.eventually_all]
  intro i
  have hlo := eventually_upper Γ z μ hμ hdense (B i) (hnull i) hε
  have hhi := eventually_upper Γ z μ hμ hdense (B i)ᶜ (by simpa [frontier_compl] using hnull i) hε
  filter_upwards [hlo,hhi] with n lo hi x
  have hv := hi x
  rw [measureReal_compl (hB i), probReal_univ] at hv
  exact abs_lt.mpr ⟨by linarith [wordMean_compl Γ z n x (B i)], by linarith [lo x]⟩

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameProducts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Filter Finset Set MeasureTheory
open scoped Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)]

variable [OpensMeasurableSpace (Cosets Γ)]

omit [IsTopologicalGroup G] in
/-- Integrating a continuous observable against the word law gives its rational sample mean. -/
theorem integral_wordLaw (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    (∫ u, f u ∂(wordLaw Γ z n x).toMeasure) = wordMean Γ z n x f := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [wordLaw, ProbabilityMeasure.coe_mk, integral_finsetSum_measure]
  · simp only [wordMean, integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (weight_pos n _).le), smul_eq_mul]
  · intro s _
    exact (integrable_dirac' f.continuous.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top

variable [CompactSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Weak convergence even if the starting frame varies arbitrarily with the sample length. -/
theorem wordLaw_tendsto {Y : Type*} {l : Filter Y} {N : Y → ℕ} (x : Y → G)
    (hN : Tendsto N l atTop)
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun y => wordLaw Γ z (N y) (x y)) l (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure (Cosets Γ))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [integral_wordLaw, ← mean_eq_wordMean]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN (Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hd f) ε hε)] with y hy
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := CoverFrameMixing.mean (operator Γ z) f (N y)) (g := const _ (∫ u, f u ∂μ))
    (coset Γ (x y))) hy

private theorem product_tendsto {I : Type*} [Fintype I]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun s : ℕ × (I → G) => productLaw Γ z s.1 s.2)
      ((atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G)))
      (𝓝 (ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => (⟨μ, inferInstance⟩ : ProbabilityMeasure (Cosets Γ))))) := by
  let F := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  have hcoord (i : I) : Tendsto (fun s : ℕ × (I → G) => wordLaw Γ z s.1 (s.2 i)) F
      (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure (Cosets Γ))) :=
    wordLaw_tendsto Γ z μ (fun (s : ℕ × (I → G)) => s.2 i) tendsto_fst hμ hd
  have ht := tendsto_pi_nhds.mpr hcoord
  exact (ProbabilityMeasure.continuous_pi (α := fun _ : I => Cosets Γ)).continuousAt.tendsto.comp ht

/-- The joint error in any finite collection of product bins is uniformly small,
including bins that couple several coordinates. The product law corresponds
to independent choices for all the surface factors. -/
theorem product_bin_estimate {I J : Type*} [Fintype I] [Finite J]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : J → Set (I → Cosets Γ)) (hB : ∀ j, (Measure.pi (fun _ : I => μ)) (frontier (B j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (B j) -
        (Measure.pi (fun _ : I => μ)).real (B j)| < ε := by
  rw [Filter.eventually_all]
  intro j
  let L := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  let target := ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => (⟨μ, inferInstance⟩ : ProbabilityMeasure (Cosets Γ)))
  let law (s : ℕ × (I → G)) := productLaw Γ z s.1 s.2
  have ht : Tendsto law L (𝓝 target) :=
    product_tendsto Γ z μ hμ hd
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht (hB j)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp he
  have hab := Metric.tendsto_nhds.mp hr ε hε
  change {s : ℕ × (I → G) | dist ((law s).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε} ∈ L at hab
  exact (Filter.mem_prod_top.mp hab : ∀ᶠ n in atTop, ∀ x,
    dist ((law (n,x)).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε)

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverChartBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open MeasureTheory Set Finset Filter
open scoped Topology

/-- A point of continuity outside the preimage of the target frontier is
outside the frontier of the preimage. -/
theorem notMem_preimage_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {B : Set Y} {x : X} (hc : ContinuousAt f x) (hb : f x ∉ frontier B) :
    x ∉ frontier (f ⁻¹' B) := by
  have h : f x ∈ interior B ∪ interior Bᶜ := by
    rwa [← compl_frontier_eq_union_interior]
  rcases h with h | h
  · have hpre : f ⁻¹' B ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    exact disjoint_interior_frontier.notMem_of_mem_left (mem_interior_iff_mem_nhds.mpr hpre)
  · have hpre : (f ⁻¹' B)ᶜ ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    simpa [frontier_compl] using disjoint_interior_frontier.notMem_of_mem_left
      (mem_interior_iff_mem_nhds.mpr hpre)

/-- A bin of null frontier still has null frontier when pulled back through a
measure-preserving chart that is continuous off the seams. -/
theorem chart_frontier_null {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hp : MeasurePreserving f μ ν)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {B : Set Y} (hb : ν (frontier B) = 0) :
    μ (frontier (f ⁻¹' B)) = 0 := by
  have hn : μ (f ⁻¹' frontier B) = 0 :=
    (hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hb
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hc, measure_eq_zero_iff_ae_notMem.mp hn] with x h h'
  exact notMem_preimage_frontier h h'

end CoverFrameMixing

namespace Hecke

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)] [CompactSpace (Cosets Γ)]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- The true finite word distribution approximates configuration-bin probabilities
uniformly in the product starting frame, with a different chart allowed for each
of the finitely many relative segment types. -/
theorem product_chart_bin_estimate {Y J T : Type*} [Finite J] [Finite T] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (chart : T → (I → Cosets Γ) → Y) (ν : T → Measure Y)
    (hp : ∀ t, MeasurePreserving (chart t) (Measure.pi (fun _ : I => μ)) (ν t))
    (hc : ∀ t, ∀ᵐ y ∂Measure.pi (fun _ : I => μ), ContinuousAt (chart t) y)
    (bin : T → J → Set Y) (hB : ∀ t j, MeasurableSet (bin t j))
    (hnull : ∀ t j, ν t (frontier (bin t j)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (chart t ⁻¹' bin t j) - (ν t).real (bin t j)| < ε := by
  rw [Filter.eventually_all]
  intro t
  have h := product_bin_estimate Γ z μ hμ hd (fun j => chart t ⁻¹' bin t j)
    (fun j => CoverFrameMixing.chart_frontier_null (hp t) (hc t) (hnull t j)) hε
  filter_upwards [h] with n hn j x
  have he := congrArg ENNReal.toReal ((hp t).measure_preimage (hB t j).nullMeasurableSet)
  change (Measure.pi (fun _ : I => μ)).real (chart t ⁻¹' bin t j) = (ν t).real (bin t j) at he
  rw [← he]
  exact hn j x

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductSamples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset
open scoped ENNReal Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Every tuple of words in the product support has positive probability. -/
theorem productWeight_pos (n : ℕ) (w : ProductSample Γ z I n) : 0 < productWeight Γ z n w := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact Finset.prod_pos fun i _ => weight_pos n (w i)

/-- The rational probabilities of all independent word tuples add to one. -/
theorem sum_productWeight (n : ℕ) : ∑ w : ProductSample Γ z I n, productWeight Γ z n w = 1 := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp [productWeight, ← Fintype.prod_sum, sum_weight]

variable [MeasurableSpace (Cosets Γ)]

/-- The actual independent product of Cesàro word laws is the finite sum of the rationally
weighted Dirac masses of simultaneous motions. -/
theorem productLaw_eq_samples (n : ℕ) (x : I → G) :
    (productLaw Γ z n x).toMeasure =
      ∑ w : ProductSample Γ z I n, ENNReal.ofReal (productWeight Γ z n w : ℝ) •
        Measure.dirac (productPoint Γ z n x w) := by
  classical
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  change Measure.pi (fun i => (wordLaw Γ z n (x i)).toMeasure) = _
  apply Measure.pi_eq
  intro S hS
  have hbox := MeasurableSet.univ_pi hS
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hbox]
  simp only [wordLaw, ProbabilityMeasure.coe_mk, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (hS _), Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hweight : ENNReal.ofReal (productWeight Γ z n w : ℝ) =
      ∏ i, ENNReal.ofReal (weight _ n (w i) : ℝ) := by
    simp only [productWeight, Rat.cast_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => Rat.cast_nonneg.mpr (weight_pos ..).le
  by_cases h : ∀ i, productPoint Γ z n x w i ∈ S i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h), Pi.one_apply, mul_one, hweight]
    apply Finset.prod_congr rfl
    intro i _
    simp only [productPoint] at h
    rw [Set.indicator_of_mem (h i), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (fun hs => h (Set.mem_univ_pi.mp hs)), mul_zero]
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [productPoint] at hi
    rw [Set.indicator_of_notMem hi, mul_zero]

/-- Probability of any measurable event is its finite rational weighted indicator sum.
The statement includes tests pulled back from position, direction, or crossing bins. -/
theorem productLaw_real (n : ℕ) (x : I → G) (B : Set (I → Cosets Γ)) (hB : MeasurableSet B) :
    (productLaw Γ z n x).toMeasure.real B =
      ∑ w : ProductSample Γ z I n, (productWeight Γ z n w : ℝ) *
        B.indicator 1 (productPoint Γ z n x w) := by
  rw [Measure.real, productLaw_eq_samples]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;>
      simp [h, Rat.cast_nonneg.mpr (productWeight_pos Γ z n w).le]
  · intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;> simp [h]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductSamplesDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset Set MeasureTheory BorderVNP.Cover
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Every sample has strictly positive rational weight. -/
theorem packWeight_pos {d n : ℕ} (s : PackSample Γ z I d n) : 0 < packWeight Γ z s := by
  unfold packWeight
  exact mul_pos (by positivity) (productWeight_pos Γ z n _)

/-- The pack probabilities, including the permutation and deck choices, sum to one in ℚ. -/
theorem sum_packWeight (d n : ℕ) : ∑ s : PackSample Γ z I d n, packWeight Γ z s = 1 := by
  have hd : (Fintype.card (I → Deck d) : ℚ) ≠ 0 := by positivity
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  simp only [packWeight, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← Finset.mul_sum, sum_productWeight, mul_one]
  field_simp

/-- Conditional on all frame motions, summing over deck labels erases dependence on the old
address. It is the finite right-multiplication permutation of the product deck group. -/
theorem sum_shiftedAddress {d : ℕ} {R : Type*} [AddCommMonoid R] (a : I → Deck d)
    (test : (I → Deck d) → R) : ∑ h, test (shiftedAddress h a) = ∑ h, test h :=
  Equiv.sum_comp (Equiv.mulRight a) test

variable [MeasurableSpace (Cosets Γ)]

/-- The exact event mean of the actual finite pack samples. The expected value is the uniform
average of the true frame event probabilities over permutations and destination addresses.
The address before translation may depend arbitrarily on the selected words. -/
theorem pack_event_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d)
    (B : Equiv.Perm I → (I → Deck d) → Set (I → Cosets Γ)) (hB : ∀ π h, MeasurableSet (B π h)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (B s.1 (shiftedAddress s.2.2 (a s.1 s.2.1))).indicator 1 (productPoint Γ z n (x s.1) s.2.1)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, ∑ h, (productLaw Γ z n (x π)).toMeasure.real (B π h) := by
  simp only [packWeight, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Fintype.sum_prod_type,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hr (w : ProductSample Γ z I n) :
      (∑ h, (B π (shiftedAddress h (a π w))).indicator (1 : (I → Cosets Γ) → ℝ)
        (productPoint Γ z n (x π) w)) =
      ∑ h, (B π h).indicator 1 (productPoint Γ z n (x π) w) :=
    sum_shiftedAddress (a π w) (fun h => (B π h).indicator 1 (productPoint Γ z n (x π) w))
  simp_rw [hr]
  simp_rw [productLaw_real Γ z n (x π) _ (hB π _)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- For an individual destination address the expected indicator count is the corresponding
frame bin probability, averaged over permutations and divided by the number of product tiles. -/
theorem pack_single_address_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (h₀ : I → Deck d)
    (B : Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ π, MeasurableSet (B π)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (if shiftedAddress s.2.2 (a s.1 s.2.1) = h₀ then
        (B s.1).indicator 1 (productPoint Γ z n (x s.1) s.2.1) else 0)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, (productLaw Γ z n (x π)).toMeasure.real (B π) := by
  let E (π : Equiv.Perm I) (h : I → Deck d) := if h = h₀ then B π else ∅
  have he π h : MeasurableSet (E π h) := by by_cases hh : h = h₀ <;> simp [E,hh,hB]
  have hb π h y : (E π h).indicator (1 : (I → Cosets Γ) → ℝ) y =
      if h = h₀ then (B π).indicator 1 y else 0 := by by_cases hh : h = h₀ <;> simp [E,hh]
  have hsum π : (∑ h, (productLaw Γ z n (x π)).toMeasure.real (E π h)) =
      (productLaw Γ z n (x π)).toMeasure.real (B π) := by
    rw [Finset.sum_eq_single h₀]
    · simp [E]
    · intro h _ hn; simp [E,hn]
    · simp
  simpa only [hb, hsum] using pack_event_mean Γ z x a E he

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzPolygon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set UpperHalfPlane

/-- The boundary of the tile lies on finitely many bisectors to distinct translated sites. -/
theorem dirichlet_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier (dirichlet (l+1)), ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨r,_,hr⟩ := dirichlet_bounded (l+1)
  let b := r + 1
  let K := Metric.closedBall I (2*b)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*b))
  let s := hf.toFinset.erase 1
  have hs (u : gamma (l+1)) : u ∈ s ↔ u ≠ 1 ∧ dist (gammaSL (l+1) u • I) I ≤ 2*b := by
    rw [Finset.mem_erase,hf.mem_toFinset]; rfl
  refine ⟨s,fun u hu => (hs u).mp hu |>.1,?_⟩
  intro z hz
  have hzD : z ∈ dirichlet (l+1) := by
    have h := frontier_subset_closure hz
    rwa [(dirichlet_compact _).isClosed.closure_eq] at h
  by_contra! no
  let U : Set ℍ := Metric.ball I b ∩ ⋂ u ∈ s, {v : ℍ | dist v I < dist v (gammaSL (l+1) u • I)}
  have hopen : IsOpen U := Metric.isOpen_ball.inter (s.finite_toSet.isOpen_biInter
    (fun _ _ => isOpen_lt (by fun_prop) (by fun_prop)))
  have hmem : z ∈ U := by
    refine ⟨(hr hzD).trans_lt (lt_add_one r),?_⟩
    exact mem_iInter₂.mpr fun u hu => lt_of_le_of_ne (hzD u) (no u hu)
  have hsub : U ⊆ dirichlet (l+1) := by
    intro v hv u
    by_cases hu : u ∈ s
    · exact (mem_iInter₂.mp hv.2 u hu).le
    by_cases he : u = 1
    · simp [he]
    have hd : 2*b < dist (gammaSL (l+1) u • I) I :=
      lt_of_not_ge (fun h => hu ((hs _).2 ⟨he,h⟩))
    have ht := dist_triangle I v (gammaSL (l+1) u • I)
    have hball : dist v I < b := hv.1
    rw [dist_comm I v,dist_comm I (gammaSL (l+1) u • I)] at ht
    linarith
  exact hz.2 (interior_maximal hsub hopen hmem)

private theorem bisector_equation {w z : ℍ} (h : dist z I = dist z w) :
    w.im*(z.re^2+z.im^2+1) = (z.re-w.re)^2 + z.im^2 + w.im^2 := by
  have e := congrArg Real.cosh h
  rw [cosh_dist',cosh_dist',I_re,I_im,sub_zero,one_pow,mul_one] at e
  field_simp [z.im_ne_zero,w.im_ne_zero] at e
  linarith only [e]

/-- Distinct-site bisectors are geodesic lines in the upper half-plane model. -/
theorem bisector_line_or_circle {w : ℍ} (hw : w ≠ I) :
    (∃ a : ℝ, ∀ z : ℍ, dist z I = dist z w → z.re = a) ∨
    (∃ a R : ℝ, 0 < R ∧ ∀ z : ℍ, dist z I = dist z w →
      (z.re-a)^2 + z.im^2 = R^2) := by
  by_cases hy : w.im = 1
  · left
    have hx : w.re ≠ 0 := by
      intro h
      apply hw
      exact UpperHalfPlane.ext (Complex.ext (h.trans I_re.symm) (hy.trans I_im.symm))
    refine ⟨w.re/2,fun z h => ?_⟩
    have e := bisector_equation h
    rw [hy] at e
    have prod : w.re * (z.re - w.re/2) = 0 := by linarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hx)
  · right
    let t := w.im - 1
    let k := w.re/t
    have ht : t ≠ 0 := sub_ne_zero.mpr hy
    have hp : 0 < w.im*(1+k^2) := mul_pos w.im_pos (by positivity)
    refine ⟨-k,Real.sqrt (w.im*(1+k^2)),Real.sqrt_pos.mpr hp,?_⟩
    intro z h
    rw [Real.sq_sqrt hp.le]
    have e := bisector_equation h
    dsimp [k]
    field_simp [ht]
    dsimp [t]
    linear_combination (w.im-1) * e

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzTile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set MeasureTheory
open scoped MatrixGroups

attribute [local instance] frameMeasurableSpace

attribute [local instance] frameBorelSpace

private theorem rankMatrix_inj : Function.Injective rankMatrix := by
  intro g h he
  apply Subtype.ext
  have e : (g 0 0,(g 0 1,(g 1 0,g 1 1))) = (h 0 0,(h 0 1,(h 1 0,h 1 1))) := he
  simp only [Prod.mk.injEq] at e
  ext i j; fin_cases i <;> fin_cases j
  exacts [e.1,e.2.1,e.2.2.1,e.2.2.2]

private theorem rank_le_measurable (a : SL(2,ℝ)) :
    MeasurableSet {g : SL(2,ℝ) | rankMatrix g ≤ rankMatrix (a*g)} := by
  have hlt (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j < (a*g) i j} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have heq (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j = (a*g) i j} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hle : MeasurableSet {g : SL(2,ℝ) | g 1 1 ≤ (a*g) 1 1} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  simp only [rankMatrix,Prod.Lex.toLex_le_toLex]
  exact (hlt 0 0).union ((heq 0 0).inter ((hlt 0 1).union ((heq 0 1).inter
    ((hlt 1 0).union ((heq 1 0).inter hle)))))

private theorem finite_window (l : ℕ) {K : Set SL(2,ℝ)} (hK : IsCompact K) (g : SL(2,ℝ)) :
    {u : gamma l | gammaSL l u * g ∈ K}.Finite := by
  let L := (fun a : SL(2,ℝ) => (a*g⁻¹).val) '' K
  have hL : IsCompact L := hK.image (by fun_prop)
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite hL).preimage hi.injOn).subset
  intro u hu
  refine ⟨gammaSL l u*g,hu,?_⟩
  change (gammaSL l u*g*g⁻¹).val = (gammaSL l u).val
  rw [mul_inv_cancel_right]

/-- A bounded Borel fundamental set for the actual right cosets of each quaternion level group. -/
theorem exists_measurable_frame_tile (l : ℕ) :
    ∃ K D : Set SL(2,ℝ), IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧
      BorderVNP.Hecke.ExactTile (frameGroup l) D := by
  classical
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let D := {g : SL(2,ℝ) | g ∈ K ∧ ∀ u : gamma l,
    gammaSL l u*g ∈ K → rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
  refine ⟨K,D,hK,fun _ h => h.1,?_,?_⟩
  · change MeasurableSet (K ∩ {g : SL(2,ℝ) | ∀ u : gamma l, _})
    apply hK.isClosed.measurableSet.inter
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    change MeasurableSet {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
    rw [show {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)} =
      ((fun z => gammaSL l u*z) ⁻¹' K)ᶜ ∪ {g | rankMatrix g ≤ rankMatrix (gammaSL l u*g)} by
        ext; simp [imp_iff_not_or]]
    exact ((hK.isClosed.preimage (by fun_prop)).measurableSet.compl).union (rank_le_measurable _)
  · intro g
    let s := (finite_window l hK g).toFinset
    obtain ⟨j,hj⟩ := hmeet g
    have hs : s.Nonempty := ⟨j,(finite_window l hK g).mem_toFinset.mpr hj⟩
    obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun u => rankMatrix (gammaSL l u*g)) hs
    have hD : gammaSL l u*g ∈ D := by
      refine ⟨(finite_window l hK g).mem_toFinset.mp hu,?_⟩
      intro v hv
      have hmem : v*u ∈ s := (finite_window l hK g).mem_toFinset.mpr
        (by change gammaSL l (v*u)*g ∈ K; simpa only [map_mul,mul_assoc] using hv)
      simpa only [map_mul,mul_assoc] using hmin _ hmem
    refine ⟨⟨gammaSL l u,u,rfl⟩,hD,?_⟩
    rintro ⟨a,v,rfl⟩ hv
    change gammaSL l v*g ∈ D at hv
    have huv := hD.2 (v*u⁻¹)
    have hvu := hv.2 (u*v⁻¹)
    simp only [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] at huv hvu
    exact Subtype.ext (mul_right_cancel (rankMatrix_inj (le_antisymm (hvu hD.1) (huv hv.1))))

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzPlaneTile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped Pointwise MatrixGroups

attribute [local instance] positionFrameMeasurableSpace

attribute [local instance] positionFrameBorelSpace

/-- Every tie removed from the closed tile belongs to a nontrivial site bisector. -/
theorem removed_point_bisector {l : ℕ} {z : ℍ} (h : z ∈ dirichlet (l+1))
    (hz : z ∉ planeTile l) : ∃ u : gamma (l+1), u ≠ 1 ∧ dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  have h' : ¬ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
      pointRank z ≤ pointRank (gammaSL (l+1) u • z) := fun hu => hz ⟨h,hu⟩
  push Not at h'
  obtain ⟨v,hv,hlt⟩ := h'
  have hn : v ≠ 1 := fun h => by simp [h] at hlt
  refine ⟨v⁻¹,inv_ne_one.mpr hn,le_antisymm (h _) ?_⟩
  have he := hv v
  rw [dist_smul] at he
  rw [← dist_smul (gammaSL (l+1) v) z,map_inv,smul_inv_smul]
  exact he

/-- Boundary ties preserve the finite geodesic seam description of the exact Borel tile. -/
theorem planeTile_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧ ∀ z ∈ frontier (planeTile l),
      ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨a,ha,had⟩ := dirichlet_frontier_bisectors l
  obtain ⟨R,_,hR⟩ := dirichlet_bounded (l+1)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*R))
  let b := hf.toFinset.erase 1
  let s := a ∪ b
  let S : Set ℍ := ⋃ u ∈ s, {z | dist z I = dist z (gammaSL (l+1) u • I)}
  have hS : IsClosed S := s.finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_eq (by fun_prop) (by fun_prop))
  have hsubset : planeTile l ⊆ dirichlet (l+1) := fun _ hz => hz.1
  have hremoved (z : ℍ) (hz : z ∈ dirichlet (l+1)) (hn : z ∉ planeTile l) : z ∈ S := by
    obtain ⟨u,hu,he⟩ := removed_point_bisector hz hn
    have hd := dist_triangle (gammaSL (l+1) u • I) z I
    rw [dist_comm (gammaSL (l+1) u • I) z, ← he] at hd
    have hr : dist z I ≤ R := hR hz
    have hb : u ∈ b := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr (by
      change dist (gammaSL (l+1) u • I) I ≤ 2*R; linarith)⟩
    exact mem_iUnion₂.mpr ⟨u,Finset.mem_union_right _ hb,he⟩
  refine ⟨s,?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h|h
    exacts [ha u h,(Finset.mem_erase.mp h).1]
  · intro z hz
    suffices hzS : z ∈ S by
      obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp hzS
      exact ⟨u,hu,he⟩
    by_contra h
    have hD : z ∈ dirichlet (l+1) := closure_minimal hsubset (dirichlet_compact _).isClosed hz.1
    have hI : z ∈ interior (dirichlet (l+1)) := by
      by_contra hn
      obtain ⟨u,hu,he⟩ := had z ((mem_frontier_iff_notMem_interior hD).2 hn)
      exact h (mem_iUnion₂.mpr ⟨u,Finset.mem_union_left _ hu,he⟩)
    have hU : interior (dirichlet (l+1)) ∩ Sᶜ ⊆ planeTile l := by
      intro x hx
      by_contra hn
      exact hx.2 (hremoved x (interior_subset hx.1) hn)
    exact hz.2 (interior_maximal hU (isOpen_interior.inter hS.isOpen_compl) ⟨hI,h⟩)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameNormalizedHaar
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set Hecke
open scoped ENNReal Pointwise

/-- A normalized Haar measure and exact Borel tile for every level of the compact frame
quotient. In particular all measure hypotheses of the finite Hecke correspondence and its
uniform convergence theorem are available at the base level. -/
theorem exists_normalized_frameHaar (l : ℕ) :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (frameGroup l) D ∧ μ D = 1 ∧ IsProbabilityMeasure (tileHaar (frameGroup l) μ D) ∧
      (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  obtain ⟨K,D,hK,hDK,hD,hd⟩ := exists_measurable_frame_tile l
  let μ : Measure SL := Measure.haar
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  have hp : μ D ≠ 0 := hfund.measure_ne_zero (NeZero.ne μ)
  have hf : μ D ≠ ∞ := ((measure_mono hDK).trans_lt (hK.measure_lt_top (μ := μ))).ne
  let ν := (μ D)⁻¹ • μ
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hp)
  have hm : ν D = 1 := by
    simpa only [ν, Measure.smul_apply, smul_eq_mul] using ENNReal.inv_mul_cancel hp hf
  exact ⟨ν, D, hν, hD, hd, hm, tileHaar_probability l ν hm, tileHaar_openPos l ν hD hd⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFramePositionLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set UpperHalfPlane
open scoped ENNReal NNReal

/-- The reciprocal tile area dominates the normalized position density everywhere. -/
theorem positionLaw_le (l : ℕ) :
    positionLaw l ≤ ((volume : Measure ℍ) (planeTile l))⁻¹ • volume := by
  intro S
  change ((volume : Measure ℍ) (planeTile l))⁻¹ * volume.restrict (planeTile l) S ≤
    ((volume : Measure ℍ) (planeTile l))⁻¹ * volume S
  gcongr
  exact Measure.restrict_le_self

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverHeckeCoverArea
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Hecke MeasureTheory Set Finset
open scoped ENNReal Pointwise

private theorem index_eq_card_cosets {G : Type*} [Group G] (S : Subgroup G)
    [Fintype (Cosets S)] : S.index = Fintype.card (Cosets S) :=
  (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm).trans
    Nat.card_eq_fintype_card

private theorem area_expanded {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (S : Subgroup Γ) [Fintype (Cosets S)] (μ : Measure G)
    [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (hμ : μ D = 1) :
    μ (expandedTile Γ S D) = S.index := by
  rw [expandedTile, measure_iUnion (disjoint_expandedTile Γ S hd)
    (fun i : Cosets S => hD.const_smul (i.out : G)), tsum_fintype]
  simp [measure_smul, hμ, index_eq_card_cosets]

private theorem equal_index_by_area {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) [Countable Γ] (S T : Subgroup Γ) [Fintype (Cosets S)] [Fintype (Cosets T)]
    (z : G) (e : S ≃* T) (he : ∀ b : S, (((e b : T) : Γ) : G) = z * ((b : Γ) : G) * z⁻¹)
    (μ : Measure G) [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hμ : μ D = 1) : S.index = T.index := by
  let E := expandedTile Γ S D
  have hzt : IsFundamentalDomain T (z • E) μ := by
    apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ S hD).const_smul z).nullMeasurableSet
    intro x
    obtain ⟨b,hb,hu⟩ := exact_expandedTile Γ S hd (z⁻¹*x)
    have heq (a : S) : e a • x ∈ z • E ↔ ((a : Γ) : G) * (z⁻¹*x) ∈ E := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      change z⁻¹ * ((((e a : T) : Γ) : G)*x) ∈ E ↔ _
      rw [he]; simp [mul_assoc]
    refine ⟨e b,(heq b).mpr hb,?_⟩
    intro t ht
    obtain ⟨t,rfl⟩ := e.surjective t
    exact congrArg e (hu t ((heq t).mp ht))
  have h := hzt.measure_eq (fundamental_expandedTile Γ T hD hd μ)
  rw [measure_smul,area_expanded Γ S μ hD hd hμ,area_expanded Γ T μ hD hd hμ] at h
  exact_mod_cast h

/-- The degree of the moved lattice is the exact tile-count ratio, hence equals
`(7³)^(2a)` at every stable depth. -/
theorem movedLattice_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) = (7^3)^(2*a) := by
  let l := d+2
  let Γ := lattice l
  let A := lattice (l+2*a)
  let B := movedLattice g (l+2*a)
  have ha : A ≤ Γ := by
    rintro _ ⟨v,rfl⟩
    have hn : gamma (l+2*a) ≤ gamma l := by
      have h (k : ℕ) : gamma (l+k) ≤ gamma l := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (gamma_next _).trans ih
      exact h _
    exact ⟨⟨v.val, hn v.property⟩, rfl⟩
  have hb : B ≤ Γ := (movedLattice_bounds hg l).2
  let S := A.subgroupOf Γ
  let T := B.subgroupOf Γ
  have hfin (L : Subgroup Γ) (hL : L.index ≠ 0) : Fintype (Cosets L) := by
    have : Finite (Γ ⧸ L) := Nat.finite_of_card_ne_zero hL
    exact Fintype.ofFinite (Γ ⧸ L) |>.ofEquiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : Fintype (Cosets S) := hfin S (by change A.relIndex Γ ≠ 0; rw [lattice_index]; positivity)
  let : Fintype (Cosets T) := hfin T (movedLattice_index_bounds hg d).1.ne'
  let e : S ≃* T := ((Subgroup.subgroupOfEquivOfLe ha).trans ((MulAut.conj g).subgroupMap A)).trans
    (Subgroup.subgroupOfEquivOfLe hb).symm
  obtain ⟨μ,D,hμ,hD,hd,hm,_⟩ := exists_normalized_frameHaar l
  have he := equal_index_by_area Γ S T g e (fun _ => rfl) μ hD hd hm
  exact he.symm.trans (lattice_index d (2*a))

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSurface
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- Closed balls downstairs are exactly the images of the corresponding balls upstairs. -/
theorem project_closedBall (l : ℕ) (x : ℍ) (r : ℝ) :
    projectPoint l '' Metric.closedBall x r = Metric.closedBall (projectPoint l x) r := by
  ext y
  induction y using Quotient.inductionOn with
  | _ z =>
    constructor
    · rintro ⟨w,hw,he⟩
      change dist (projectPoint l z) (projectPoint l x) ≤ r
      change projectPoint l w = projectPoint l z at he
      rw [← he]
      exact (dist_projectPoint_le l w x).trans hw
    · intro hz
      obtain ⟨a,ha⟩ := orbitDistance_attained l x z
      refine ⟨gammaSL l a • z,?_,?_⟩
      · change dist (gammaSL l a • z) x ≤ r
        rw [dist_comm,← ha]
        change dist (projectPoint l x) (projectPoint l z) ≤ r
        rwa [dist_comm]
      · exact Quotient.sound ((planeRel l).symm ⟨a,rfl⟩)

/-- At each fixed radius, all sufficiently deep covering projections give isometric bijections
on all closed balls simultaneously. -/
theorem eventually_isometry_closedBall (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : ℍ,
    Isometry (fun x : Metric.closedBall o r => projectPoint d x.val) ∧
      projectPoint d '' Metric.closedBall o r = Metric.closedBall (projectPoint d o) r := by
  obtain ⟨l,hl⟩ := eventually_ball_distances r
  refine ⟨l,fun d hd o => ⟨Isometry.of_dist_eq ?_,project_closedBall _ _ _⟩⟩
  intro x y
  obtain ⟨u,hu⟩ := orbitDistance_attained d x.val y.val
  change orbitDistance d x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  rw [hu]
  exact hl d hd o x.val y.val x.2 y.2 u

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMotion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped MatrixGroups

/-- Conjugating a closest representative gives a distance bound on the output surface. -/
theorem surfaceMotion_dist_le {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : Surface (d+2*a)) : dist (surfaceMotion hg d x) (surfaceMotion hg d y) ≤ dist x y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ x y =>
    change orbitDistance d (g • x) (g • y) ≤ orbitDistance (d+2*a) x y
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+2*a) x y
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    have h := orbitDistance_le d (g • x) (g • y) v
    rwa [hv,mul_smul,mul_smul,inv_smul_smul,dist_smul,← hu] at h

/-- The image of a closed ball is the closed ball of the same radius. -/
theorem surfaceMotion_closedBall {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : Surface (d+2*a)) (r : ℝ) :
    surfaceMotion hg d '' Metric.closedBall x r = Metric.closedBall (surfaceMotion hg d x) r := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change surfaceMotion hg d '' Metric.closedBall (projectPoint _ x) r =
      Metric.closedBall (surfaceMotion hg d (projectPoint _ x)) r
    rw [surfaceMotion_project,← project_closedBall,← project_closedBall, image_image]
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨g • w,by change dist (g • w) (g • x) ≤ r; rwa [dist_smul],rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨g⁻¹ • w,?_,?_⟩
      · change dist (g⁻¹ • w) x ≤ r
        rw [← dist_smul g,smul_inv_smul]
        exact hw
      · change surfaceMotion hg d (projectPoint _ (g⁻¹ • w)) = projectPoint _ w
        rw [surfaceMotion_project,smul_inv_smul]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.SignedArithmetic
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure
namespace Poly

@[fun_prop] theorem natDifferenceAbs : Poly (fun a : ℕ×ℕ => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  ⟨Procedure.differenceAbs⟩

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckBitArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

attribute [local fun_prop] modularRemainder_poly

@[local fun_prop] private theorem negDigit_poly : Poly (fun t : ℕ × ℕ => negDigit t.1 t.2) :=
  Poly.natDifferenceAbs

/-- A single bit-stack program computes the modular product, with a
polynomial bound uniform in the modulus and its binary operands. -/
theorem binaryProduct_poly : Poly binaryProduct := by
  have rem {f : ProductInput → ℕ} (hf : Poly f) :
      Poly (fun p => f p % p.1.val) := modularRemainder_poly.comp (hf.pair Poly.fst)
  unfold binaryProduct
  exact Poly.pair (rem (by fun_prop))
    (Poly.pair (rem (by fun_prop)) (Poly.pair (rem (by fun_prop))
      (rem (by fun_prop))))

/-- The stack program's output is exactly the canonical four-residue encoding
of the quaternion product used by the enumerator. -/
theorem binaryProduct_correct (l : ℕ) (x y : Address l) :
    binaryProduct (⟨7^l, by positivity⟩,binaryCoords l x,binaryCoords l y) =
      binaryCoords l (x*y) := by
  let n := 7^l
  have hn : 0 < n := by dsimp [n]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have minus (v : ZMod (7^l)) : (negDigit (7^l) v.val : ZMod (7^l)) = -v := by
    have hv := ZMod.val_lt v
    have hi : 0 ≤ (n : ℤ) - (v.val : ℤ) := by omega
    have hcast : (((n : ℤ) - (v.val : ℤ)).natAbs : ℤ) = (n : ℤ) - (v.val : ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg hi]
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hcast
    change (((n : ℤ) - (v.val : ℤ)).natAbs : ZMod n) = -v
    simpa only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] using hh
  have hc (a : ℕ) (z : ZMod n) (h : (a : ZMod n) = z) : a % n = z.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  apply Prod.ext
  · apply hc
    simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
    ring
  · apply Prod.ext
    · apply hc
      simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
      ring
    · apply Prod.ext
      all_goals
        apply hc
        simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
          ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
        ring

/-- The canonical binary product input has length linear in the cover depth. -/
theorem binaryProduct_input_length (l : ℕ) (x y : Address l) :
    (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y) : ProductInput)).length
      + 1 ≤ 80*(l+1) := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound l z
  have bm : (7^l).bits.length ≤ 3*l+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hh := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
    rw [← pow_mul] at hh
    have hp : 0 < 2^(3*l) := by positivity
    omega
  simp only [binaryCoords,prod_code_length,nat_code_length]
  change 2 * (7^l).bits.length + 1 + _ + 1 ≤ _
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  have b5 := bits y.re
  have b6 := bits y.imI
  have b7 := bits y.imJ
  have b8 := bits y.imK
  omega

/-- One fixed finite stack program realizes every modular multiplication in
the listing algorithm, with a polynomial bit-step bound in the cover depth.
The output is the exact coordinate encoding of the product. -/
theorem binaryProduct_bit_steps :
    ∃ p : Procedure code code binaryProduct,
      ∀ (l : ℕ) (x y : Address l), ∃ t ≤ p.bound.eval (80*(l+1)),
        Eval p.program
          (single p.input (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
            : ProductInput)))
          (single p.output (code (binaryCoords l (x*y)))) t := by
  obtain ⟨p⟩ := binaryProduct_poly
  refine ⟨p,?_⟩
  intro l x y
  obtain ⟨t,ht,he⟩ := p.correct (⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
  rw [binaryProduct_correct] at he
  exact ⟨t, ht.trans (p.bound.monotone (binaryProduct_input_length l x y)), he⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverRelativePlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set BorderVNP.Hecke

/-- Recover the exact frame from the carry and its representative, including on seams. -/
theorem carry_mul_relative (x : SL) : gammaSL 1 (frameCarry x) * relativeFrame x = x := by
  simp [frameCarry, relativeFrame]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Metric MeasureTheory Set
open scoped ENNReal NNReal

private theorem sinh_le_cosh_one_mul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    sinh r ≤ cosh 1 * r := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.sinh) (f' := Real.cosh) (a := 0) (b := 1) (C := cosh 1)
    (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (cosh_pos _)]; exact
      cosh_le_cosh.mpr (by simpa [abs_of_nonneg hx.1] using hx.2.le)) r hr
  simpa [Real.norm_eq_abs, abs_of_nonneg (sinh_nonneg_iff.mpr hr.1)] using h

/-- A uniform quadratic upper bound on the area of an actual hyperbolic ball,
independent of its height in the upper half-plane. -/
theorem hyperbolic_ball_area_le (z : UpperHalfPlane) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    volume (closedBall z r) ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
  let region := ((↑) : UpperHalfPlane → ℂ) '' closedBall z r
  let A := exp 1 / z.im
  have hA : 0 ≤ A := (div_pos (exp_pos _) z.im_pos).le
  have hrad : 0 ≤ z.im * sinh r := mul_nonneg z.im_pos.le (sinh_nonneg_iff.mpr hr.1)
  have hf (x : ℂ) (hx : x ∈ region) :
      (↑((1 / ‖x.im‖₊)^2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (A^2) := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hlog := (UpperHalfPlane.dist_log_im_le w z).trans hw
    rw [Real.dist_eq, abs_le] at hlog
    have hratio : z.im ≤ exp 1 * w.im := by
      rw [← Real.exp_log z.im_pos, ← Real.exp_log w.im_pos, ← exp_add, Real.exp_le_exp]
      linarith [hlog.1, hr.2]
    have hrecip : 1 / w.im ≤ A := (div_le_div_iff₀ w.im_pos z.im_pos).mpr (by simpa using hratio)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (↑((1 / ‖w.im‖₊)^2 : ℝ≥0) : ℝ) ≤ A^2
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos w.im_pos]
    exact pow_le_pow_left₀ (one_div_nonneg.mpr w.im_pos.le) hrecip 2
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc
    _ ≤ ∫⁻ _ : ℂ in region, ENNReal.ofReal (A^2) :=
      setLIntegral_mono measurable_const hf
    _ = ENNReal.ofReal (A^2) * ENNReal.ofReal (z.im * sinh r)^2 * NNReal.pi := by
      simp [region, UpperHalfPlane.image_coe_closedBall, mul_assoc]
    _ = ENNReal.ofReal ((exp 1 * sinh r)^2 * Real.pi) := by
      rw [← ENNReal.ofReal_pow hrad, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [A]
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ z.im_ne_zero]
    _ ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (mul_nonneg (exp_pos 1).le (sinh_nonneg_iff.mpr hr.1))
        (mul_le_mul_of_nonneg_left (sinh_le_cosh_one_mul hr) (exp_pos 1).le) 2
      exact (mul_le_mul_of_nonneg_right h Real.pi_pos.le).trans_eq (by ring)

/-- A side of length `L` needs at most `⌊L/r⌋ + 1` radius-`2r` balls to
cover its radius-`r` strip. The total area is linear in `r`. -/
theorem sideStrip_area_le (γ : ℝ → UpperHalfPlane) (hγ : LipschitzWith 1 γ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (sideStrip γ L r) ≤
      ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L+1) * r) := by
  let K := ⌊L / r⌋₊ + 1
  let ballAt (i : Fin K) := closedBall (γ ((i : ℕ) * r)) (2*r)
  have hc : sideStrip γ L r ⊆ ⋃ i : Fin K, ballAt i := by
    intro z hz
    obtain ⟨t, ht, hd⟩ := hz
    let k := ⌊t / r⌋₊
    have hk : k < K := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hr.le))
    refine mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩
    have hlo : (k : ℝ) * r ≤ t :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ht.1 hr.le))
    have hup := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t / r))
    have hdγ := hγ.dist_le_mul t ((k : ℝ) * r)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)] at hdγ
    change dist z (γ ((k : ℝ)*r)) ≤ 2*r
    linarith only [dist_triangle z (γ t) (γ ((k : ℝ)*r)), hd, hdγ, hup]
  let C := (exp 1 * cosh 1)^2 * Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (i : Fin K) : volume (ballAt i) ≤ ENNReal.ofReal (C * (2*r)^2) :=
    hyperbolic_ball_area_le _ ⟨by positivity,hr1⟩
  have hK : (K : ℝ) * r ≤ L + r := by
    have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hL hr.le))
    dsimp [K]
    push_cast
    linarith
  calc
    _ ≤ volume (⋃ i : Fin K, ballAt i) := measure_mono hc
    _ ≤ ∑ i, volume (ballAt i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (C * (2*r)^2) := Finset.sum_le_sum fun i _ => hb i
    _ = ENNReal.ofReal ((K : ℝ) * (C * (2*r)^2)) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hprod := mul_le_mul_of_nonneg_right (hK.trans (show L+r ≤ L+1 by linarith))
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC) hr.le)
      dsimp [C] at hprod ⊢
      linarith only [hprod]

/-- The full strip around finitely many geodesic sides of a polygon has
the same linear bound, with the sum of the side constants. -/
theorem polygonStrip_area_le {E : Type*} [Fintype E] (γ : E → ℝ → UpperHalfPlane)
    (L : E → ℝ) (hγ : ∀ e, LipschitzWith 1 (γ e)) (hL : ∀ e, 0 ≤ L e)
    {r : ℝ} (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (⋃ e, sideStrip (γ e) (L e) r) ≤
      ENNReal.ofReal ((∑ e, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1)) * r) := by
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ e, ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1) * r) :=
      Finset.sum_le_sum fun e _ => sideStrip_area_le _ (hγ e) (hL e) hr hr1
    _ = _ := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun e _ => by have := hL e; positivity

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTangent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped UpperHalfPlane Topology
open Real Filter

private theorem one_add_half_sq_le_cosh {s : ℝ} (hs : 0 ≤ s) :
    1 + s ^ 2 / 2 ≤ Real.cosh s := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ s / 2 by positivity)
  have hsinh := pow_le_pow_left₀ (show 0 ≤ s / 2 by positivity) h 2
  rw [show s = 2 * (s / 2) by ring, Real.cosh_two_mul, Real.cosh_sq']
  nlinarith only [hsinh]

/-- Sending any two gadget vertices to their hyperboloid lifts cannot increase
the length of their connecting wire. -/
theorem dist_tangentChart_le (v w : ℂ) : dist (tangentChart v) (tangentChart w) ≤ dist v w := by
  have h1 := one_add_half_sq_le_cosh (dist_nonneg (x := tangentChart v) (y := tangentChart w))
  rw [cosh_dist_tangentChart] at h1
  have h2 : dist v w ^ 2 = (v.re - w.re)^2 + (v.im - w.im)^2 := by
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  nlinarith only [h1, h2, timeCoord_sq v, timeCoord_sq w,
    sq_nonneg (timeCoord v - timeCoord w), dist_nonneg (x := v) (y := w),
    dist_nonneg (x := tangentChart v) (y := tangentChart w)]

/-- A gadget terminal with Euclidean spatial radius `s` and the unit-speed
geodesic terminal of radius `s` are exactly this far apart. -/
theorem tangentChart_hook (u : ℂ) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist (tangentChart (s • u)) (tangentLine u s) = s - Real.arsinh s := by
  have hle : Real.arsinh s ≤ s := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr hs
  rw [show tangentChart (s • u) = tangentLine u (Real.arsinh s) by simp [tangentLine],
    dist_tangentLine u hu, abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

/-- Any prescribed relative terminal hook allowance works throughout a
sufficiently small ball, independently of the tangent direction. -/
theorem uniform_tangent_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ u : ℂ, ‖u‖ = 1 →
      dist (tangentChart (s • u)) (tangentLine u s) ≤ η * s := by
  have hd : HasDerivAt (fun s : ℝ => s - Real.arsinh s) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_arsinh 0)
    simpa [Pi.sub_def] using h
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev := ht.eventually (gt_mem_nhds hη)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ/2, by positivity, ?_⟩
  intro s hs u hu
  rw [tangentChart_hook u hu hs.1]
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h]
  have hd' : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos h]; linarith [hs.2]
  have he' := he hd' (show s ∈ ({0} : Set ℝ)ᶜ by simpa using h.ne')
  simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
    (show (s - Real.arsinh s) / s ≤ η by simpa [slope, vsub_eq_sub, smul_eq_mul,
      div_eq_inv_mul] using he'.le) |> (fun hh => (div_le_iff₀ h).mp hh)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochBisectors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Set Metric

private theorem bounded_parameter {K : Set UpperHalfPlane} (hK : IsCompact K)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) :
    ∃ T ≥ 0, ∀ z ∈ K, |t z| ≤ T := by
  obtain ⟨T,hT⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image ht).isBounded
  refine ⟨max T 0, le_max_right _ _, ?_⟩
  intro z hz
  have hh := hT (mem_image_of_mem t hz)
  exact (show |t z| ≤ T by simpa [mem_closedBall, Real.dist_eq] using hh).trans (le_max_left _ _)

private theorem bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    {Γ : ℝ → UpperHalfPlane} (hΓ : Isometry Γ)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) (bisector : Set UpperHalfPlane)
    (h : ∀ z ∈ bisector, Γ (t z) = z) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K ∩ bisector, ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  obtain ⟨T,hT,hbound⟩ := bounded_parameter hK t ht
  let γ (s : ℝ) := Γ (s-T)
  refine ⟨2*T, by positivity, γ, Isometry.of_dist_eq (fun x y => ?_), ?_⟩
  · simp only [γ, hΓ.dist_eq, Real.dist_eq]
    congr 1
    ring
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_le.mp (hbound z hz.1)
    exact ⟨t z+T, ⟨by linarith, by linarith⟩, by simp [γ, h z hz.2]⟩

/-- The compact part of any vertical bisector lies on a bounded unit-speed side. -/
theorem vertical_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K) (a : ℝ) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, z.re = a → ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := UpperHalfPlane.mk ⟨a, Real.exp t⟩ (exp_pos t)
  let t (z : UpperHalfPlane) := log z.im
  have hΓ : Isometry Γ := UpperHalfPlane.isometry_vertical_line _
  have ht : Continuous t := UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero)
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | z.re = a}
    (fun z hz => UpperHalfPlane.ext_re_im hz.symm (Real.exp_log z.im_pos))
  exact ⟨L,hL,γ,hi,fun z hz he => h z ⟨hz,he⟩⟩

/-- The spatial x-axis of the hyperboloid maps to the Euclidean unit
semicircle, at unit hyperbolic speed. -/
private theorem unit_semicircle (t : ℝ) :
    (tangentLine 1 t).re = Real.sinh t / Real.cosh t ∧
    (tangentLine 1 t).im = 1 / Real.cosh t := by
  have hv : Real.sinh t • (1 : ℂ) = ((Real.sinh t : ℝ) : ℂ) := by
    rw [Complex.real_smul, mul_one]
  have h : timeCoord (((Real.sinh t : ℝ) : ℂ)) = cosh t := by
    rw [timeCoord, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, add_zero,
      ← Real.cosh_sq', Real.sqrt_sq (cosh_pos _).le]
  change ((Real.sinh t • (1:ℂ)).re / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _) ∧
    (1 / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _)
  rw [hv, h, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact ⟨rfl,rfl⟩

/-- The compact part of any Euclidean semicircle centered on the real axis
lies on a bounded unit-speed hyperbolic side. -/
theorem semicircle_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    (a R : ℝ) (hR : 0 < R) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, (z.re-a)^2 + z.im^2 = R^2 →
        ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := a +ᵥ ((⟨R,hR⟩ : {r : ℝ // 0 < r}) • tangentLine 1 t)
  let t (z : UpperHalfPlane) := Real.arsinh ((z.re-a)/z.im)
  have hg : Isometry (tangentLine 1) :=
    Isometry.of_dist_eq fun u v => dist_tangentLine _ (by simp) u v
  have hΓ : Isometry Γ :=
    (UpperHalfPlane.isometry_real_vadd a).comp ((UpperHalfPlane.isometry_pos_mul _).comp hg)
  have ht : Continuous t := Real.continuous_arsinh.comp
    ((UpperHalfPlane.continuous_re.sub continuous_const).div UpperHalfPlane.continuous_im
      (fun z => z.im_ne_zero))
  have he (z : UpperHalfPlane) (hz : (z.re-a)^2 + z.im^2 = R^2) : Γ (t z) = z := by
    have hc : Real.cosh (t z) = R / z.im := by
      dsimp [t]
      rw [cosh_arsinh]
      apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hR z.im_pos).le).mp
      rw [sq_sqrt (by positivity)]
      field_simp
      linarith only [hz]
    have hs : Real.sinh (t z) = (z.re-a)/z.im := by simp [t]
    apply UpperHalfPlane.ext_re_im
    · simp only [Γ, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re, (unit_semicircle (t z)).1, hc, hs]
      field_simp
      ring
    · simp only [Γ, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im, (unit_semicircle (t z)).2, hc]
      field_simp
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | (z.re-a)^2 + z.im^2 = R^2} he
  exact ⟨L,hL,γ,hi,fun z hz e => h z ⟨hz,e⟩⟩

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The product chart contracts the lengths of all wires, including internal
control and selector cables of the fixed gadget. -/
theorem productChart_dist_le (v w : PiLp 2 fun _ : I => ℂ) :
    dist (productChart v) (productChart w) ≤ dist v w := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, host_dist_sq, PiLp.dist_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (dist_tangentChart_le (v i) (w i)) 2

/-- Uniform terminal hooks for arbitrary unit tangent directions in the full
product, including directions with vanishing components. -/
theorem uniform_product_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ v : PiLp 2 (fun _ : I => ℂ), ‖v‖ ≤ 1 →
      dist (productChart (s • v)) (productLine v s) ≤ η * s := by
  obtain ⟨h, hh, hhook⟩ := uniform_tangent_hooks hη
  refine ⟨h, hh, ?_⟩
  intro s hs v hv
  have hηs := mul_nonneg hη.le hs.1
  rw [← sq_le_sq₀ dist_nonneg hηs, host_dist_sq]
  calc
    _ ≤ ∑ i, ((η*s) * ‖v i‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      have hi := (PiLp.norm_apply_le v i).trans hv
      have hrad : s * ‖v i‖ ∈ Set.Icc (0 : ℝ) h :=
        ⟨mul_nonneg hs.1 (norm_nonneg _), (mul_le_of_le_one_right hs.1 hi).trans hs.2⟩
      have hpt : (s * ‖v i‖) • unitDirection (v i) = s • v i := by
        rw [mul_smul, norm_smul_unitDirection]
      change dist (tangentChart (s • v i)) (tangentLine (unitDirection (v i)) (s * ‖v i‖)) ≤ _
      simpa only [hpt, ← mul_assoc] using
        hhook _ hrad _ (unitDirection_norm (v i))
    _ = (η*s)^2 * ‖v‖^2 := by simp_rw [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg (η*s))

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochDirichlet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open UpperHalfPlane Real Set Metric MeasureTheory

private theorem arithmetic_strip_area (l : ℕ) (tile : Set UpperHalfPlane)
    (ht : tile ⊆ Cover.dirichlet (l+1))
    (hboundary : ∃ s : Finset (Cover.gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier tile, ∃ u ∈ s, dist z I = dist z (Cover.gammaSL (l+1) u • I)) :
    ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip tile r) ≤ ENNReal.ofReal (C*r) := by
  classical
  obtain ⟨s,hn,hcover⟩ := hboundary
  let K := Cover.dirichlet (l+1)
  have hK : IsCompact K := Cover.dirichlet_compact _
  have hline (u : s) :
      ∃ L ≥ (0 : ℝ), ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, dist z I = dist z (Cover.gammaSL (l+1) u.val • I) →
        ∃ t ∈ Icc (0 : ℝ) L, γ t = z := by
    have hsite : Cover.gammaSL (l+1) u.val • I ≠ I := fun he =>
      hn u.val u.property (Cover.eq_one_of_fix _ _ he)
    rcases Cover.bisector_line_or_circle hsite with ⟨a,ha⟩ | ⟨a,R,hR,ha⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := vertical_bounded_arc hK a
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := semicircle_bounded_arc hK a R hR
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
  choose L hL γ hγ hline using hline
  refine ⟨∑ u, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L u+1), ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro u _
    have := hL u
    positivity
  · intro r hr hr1
    apply le_trans (measure_mono ?_) (polygonStrip_area_le γ L (fun u => Isometry.lipschitz (hγ u)) hL hr hr1)
    rintro z ⟨w, hw, hzw⟩
    have hwK : w ∈ K := closure_minimal ht hK.isClosed hw.1
    obtain ⟨u,hu,hwu⟩ := hcover w hw
    obtain ⟨t,ht,he⟩ := hline ⟨u,hu⟩ w hwK hwu
    exact mem_iUnion.mpr ⟨⟨u,hu⟩, t,ht,by simpa only [he] using hzw⟩

/-- Uniform linear area bound on the frontier of the actual tie-resolved Borel tile. -/
theorem planeTileStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (tileStrip (Cover.planeTile l) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ (fun _ hz => hz.1) (Cover.planeTile_frontier_bisectors l)

/-- Any endpoint starting in a tile and leaving its interior is within the
length of the segment of the tile frontier. This works for arbitrary seam conventions. -/
theorem mem_tileStrip_of_leaving {K : Set UpperHalfPlane} {z w : UpperHalfPlane} {r : ℝ}
    (hz : z ∈ K) (hw : w ∉ interior K) (hd : dist z w ≤ r) : z ∈ tileStrip K r := by
  let S := closedBall z r
  have hcon : IsPreconnected S := by
    rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
      UpperHalfPlane.image_coe_closedBall]
    exact isPreconnected_closedBall
  have hzS : z ∈ S := mem_closedBall_self (dist_nonneg.trans hd)
  have hwS : w ∈ S := by simpa only [S, mem_closedBall, dist_comm w z] using hd
  by_contra! h
  have hsub : S ⊆ interior K ∪ interior Kᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro x hx hxf
    exact h ⟨x,hxf,by simpa only [S, mem_closedBall, dist_comm x z] using hx⟩
  have hdis : Disjoint (interior K) (interior Kᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hsub with h | h
  · exact hw (h hwS)
  · exact (interior_subset (h hzS)) hz

open Filter
open scoped Topology

private theorem null_frontier_of_strip {K : Set UpperHalfPlane} {C : ℝ}
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    volume (frontier K) = 0 := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.mul continuousAt_id : ContinuousAt (fun r : ℝ => C*r) 0))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with r hr
  apply le_trans (measure_mono ?_) (h r hr.1 (by linarith only [hr.2]))
  exact fun z hz => ⟨z,hz,by simpa using hr.1.le⟩

/-- The seams of the actual tie-resolved tile are null for hyperbolic area. -/
theorem planeTile_frontier_null (l : ℕ) : volume (frontier (Cover.planeTile l)) = 0 := by
  obtain ⟨_,_,h⟩ := planeTileStrip_area_le l
  exact null_frontier_of_strip h

private theorem rounding_test_of_strip {K : Set UpperHalfPlane} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    ∃ A ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (A*r) ∧
      ∀ z ∈ K, ∀ w, w ∉ interior K → dist z w ≤ r → z ∈ S := by
  refine ⟨2*C, by positivity, ?_⟩
  intro r hr hr1
  obtain ⟨ρ,hρ,hn⟩ := exists_null_frontier_thickening volume (frontier K)
    (show r < 2*r by linarith)
  refine ⟨thickening ρ (frontier K), isOpen_thickening, hn, ?_, ?_⟩
  · have hsub : thickening ρ (frontier K) ⊆ tileStrip K (2*r) := by
      intro z hz
      obtain ⟨w,hw,he⟩ := mem_thickening_iff.mp hz
      exact ⟨w,hw,(he.trans hρ.2).le⟩
    convert (measure_mono hsub).trans (h (2*r) (by positivity) (by linarith)) using 1
    congr 1
    ring
  · intro z hz w hw hd
    obtain ⟨a,ha,hza⟩ := mem_tileStrip_of_leaving hz hw hd
    exact mem_thickening_iff.mpr ⟨a,ha,hza.trans_lt hρ.1⟩

/-- Open null-frontier test bounding every failure of rounding on the actual
Borel tile, with linear area and a constant independent of the segment lengths. -/
theorem exists_planeTile_rounding_test (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ z ∈ Cover.planeTile l, ∀ w, w ∉ interior (Cover.planeTile l) → dist z w ≤ r → z ∈ S := by
  obtain ⟨C,hC,h⟩ := planeTileStrip_area_le l
  exact rounding_test_of_strip hC h

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSignedGroup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped Classical

variable {I : Type*} [Fintype I]

/-- Each orthogonalizing operator `A_j` is an element of this finite group. -/
theorem exists_signedFactor_smul {D : ℕ} (j : Fin D) :
    ∃ g : signedFactorGroup (Cube D), ∀ x : Direction D ℂ, g • x = signedFlip j x := by
  classical
  let flipj : Equiv.Perm (Cube D) := {
    toFun := flip j
    invFun := flip j
    left_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h]
    right_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h] }
  let sign (i : Cube D) := decide (prefixSign j i = -1)
  refine ⟨⟨factorPerm flipj sign, ⟨flipj, sign, rfl⟩⟩, ?_⟩
  intro x
  ext1 i
  change signed (sign i) (x (flip j i)) = prefixSign j i • x (flip j i)
  have hsq : (prefixSign j i)^2 = 1 := by
    simpa only [pow_two] using prefixSign_sq j i
  have hor : prefixSign j i = -1 ∨ prefixSign j i = 1 := by
    have hz : (prefixSign j i - 1) * (prefixSign j i + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hz with h | h <;> [right; left] <;> linarith
  rcases hor with h | h <;> norm_num [sign, h, signed]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochMatching
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {ι β : Type*} [Fintype ι] [Nonempty ι] [Fintype β]

private theorem leastCount_le {R : Type*} [LinearOrder R] (f : ι → R) (i : ι) :
    leastCount f ≤ f i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

private theorem leastCount_attained {R : Type*} [LinearOrder R] (f : ι → R) :
    ∃ i, f i = leastCount f := by
  classical
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image f))
  exact ⟨i, hi⟩

private theorem leastCount_comp {R S : Type*} [LinearOrder R] [LinearOrder S]
    (f : ι → R) {g : R → S} (hg : Monotone g) :
    leastCount (g ∘ f) = g (leastCount f) := by
  obtain ⟨i, hi⟩ := leastCount_attained f
  obtain ⟨j, hj⟩ := leastCount_attained (g ∘ f)
  apply le_antisymm
  · simpa [Function.comp_apply, hi] using leastCount_le (g ∘ f) i
  · rw [← hj]
    exact hg (leastCount_le f j)

private theorem leastCount_sub_le (x y : ι → ℝ) :
    leastCount x - leastCount y ≤ ∑ i, |x i - y i| := by
  obtain ⟨j, hj⟩ := leastCount_attained y
  calc
    leastCount x - leastCount y ≤ x j - y j := by rw [← hj]; gcongr; exact leastCount_le _ _
    _ ≤ |x j - y j| := le_abs_self _
    _ ≤ ∑ i, |x i - y i| := single_le_sum (fun i _ => abs_nonneg (x i - y i)) (mem_univ j)

/-- Dividing the combined counts by the number of packs divides the matched length
by the same factor. -/
theorem matchedLength_div (A : ι → Equiv.Perm β) (length x : β → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    matchedLength A length (fun b => x b / K) = matchedLength A length x / K := by
  unfold matchedLength
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro b _
  rw [mul_div_assoc]
  congr 1
  exact leastCount_comp (fun j => x (A j b)) (g := fun r => r / K)
    (fun _ _ h => div_le_div_of_nonneg_right h hK)

/-- For invariant ideal counts the whole mean length is matched. -/
theorem matchedLength_invariant (A : ι → Equiv.Perm β) (length x : β → ℝ)
    (hx : ∀ j b, x (A j b) = x b) :
    matchedLength A length x = ∑ b, length b * x b := by
  apply sum_congr rfl
  intro b _
  obtain ⟨j, hj⟩ := leastCount_attained (fun j => x (A j b))
  rw [← hj, hx]

/-- The weighted Lipschitz estimate used to pass from ideal to actual motions. -/
theorem matchedLength_lipschitz (A : ι → Equiv.Perm β) (length x y : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b) :
    |matchedLength A length x - matchedLength A length y| ≤
      Fintype.card ι * ∑ b, length b * |x b - y b| := by
  classical
  have hmin (b : β) :
      |leastCount (fun j => x (A j b)) - leastCount (fun j => y (A j b))| ≤
        ∑ j, |x (A j b) - y (A j b)| := by
    rw [abs_le]
    constructor
    · have h := leastCount_sub_le (fun j => y (A j b)) (fun j => x (A j b))
      simp_rw [abs_sub_comm (y _) (x _)] at h
      linarith
    · exact leastCount_sub_le _ _
  unfold matchedLength
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b, |length b * leastCount (fun j => x (A j b)) -
        length b * leastCount (fun j => y (A j b))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, length b * ∑ j, |x (A j b) - y (A j b)| := by
      apply sum_le_sum
      intro b _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hpos b)]
      exact mul_le_mul_of_nonneg_left (hmin b) (hpos b)
    _ = ∑ j, ∑ b, length (A j b) * |x (A j b) - y (A j b)| := by
      simp_rw [mul_sum, hpres]
      rw [sum_comm]
    _ = _ := by
      simp_rw [Equiv.sum_comp (A _) (fun b => length b * |x b - y b|)]
      simp

/-- A half-length lower bound for an actual mean near the invariant ideal mean. -/
theorem half_length_le_matchedLength (A : ι → Equiv.Perm β) (length actual ideal : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b)
    (hinv : ∀ j b, ideal (A j b) = ideal b)
    (herr : Fintype.card ι * ∑ b, length b * |actual b - ideal b| ≤
      (∑ b, length b * ideal b) / 2) :
    (∑ b, length b * ideal b) / 2 ≤ matchedLength A length actual := by
  have h := matchedLength_lipschitz A length actual ideal hpos hpres
  rw [matchedLength_invariant A length ideal hinv, abs_le] at h
  linarith [h.1]

/-- The exact loss from pooling and block rounding is a single remainder. -/
theorem pooledBits_add_mod (m : ℕ) (x : ι → ℕ) :
    pooledBits m x + leastCount x % (Fintype.card ι * m) = leastCount x := by
  let d := Fintype.card ι
  have hdiv : leastCount (fun j => x j / d) = leastCount x / d :=
    leastCount_comp x (g := fun n => n / d) (fun _ _ h => Nat.div_le_div_right h)
  change d * (m * (leastCount (fun j => x j / d) / m)) + _ = _
  rw [hdiv, Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_comm, Nat.div_add_mod']

/-- The total weighted loss is at most one `D * m` block per seed address. -/
theorem pooledLength_loss_le (A : ι → Equiv.Perm β) (length : β → ℝ)
    (counts : β → ℕ) {m : ℕ} (hm : 0 < m) (hpos : ∀ b, 0 ≤ length b) :
    matchedLength A length (fun b => counts b) -
        ∑ b, length b * pooledBits m (fun j => counts (A j b)) ≤
      ∑ b, length b * (Fintype.card ι * m : ℕ) := by
  unfold matchedLength
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hpos b)
  let x : ι → ℕ := fun j => counts (A j b)
  have hmin : leastCount (fun j => (x j : ℝ)) = ((leastCount x : ℕ) : ℝ) :=
    leastCount_comp x (g := fun n => (n : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  change leastCount (fun j => (x j : ℝ)) - (pooledBits m x : ℝ) ≤ _
  rw [hmin, sub_le_iff_le_add]
  have h := pooledBits_add_mod m x
  have hr := Nat.mod_lt (leastCount x) (Nat.mul_pos (Fintype.card_pos (α := ι)) hm)
  exact_mod_cast (show leastCount x ≤ Fintype.card ι * m + pooledBits m x by omega)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochMixingError
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {W B J : Type*} [Fintype W] [Fintype B] [Fintype J] [Nonempty J]

/-- The weighted variation of the whole-pack means is at most the sum of
the single-segment variations. -/
theorem binCounts_variation (width wireLength : W → ℝ) (binLength : B → ℝ)
    (p q : W → B → ℝ) {δ : ℝ} (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w)
    (hb : ∀ b, 0 ≤ binLength b)
    (hsupp : ∀ w b, p w b ≠ q w b → binLength b = wireLength w)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ δ) :
    ∑ b, binLength b * |binCounts width p b - binCounts width q b| ≤
      δ * ∑ w, width w * wireLength w := by
  have hbin (b : B) : |binCounts width p b - binCounts width q b| ≤
      ∑ w, width w * |p w b - q w b| := by
    simp only [binCounts, ← sum_sub_distrib, ← mul_sub]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun w _ => by
      rw [abs_mul, abs_of_nonneg (hw w)]))
  calc
    _ ≤ ∑ b, binLength b * ∑ w, width w * |p w b - q w b| :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbin b) (hb b)
    _ = ∑ w, width w * wireLength w * ∑ b, |p w b - q w b| := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro b _
      by_cases he : p w b = q w b
      · simp [he]
      · rw [hsupp w b he]; ring
    _ ≤ ∑ w, width w * wireLength w * δ := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hclose w) (mul_nonneg (hw w) (hl w))
    _ = _ := by rw [← sum_mul, mul_comm]

/-- Full weighted mean length is preserved when the law for each segment
is supported on bins of its own length. -/
theorem binCounts_length (width wireLength : W → ℝ) (binLength : B → ℝ)
    (q : W → B → ℝ) (hprob : ∀ w, ∑ b, q w b = 1)
    (hsupp : ∀ w b, q w b ≠ 0 → binLength b = wireLength w) :
    ∑ b, binLength b * binCounts width q b = ∑ w, width w * wireLength w := by
  simp_rw [binCounts, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  calc
    _ = ∑ b, (width w * wireLength w) * q w b := by
      apply sum_congr rfl
      intro b _
      by_cases h : q w b = 0
      · simp [h]
      · rw [hsupp w b h]; ring
    _ = _ := by rw [← mul_sum, hprob, mul_one]

/-- If every finite motion law approximates the invariant ideal law to
variation at most `1/(2D)`, at least half the full mean bit length is matched. -/
theorem half_mean_length_of_wire_mixing (A : J → Equiv.Perm B)
    (width wireLength : W → ℝ) (binLength : B → ℝ) (p q : W → B → ℝ)
    (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w) (hb : ∀ b, 0 ≤ binLength b)
    (hlen : ∀ j b, binLength (A j b) = binLength b) (hprob : ∀ w, ∑ b, q w b = 1)
    (hp : ∀ w b, p w b ≠ 0 → binLength b = wireLength w)
    (hq : ∀ w b, q w b ≠ 0 → binLength b = wireLength w)
    (hinv : ∀ w j b, q w (A j b) = q w b)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ 1 / (2 * Fintype.card J)) :
    (∑ w, width w * wireLength w) / 2 ≤ matchedLength A binLength (binCounts width p) := by
  rw [← binCounts_length width wireLength binLength q hprob hq]
  apply half_length_le_matchedLength A binLength _ (binCounts width q) hb hlen
  · intro j b
    simp [binCounts, hinv]
  · have hsupport (w : W) (b : B) (hne : p w b ≠ q w b) : binLength b = wireLength w := by
      by_cases he : p w b = 0
      · exact hq w b (fun h => hne (he.trans h.symm))
      · exact hp w b he
    have hvar := binCounts_variation width wireLength binLength p q hw hl hb hsupport hclose
    have hmul := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    rw [binCounts_length width wireLength binLength q hprob hq]
    apply hmul.trans_eq
    have hD : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochLocality
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Squared concentration of local counts after a move with bounded numbers
of source neighbors and destination neighbors. -/
theorem sum_sq_locality [DecidableEq α] (sources : β → Finset α) (old : α → ℝ) (new : β → ℝ)
    (fanIn fanOut : ℕ) (hnew : ∀ b, 0 ≤ new b)
    (hload : ∀ b, new b ≤ ∑ a ∈ sources b, old a)
    (hIn : ∀ b, (sources b).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun b => a ∈ sources b).card ≤ fanOut) :
    ∑ b, new b ^ 2 ≤ (fanIn : ℝ) * fanOut * ∑ a, old a ^ 2 := by
  classical
  have hlocal (b : β) :
      new b ^ 2 ≤ (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 := by
    calc
      _ ≤ (∑ a ∈ sources b, old a) ^ 2 := by
        apply pow_le_pow_left₀ (hnew b) (hload b)
      _ ≤ ((sources b).card : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hIn b)
        (sum_nonneg fun a _ => sq_nonneg (old a))
  have hsum :
      (∑ b, ∑ a ∈ sources b, old a ^ 2) ≤ (fanOut : ℝ) * ∑ a, old a ^ 2 := by
    calc
      _ = ∑ b, ∑ a, if a ∈ sources b then old a ^ 2 else 0 := by
        simp_rw [← sum_filter]
        simp
      _ = ∑ a, ∑ b, if a ∈ sources b then old a ^ 2 else 0 := sum_comm
      _ ≤ ∑ a, (fanOut : ℝ) * old a ^ 2 := by
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simpa using mul_le_mul_of_nonneg_right
          (show ((univ.filter fun b => a ∈ sources b).card : ℝ) ≤ fanOut
            by exact_mod_cast hOut a) (sq_nonneg (old a))
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ∑ b, (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
      sum_le_sum fun b _ => hlocal b
    _ = (fanIn : ℝ) * ∑ b, ∑ a ∈ sources b, old a ^ 2 := (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped BigOperators

variable {I M B : Type*} [Fintype I] [Fintype M] [Fintype B]

private theorem product_moment [DecidableEq I] (p f : I → M → ℝ) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ m, p i m * f i m := by
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The expectation of a function of one coordinate in the finite product law is its marginal mean. -/
theorem single_moment [DecidableEq I] (p : I → M → ℝ) (hp : ∀ i, ∑ m, p i m = 1)
    (i : I) (f : M → ℝ) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * f (ω i)) = ∑ m, p i m * f m := by
  have h (j : I) : (∑ m, p j m * (if j = i then f m else 1)) =
      if j = i then ∑ m, p j m * f m else 1 := by
    by_cases he : j = i <;> simp [he, hp]
  simpa only [Fintype.prod_ite_eq', h] using
    product_moment p (fun j m => if j = i then f m else 1)

/-- A positive-weight sample attains at most the mean of any observable on the finite law. -/
theorem exists_le_weighted (p f : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (h1 : ∑ m, p m = 1) :
    ∃ m, 0 < p m ∧ f m ≤ ∑ a, p a * f a := by
  have hpos : 0 < ∑ m, p m := by rw [h1]; norm_num
  obtain ⟨k, hk, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun m _ => hp m)).mp hpos
  by_contra! hn
  let v := ∑ a, p a * f a
  have hlt : (∑ a, p a * v) < ∑ a, p a * f a :=
    Finset.sum_lt_sum (fun a _ => by
      by_cases h : p a = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hn a (lt_of_le_of_ne (hp a) (Ne.symm h))).le (hp a))
      ⟨k, hk, mul_lt_mul_of_pos_left (hn k hkpos) hkpos⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl v hlt

/-- A mean count array with uniformly bounded mass per tile has normalized
Euclidean norm at most its total mass bound. -/
theorem uniform_tile_mean_norm {T : Type*} [Fintype T] [Nonempty T]
    (g : T × B → ℝ) (hg : ∀ t b, 0 ≤ g (t, b)) {mass : ℝ} (hm : 0 ≤ mass)
    (hu : ∀ t, ∑ b, g (t,b) ≤ mass / Fintype.card T) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ mass := by
  let k : ℝ := Fintype.card T
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α := T))
  have hb t : ∑ b, (g (t,b))^2 ≤ (mass / k)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => hg t b).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => hg t b) (hu t) 2)
  have he : binEnergy g ≤ k * (mass / k)^2 := calc
    _ = ∑ t, ∑ b, (g (t,b))^2 := Fintype.sum_prod_type _
    _ ≤ ∑ _ : T, (mass / k)^2 := Finset.sum_le_sum fun t _ => hb t
    _ = _ := by simp [k]
  rw [← Real.sqrt_mul hk.le, Real.sqrt_le_iff]
  refine ⟨hm, (mul_le_mul_of_nonneg_left he hk.le).trans_eq ?_⟩
  field_simp

/-- Cauchy–Schwarz turns the tile-normalized Euclidean estimate into a bound
on the total absolute error, with a constant depending only on the number of
relative addresses per tile. -/
theorem tile_l1_le {T : Type*} [Fintype T] (x : T × B → ℝ) :
    (∑ a, |x a|) ≤ Real.sqrt (Fintype.card B) *
      (Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |x a|)
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
  simp only [sq_abs] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [binEnergy, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc, mul_left_comm] using hs

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {T B J : Type*} [Fintype T] [Fintype B] [Fintype J] [Nonempty J]

/-- The length estimate in (6.3), retaining the precise pooling cost and the
weighted variation constant for the actual bin arrays. -/
theorem normalized_length_saving (A : J → Equiv.Perm (T × B)) (length : T × B → ℝ)
    {h : ℝ} (hlen : ∀ b, 0 ≤ length b ∧ length b ≤ h) (hh : 0 ≤ h)
    (hpres : ∀ j b, length (A j b) = length b)
    (counts : T × B → ℕ) (mean : T × B → ℝ) {K ν W out err : ℝ} (hK : 0 < K) (hν : 0 ≤ ν)
    {m : ℕ} (hm : 0 < m)
    (hmean : W / 2 ≤ matchedLength A length mean)
    (hdev : Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun b => counts b / K - mean b)) ≤ err)
    (hsave : out / K ≤ W - ν * ((∑ b, length b * pooledBits m (fun j => counts (A j b))) / K)) :
    out / K ≤ (1 - ν / 2) * W +
        ν * (Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err))) +
        ν * ((∑ b, length b * (Fintype.card J * m : ℕ)) / K) := by
  let s : T × B → ℝ := fun b => counts b / K
  let error := fun b => s b - mean b
  let pooled := ∑ b, length b * pooledBits m (fun j => counts (A j b))
  let loss := ∑ b, length b * (Fintype.card J * m : ℕ)
  have herr : (∑ b, |error b|) ≤ Real.sqrt (Fintype.card B) * err :=
    (tile_l1_le error).trans (mul_le_mul_of_nonneg_left hdev (Real.sqrt_nonneg _))
  have htotal : (∑ b, length b * |error b|) ≤ h * (Real.sqrt (Fintype.card B) * err) := by
    calc
      _ ≤ ∑ b, h * |error b| := sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hlen b).2 (abs_nonneg _)
      _ = h * ∑ b, |error b| := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hh
  have hlip := matchedLength_lipschitz A length s mean (fun b => (hlen b).1) hpres
  have hdiff := (abs_le.mp hlip).1
  have hweight := mul_le_mul_of_nonneg_left htotal
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  have hmatch : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) ≤
      matchedLength A length s := by
    change _ ≤ Fintype.card J * ∑ b, length b * |s b - mean b| at hlip
    dsimp [error] at hweight
    linarith
  have hpool := pooledLength_loss_le A length counts hm (fun b => (hlen b).1)
  change matchedLength A length (fun b => counts b) - pooled ≤ loss at hpool
  have hscaled := div_le_div_of_nonneg_right hpool hK.le
  rw [sub_div, ← matchedLength_div A length (fun b => (counts b : ℝ)) hK.le] at hscaled
  have hcombined : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) -
      loss / K ≤ pooled / K := by
    change matchedLength A length s - pooled / K ≤ loss / K at hscaled
    linarith
  have hweighted := mul_le_mul_of_nonneg_left hcombined hν
  change out / K ≤ W - ν * (pooled / K) at hsave
  change out / K ≤ (1 - ν / 2) * W + _ + ν * (loss / K)
  linarith

private theorem sqrt_binEnergy_triangle {α : Type*} [Fintype α] (x y : α → ℝ) :
    Real.sqrt (binEnergy (fun a => x a + y a)) ≤
      Real.sqrt (binEnergy x) + Real.sqrt (binEnergy y) := by
  have hx : 0 ≤ binEnergy x := sum_nonneg fun a _ => sq_nonneg (x a)
  have hy : 0 ≤ binEnergy y := sum_nonneg fun a _ => sq_nonneg (y a)
  have hid : binEnergy (fun a => x a + y a) = binEnergy x + binEnergy y + 2 * ∑ a, x a * y a := by
    simp only [binEnergy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have hxy := Real.sum_mul_le_sqrt_mul_sqrt univ x y
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hid]
  change _ ≤ Real.sqrt (binEnergy x) * Real.sqrt (binEnergy y) at hxy
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The concentration estimate in (6.3) for profile replacements with
bounded neighboring source and output tiles. -/
theorem normalized_concentration [DecidableEq (T × B)]
    (near : T → Finset (T × B)) (s g : T × B → ℝ) (new : T → ℝ)
    (fanIn fanOut : ℕ) {W err : ℝ} (hnew : ∀ t, 0 ≤ new t)
    (hload : ∀ t, new t ≤ ∑ b ∈ near t, s b)
    (hIn : ∀ t, (near t).card ≤ fanIn)
    (hOut : ∀ b, (univ.filter fun t => b ∈ near t).card ≤ fanOut)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun b => s b - g b)) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy new) ≤
      Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  have hloc := sum_sq_locality near s new fanIn fanOut hnew hload hIn hOut
  change binEnergy new ≤ _ * binEnergy s at hloc
  have hs := Real.sqrt_le_sqrt hloc
  rw [Real.sqrt_mul (by positivity)] at hs
  have htri := sqrt_binEnergy_triangle g (fun b => s b - g b)
  simp only [add_sub_cancel] at htri
  calc
    _ ≤ Real.sqrt (Fintype.card T) * (Real.sqrt ((fanIn : ℝ) * fanOut) * Real.sqrt (binEnergy s)) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((fanIn : ℝ) * fanOut) * (Real.sqrt (Fintype.card T) *
        (Real.sqrt (binEnergy g) + Real.sqrt (binEnergy (fun b => s b - g b)))) := by
      rw [mul_left_comm]
      gcongr
    _ ≤ _ := by rw [mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hmean hdev) (Real.sqrt_nonneg _)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric MeasureTheory Set

variable {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

attribute [instance] DirectionBins.finiteAddress

private theorem null_frontier_finInter {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) {κ : Type*} (s : Finset κ) (A : κ → Set Y)
    (h : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.set_biInter_insert]
    exact null_frontier_inter (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

/-- Arbitrarily small measurable bins with null boundary, permuted exactly by
the finite group. Compactness is needed only on the set of configurations
that can occur, which permits using a closed lifted tile in the full host. -/
theorem exists_directionBins (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ bins : DirectionBins G X,
      (∀ a, MeasurableSet (bins.code ⁻¹' {a}) ∧ μ (frontier (bins.code ⁻¹' {a})) = 0) ∧
      ∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < δ := by
  classical
  have radius (x : X) : ∃ r ∈ Ioo (0 : ℝ) (δ / 2), μ (frontier (ball x r)) = 0 := by
    simpa using exists_null_frontier_thickening μ {x} (show 0 < δ/2 by positivity)
  choose r hr hnull using radius
  obtain ⟨s, hcover⟩ := hS.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x).1⟩)
  let n := s.card
  let centers : Fin n → X := fun i => ((Fintype.equivFin s).symm (Fin.cast (by simp [n]) i)).val
  have hc (x : X) (hx : x ∈ S) : ∃ i, x ∈ ball (centers i) (r (centers i)) := by
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hcover hx)
    let i := (Fintype.equivFin s) ⟨c, hcs⟩
    exact ⟨Fin.cast (by simp [n]) i, by simpa [centers, i] using hxc⟩
  let code (x : X) : (Fin (Fintype.card G) × Fin n → Bool) := fun ji =>
    decide ((Fintype.equivFin G).symm ji.1 • x ∈ ball (centers ji.2) (r (centers ji.2)))
  let right (g : G) := (Fintype.equivFin G).symm.trans ((Equiv.mulRight g).trans (Fintype.equivFin G))
  let perm (g : G) : Equiv.Perm (Fin (Fintype.card G) × Fin n → Bool) :=
    ((right g).prodCongr (Equiv.refl (Fin n))).symm.arrowCongr (Equiv.refl Bool)
  let bins : DirectionBins G X := {
    Address := Fin (Fintype.card G) × Fin n → Bool
    finiteAddress := inferInstance
    code := code
    perm := perm
    equivariant := by
      intro g x
      funext ji
      simp [code, perm, right, mul_smul] }
  refine ⟨bins, ?_, ?_⟩
  · intro a
    let test (ji : Fin (Fintype.card G) × Fin n) : Set X :=
      (((Fintype.equivFin G).symm ji.1 • ·) : X → X) ⁻¹' ball (centers ji.2) (r (centers ji.2))
    let atom (ji : Fin (Fintype.card G) × Fin n) := if a ji then test ji else (test ji)ᶜ
    have hset : bins.code ⁻¹' {a} = ⋂ ji, atom ji := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      change code x = a ↔ ∀ ji, x ∈ atom ji
      rw [funext_iff]
      apply forall_congr'
      intro ji
      cases hj : a ji <;> simp [atom, test, code, hj]
    rw [hset]
    have htest (ji : Fin (Fintype.card G) × Fin n) : MeasurableSet (test ji) :=
      measurableSet_ball.preimage (continuous_const_smul _).measurable
    have hatom (ji : Fin (Fintype.card G) × Fin n) : μ (frontier (atom ji)) = 0 := by
      have hpre : μ (frontier (test ji)) = 0 :=
        measure_mono_null ((continuous_const_smul _).frontier_preimage_subset _)
          (measure_preimage_smul_null (hnull (centers ji.2)) _)
      cases hj : a ji <;> simp [atom, hj, hpre, frontier_compl]
    constructor
    · exact MeasurableSet.iInter fun ji => by cases hj : a ji <;> simp [atom, hj, htest]
    · simpa using null_frontier_finInter μ Finset.univ atom (fun i _ => hatom i)
  · intro x hx y he
    obtain ⟨i, hi⟩ := hc x hx
    have he' := congrFun he ((Fintype.equivFin G) 1, i)
    change code x _ = code y _ at he'
    simp only [code, Equiv.symm_apply_apply, one_smul, decide_eq_decide] at he'
    have hy := he'.mp hi
    change dist x (centers i) < r (centers i) at hi
    change dist y (centers i) < r (centers i) at hy
    calc
      _ ≤ dist x (centers i) + dist (centers i) y := dist_triangle _ _ _
      _ < δ := by rw [dist_comm (centers i) y]; linarith only [hi, hy, (hr (centers i)).2]

omit [Fintype G] [PseudoMetricSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
/-- Invariant ideal law gives invariant bin counts, even if different bins
have different sizes. -/
theorem DirectionBins.ideal_mass (bins : DirectionBins G X) (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) (b : bins.Address) :
    μ (bins.code ⁻¹' {bins.perm g b}) = μ (bins.code ⁻¹' {b}) := by
  rw [← measure_preimage_smul μ g]
  congr 1
  ext x
  change bins.code (g • x) = bins.perm g b ↔ bins.code x = b
  rw [bins.equivariant, Equiv.apply_eq_iff_eq]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenRecurrence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology
open scoped BigOperators

/-- Applying (6.3) to arbitrary children preserves both envelope bounds, with the
unnormalized totals at round `j` multiplied by exactly `K^j`. -/
theorem Batch.le_envelope {K b : ℕ} (T : Batch K) {hK : 0 < K} {r C V w x : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V) (hstep : T.Estimates hK b r C V)
    (hinput : ∀ p : T.Packs 0, T.length p ≤ w ∧ T.concentration p ≤ x) :
    ∀ j ≤ b, ∀ p : T.Packs j,
      let y := envelope r C (Real.sqrt K)⁻¹ V w x j
      T.length p ≤ (K : ℝ)^j * y.1 ∧ T.concentration p ≤ (K : ℝ)^j * y.2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have ht : 0 ≤ (Real.sqrt K)⁻¹ := by positivity
  intro j
  induction j with
  | zero => simpa [envelope] using fun (_ : 0 ≤ b) => hinput
  | succ j ih =>
    intro hj p
    let y := envelope r C (Real.sqrt K)⁻¹ V w x j
    let S := (K : ℝ)^j
    have inputs (i : Fin K) := ih (by omega) (T.child p i)
    have havg : (∑ i, T.length (T.child p i)) / K ≤ S * y.1 := by
      apply (div_le_iff₀ hk).2
      calc
        _ ≤ ∑ _ : Fin K, S * y.1 := Finset.sum_le_sum fun i _ => (inputs i).1
        _ = _ := by simp [mul_comm]
    have hmax : Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun i => T.concentration (T.child p i)) ≤ S * y.2 :=
      Finset.sup'_le _ _ fun i _ => (inputs i).2
    have hround : C * V ≤ S * (C * V) := le_mul_of_one_le_left (mul_nonneg hC hV)
      (one_le_pow₀ hk1)
    obtain ⟨hw, hx⟩ := hstep j (by omega) p
    have hlen := hw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left havg hr)
      (mul_le_mul_of_nonneg_left hmax (mul_nonneg hC ht))) hround)
    have hconc := hx.trans (mul_le_mul_of_nonneg_left
      (add_le_add havg (mul_le_mul_of_nonneg_left hmax ht)) hC)
    constructor
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hlen
        _ = _ := by change _ = (K : ℝ)^(j+1) * (r * y.1 + C * (Real.sqrt K)⁻¹ * y.2 + C * V)
                    dsimp [S]; ring
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hconc
        _ = _ := by change _ = (K : ℝ)^(j+1) * (C * (y.1 + (Real.sqrt K)⁻¹ * y.2))
                    dsimp [S]; ring

private theorem envelope_linear (r C t V M w x : ℝ) (n : ℕ) :
    envelope r C t V (M * w) (M * x) n =
      (M * (envelope r C t 0 w x n).1 + V * (envelope r C t 1 0 0 n).1,
       M * (envelope r C t 0 w x n).2 + V * (envelope r C t 1 0 0 n).2) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp only [envelope, ih, Prod.mk.injEq]; constructor <;> ring

private theorem continuous_envelope (r C V w x : ℝ) (n : ℕ) :
    Continuous (fun t => envelope r C t V w x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf := ih.fst
    have hs := ih.snd
    change Continuous (fun t => (_, _))
    exact ((continuous_const.mul hf).add ((continuous_const.mul continuous_id).mul hs)
      |>.add continuous_const).prodMk (continuous_const.mul (hf.add (continuous_id.mul hs)))

private theorem envelope_zero_fst (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x n).1 = r^n * w := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp [envelope, ih, pow_succ', mul_assoc]

private theorem envelope_zero_snd (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x (n+1)).2 = C * (r^n * w) := by
  simp [envelope, envelope_zero_fst]

/-- The normalized output site cost has coefficient at most `1/2` on the maximum
input cost. The number of steps is chosen before the pattern constants `C`,
`Cin` and `Cout`; the site weight is chosen before the sufficiently large
integer fan-in. Here `A` bounds nonlocal rounded bits by charged length and `L`
bounds initial length by nonlocal bits. -/
theorem exists_shortening_epoch {r L A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ b : ℕ, 0 < b ∧ ∀ C Cin Cout : ℝ, 0 ≤ C → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ K : ℕ in atTop, ∃ hK : 0 < K, ∀ (T : Batch K) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          T.Estimates hK b r C V →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (K : ℝ)^b ≤
              M / 2 + E * V := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (A * L)
  have hsmall : ∀ᶠ b : ℕ in atTop, A * L * r^b < 1/8 :=
    (by simpa using hlim : Tendsto (fun b : ℕ => A * L * r^b) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hsmall
  refine ⟨b+1, by omega, ?_⟩
  intro C Cin Cout hC _ hCout
  let D := Cout * (C * (r^b * L))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let weight := 1 / (8 * (D + 1))
  have hweight : 0 < weight := by dsimp [weight]; positivity
  have hweighted : weight * D < 1/8 := by
    dsimp [weight]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let cost := fun t V w x : ℝ =>
    A * (envelope r C t V w x (b+1)).1 + weight * Cout * (envelope r C t V w x (b+1)).2
  have cont (V w x : ℝ) : Continuous (fun t => cost t V w x) :=
    (continuous_const.mul (continuous_envelope _ _ _ _ _ _).fst).add
      (continuous_const.mul (continuous_envelope _ _ _ _ _ _).snd)
  have hcost : cost 0 0 L (Cin / weight) < 1/2 := by
    dsimp only [cost]
    rw [envelope_zero_fst, envelope_zero_snd]
    dsimp only [D] at hweighted
    linarith only [hb (b+1) (by omega), hweighted]
  let E := max 0 (cost 0 1 0 0) + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left 0 (cost 0 1 0 0)]
  have htiles : cost 0 1 0 0 < E := by dsimp [E]; linarith [le_max_right 0 (cost 0 1 0 0)]
  have ht : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have eventual (V w x e : ℝ) (he : cost 0 V w x < e) :
      ∀ᶠ K : ℕ in atTop, cost (Real.sqrt K)⁻¹ V w x < e :=
    ((cont V w x).continuousAt.tendsto.comp ht).eventually (gt_mem_nhds he)
  refine ⟨weight, hweight, E, hE, ?_⟩
  filter_upwards [eventual 0 L (Cin / weight) _ hcost, eventual 1 0 0 E htiles,
    eventually_gt_atTop 0] with K hinputCoeff htileCoeff hK
  refine ⟨hK, ?_⟩
  intro T M V hM hV hstep hinput p
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hw, hx⟩ := T.le_envelope hr hC hV hstep hinput _ le_rfl p
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hw hA)
    (mul_le_mul_of_nonneg_left hx (mul_nonneg hweight.le hCout))
  apply (div_le_iff₀ (pow_pos hk _)).mpr
  apply hbound.trans
  rw [envelope_linear]
  calc
    _ = (M * cost (Real.sqrt K)⁻¹ 0 L (Cin / weight) + V * cost (Real.sqrt K)⁻¹ 1 0 0) *
        (K : ℝ)^(b+1) := by dsimp only [cost]; ring
    _ ≤ (M * (1/2) + V * E) * (K : ℝ)^(b+1) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hinputCoeff.le hM)
        (mul_le_mul_of_nonneg_left htileCoeff.le hV)) (pow_nonneg hk.le _)
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology Finset

/-- Stage-by-stage estimates imply the hypothesis of the envelope iteration
uniformly over the children and all realized profile branches. -/
theorem Batch.estimates_of_stages {k b : ℕ} (T : Batch k) {hk : 0 < k} {r V : ℝ}
    (hV : 0 ≤ V) {C : Fin b → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hpos : ∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p)
    (hstep : T.StageBounds hk r V C) : T.Estimates hk b r (∑ i, C i) V := by
  intro j hj p
  let i : Fin b := ⟨j,hj⟩
  obtain ⟨hw,hx⟩ := hstep i p
  have hc : C i ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => hC i) (mem_univ _)
  have ht : 0 ≤ (Real.sqrt k)⁻¹ := by positivity
  have ha : 0 ≤ (∑ a, T.length (T.child p a)) / k :=
    div_nonneg (sum_nonneg fun a _ => (hpos _ hj _).1) (Nat.cast_nonneg _)
  let zero : Fin k := ⟨0,hk⟩
  have hm : 0 ≤ univ.sup' ⟨zero, mem_univ _⟩ fun a => T.concentration (T.child p a) :=
    ((hpos _ hj (T.child p zero)).2).trans (le_sup' (fun a => T.concentration (T.child p a)) (mem_univ zero))
  exact ⟨hw.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hm) _)
    (mul_le_mul_of_nonneg_right hc hV)),
    hx.trans (mul_le_mul_of_nonneg_right hc (add_nonneg ha (mul_nonneg ht hm)))⟩

/-- Finite-stage version of Lemma 6.1's arithmetic. The radius and saving
from the fixed crossing determine a single contraction; the round count
is chosen before all coefficients from the relative catalogs and motions. -/
theorem exists_epoch_of_stage_bounds {ν L A : ℝ} (hν : 0 < ν) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    let r := max 0 (1-(ν/2)/2)
    ∃ b : ℕ, 0 < b ∧ ∀ (C : Fin b → ℝ) (Cin Cout : ℝ),
      (∀ i, 0 ≤ C i) → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, ∀ (T : Batch k) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          (∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p) →
          T.StageBounds hk r V C →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (k : ℝ)^b ≤
              M / 2 + E * V := by
  intro r
  have hr : 0 ≤ r := le_max_left ..
  have hr' : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨b,hb,bound⟩ := exists_shortening_epoch hr hr' hL hA
  refine ⟨b,hb,?_⟩
  intro C Cin Cout hC hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := bound (∑ i, C i) Cin Cout (sum_nonneg fun i _ => hC i) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro T M V hM hV hpos step input
  exact h T M V hM hV (T.estimates_of_stages hV hC hpos step) input

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane BorderVNP.Cover.Frame BorderVNP.Epoch
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The product projection eventually preserves distances throughout every fixed-radius ball. -/
theorem eventually_productProjection_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : HyperbolicHost I,
    Isometry (fun z : Metric.closedBall o r => productProjection d z.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productProjection d x.val) (productProjection d y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le x.val o i).trans x.2
  have hy : y.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le y.val o i).trans y.2
  exact ((hl d hd (o i)).1.dist_eq ⟨_,hx⟩ ⟨_,hy⟩)

/-- Whole-network product motion is globally distance-nonincreasing, including factor permutations. -/
theorem productMotion_dist_le {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a)
    (x y : SurfaceHost I (d+2*a)) : dist (productMotion d e hg x) (productMotion d e hg y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  calc
    _ ≤ ∑ i, dist (x (e i)) (y (e i))^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ dist_nonneg (surfaceMotion_dist_le (hg i) d _ _) 2)
    _ = _ := e.sum_comp (fun j => dist (x j) (y j)^2)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRounding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped ENNReal

/-- The chosen representative for any point of the quotient lies in the canonical tile. -/
theorem relativePosition_mem (d : ℕ) (x : Surface (d+1)) : relativePosition d x ∈ planeTile 0 := by
  rcases x with ⟨x⟩
  exact Frame.toBaseTile_mem x

/-- Distinct endpoint sites force a point outside the canonical tile at distance no
greater than the segment length from the first endpoint's relative position. -/
theorem exists_outside_of_rounding {d : ℕ} {x y : Surface (d+1)} {r : ℝ}
    (hr : dist x y ≤ r) (hne : roundedSite d x ≠ roundedSite d y) :
    ∃ v : ℍ, v ∉ planeTile 0 ∧ dist (relativePosition d x) v ≤ r := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  obtain ⟨a,ha⟩ := orbitDistance_attained (d+1) x y
  let w := gammaSL (d+1) a • y
  let u := Frame.toBaseTile x
  refine ⟨gammaSL 1 u • w, ?_, ?_⟩
  · intro hw
    have hu : Frame.toBaseTile w = u :=
      (existsUnique_mem_planeTile 0 w).unique (Frame.toBaseTile_mem w) hw
    have he : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨a,rfl⟩
    apply hne
    change roundedSite d (projectPoint (d+1) x) = roundedSite d (projectPoint (d+1) y)
    rw [he]
    change deckSite d (((Frame.toBaseTile x)⁻¹ : gamma 1) : Deck (d+1)) =
      deckSite d (((Frame.toBaseTile w)⁻¹ : gamma 1) : Deck (d+1))
    rw [hu]
  · change dist (gammaSL 1 u • x) (gammaSL 1 u • w) ≤ r
    rw [dist_smul, ← ha]
    exact hr

/-- A single measurable test for a given radius covers every distinct-site rounding
event, simultaneously for all congruence levels. Its area grows at most linearly. -/
theorem surface_rounding_test : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set ℍ, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ d (x y : Surface (d+1)), dist x y ≤ r → roundedSite d x ≠ roundedSite d y →
        relativePosition d x ∈ S := by
  obtain ⟨C,hC,hs⟩ := Epoch.exists_planeTile_rounding_test 0
  refine ⟨C,hC,?_⟩
  intro r hr hr'
  obtain ⟨S,ho,hn,hm,hcover⟩ := hs r hr hr'
  refine ⟨S,ho,hn,hm,?_⟩
  intro d x y hxy hne
  obtain ⟨v,hv,hd⟩ := exists_outside_of_rounding hxy hne
  exact hcover _ (relativePosition_mem _ _) v (fun h => hv (interior_subset h)) hd

/-- There is one finite list of allowed site moves for every cover level. It covers
rounding of all pairs at distance at most a fixed radius. -/
theorem finite_rounding_moves (h : ℝ) : ∃ (R : ℝ) (M : Finset (gamma 1)), 0 ≤ R ∧
    (∀ a ∈ M, dist I (gammaSL 1 a • I) ≤ 2*R+h) ∧
    ∀ d (x y : Surface (d+1)), dist x y ≤ h →
      ∃ a ∈ M, surfaceAddress d y = surfaceAddress d x * (a : Deck (d+1)) := by
  classical
  obtain ⟨R,hR,hbound⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (2*R+h)
  let hm := finite_sites 1 (ProperSpace.isCompact_closedBall I (2*R+h))
  refine ⟨R,hm.toFinset,hR,?_,?_⟩
  · intro a ha
    rw [dist_comm]
    exact hm.mem_toFinset.mp ha
  · rintro d ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+1) x y
    let w := gammaSL (d+1) u • y
    let b := Frame.toBaseTile x
    let c := Frame.toBaseTile w
    have hw : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨u,rfl⟩
    have hb : dist (gammaSL 1 b • x) I ≤ R := hbound (Frame.toBaseTile_mem x).1
    have hc : dist (gammaSL 1 c • w) I ≤ R := hbound (Frame.toBaseTile_mem w).1
    have he : dist (gammaSL 1 b • w) (gammaSL 1 b • x) ≤ h := by
      rw [dist_smul,dist_comm]
      exact hu ▸ hxy
    refine ⟨b*c⁻¹,hm.mem_toFinset.mpr ?_,?_⟩
    · change dist (gammaSL 1 (b*c⁻¹) • I) I ≤ 2*R+h
      have e : dist (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) ≤ R := by
        rw [map_mul,map_inv,mul_smul,dist_smul,← dist_smul (gammaSL 1 c),smul_inv_smul,dist_comm]
        exact hc
      linarith [dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) (gammaSL 1 b • x),
        dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • x) I]
    · change surfaceAddress d (projectPoint (d+1) y) = _
      rw [hw]
      change ((c⁻¹ : gamma 1) : Deck (d+1)) =
        ((b⁻¹ : gamma 1) : Deck (d+1)) * ((b*c⁻¹ : gamma 1) : Deck (d+1))
      rw [← QuotientGroup.mk_mul]; simp

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzMoves
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The distance between product points is invariant under the integral translation. -/
theorem translatePoint_isometry (s : I → gamma 1) : Isometry (translatePoint s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, host_dist_sq,host_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (dist_smul (gammaSL 1 (s i)) (x i) (y i)))

/-- At one level-independent budget, all routing generators and all nonlocal outcomes of
rounding a segment of length at most `h` belong to the same allowed-move catalog. -/
theorem exists_move_budget (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ d (x y : SurfaceHost I (d+1)), dist x y ≤ h → productAddress d x ≠ productAddress d y →
      ∃ s ∈ allowedMoves I L, productAddress d y = productAddress d x * reduceMove d s := by
  classical
  obtain ⟨_,M,_,_,hM⟩ := finite_rounding_moves h
  let G := {u : gamma 1 | u = 1 ∨ u.val ∈ routingGenerators}
  have hG : G.Finite := (Set.finite_singleton 1).union
    (routingGenerators.finite_toSet.preimage Subtype.val_injective.injOn)
  let T := Set.pi univ (fun _ : I => G ∪ (M : Set (gamma 1)))
  have hT : T.Finite := finite_choices (I := I) (hG.union M.finite_toSet)
  obtain ⟨b,hb⟩ := (hT.image (moveLength (I := I))).bddAbove
  let L := max b 0 + 1
  have bound (s : I → gamma 1) (hs : s ∈ T) : moveLength s ≤ L :=
    (hb ⟨s,hs,rfl⟩).trans ((le_max_left b 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨L,by dsimp [L]; positivity,?_,?_⟩
  · intro s hs hg
    exact mem_allowedMoves.mpr ⟨hs,bound _ (fun i _ => Or.inl (hg i))⟩
  · intro d x y hxy hne
    choose s hs he using (fun i => hM d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy))
    have heq : productAddress d y = productAddress d x * reduceMove d s := funext he
    have hn : s ≠ 1 := by
      intro h
      apply hne
      rw [heq,h]
      funext i
      change surfaceAddress d (x i) = surfaceAddress d (x i) * ((1 : gamma 1) : Deck (d+1))
      simp
    exact ⟨s,mem_allowedMoves.mpr ⟨hn,bound _ (fun i _ => Or.inr (hs i))⟩,heq⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingParallel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Independent tensor contraction is multiplication on disjoint external slots. -/
theorem parallel_value (N : I → Network D P bits) (T : ∀ i, (N i).Tables K)
    (x : Ports (fun ip : I × P => bits ip.2)) :
    (parallel N).value (parallelTables N T) x = ∏ i, (N i).value (T i) (fun p => x (i,p)) := by
  classical
  let e : (parallel N).Assignment ≃ (∀ i, (N i).Assignment) := Equiv.piCurry fun i (b : (N i).Edge) => Fin ((N i).width b) → Bool
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.prod_sigma

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkSew
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

variable {R : Type*} [CommSemiring R]

/-- The contraction of the actual glued network factors into the two
subcontractions conditional on a single assignment to all joined ports. -/
theorem value_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ s : Ports join, O.value outer (joinedPorts x s) * G.value inner s := by
  classical
  let block := fun (z : Ports join × (O.Assignment × G.Assignment)) =>
    (∏ v, O.read outer z.2.1 (joinedPorts x z.1) v) * ∏ v, G.read inner z.2.2 z.1 v
  calc
    _ = ∑ z, block z := by
      apply Fintype.sum_equiv (assignSplit O G) _ _
      intro a
      change (∏ v : O.Site ⊕ G.Site, (O.sew G).read (O.sewTables G outer inner) a x v) = _
      refine (Fintype.prod_sum_type (fun v : O.Site ⊕ G.Site =>
        (O.sew G).read (O.sewTables G outer inner) a x v)).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        apply congrArg (outer v _)
        funext p
        rcases p with ⟨p | i, h⟩ <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      simp only [block, Network.value, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkCut
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

variable {R : Type*} [CommSemiring R]

private theorem sum_cutEquality (S : Finset N.Edge) (f : Ports (N.cutWidths S) → R) :
    (∑ s, f s * N.cutEquality S s) = ∑ a, f (N.doubled S a) := by
  let half := (e : ↥S) → Fin (N.width e.val) → Bool
  let split : Ports (N.cutWidths S) ≃ half × half :=
    Equiv.sumPiEquivProdPi (fun i : N.CutPorts S => Fin (N.cutWidths S i) → Bool)
  calc
    _ = ∑ q, f (split.symm q) * (if q.1 = q.2 then 1 else 0) :=
      Fintype.sum_equiv split _ _ fun s => by
        rw [split.symm_apply_apply]
        have hcond : ((fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e))) ↔
            (split s).1 = (split s).2 := Iff.rfl
        by_cases h : (split s).1 = (split s).2
        · simp only [cutEquality, ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · simp only [cutEquality, ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
        apply congrArg f
        funext i
        cases i <;> rfl
      · intro b _ hne
        simp [Ne.symm hne]
      · simp

/-- Equality on all selected cable ends contracts to exactly one shared
assignment per cable in the original graph. -/
theorem value_cut (S : Finset N.Edge) (table : N.Tables R) (x : Ports bits) :
    N.value table x =
      ∑ s, (N.cut S).value (N.cutTables S table) (joinedPorts x s) * N.cutEquality S s := by
  rw [N.sum_cutEquality S]
  let split : N.Assignment ≃ (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment :=
    Equiv.piEquivPiSubtypeProd (fun e : N.Edge => e ∈ S) (fun e => Fin (N.width e) → Bool)
  let weight := fun (a : (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment) =>
    ∏ v, (N.cut S).read (N.cutTables S table) a.2 (joinedPorts x (N.doubled S a.1)) v
  calc
    _ = ∑ a, weight a := by
      unfold Network.value
      refine Fintype.sum_equiv split _ weight ?_
      intro a
      apply Finset.prod_congr rfl
      intro v _
      change table v _ _ = table v _ _
      congr 1
      funext e
      by_cases he : e.val ∈ S
      · by_cases hs : N.src e.val = v <;> simp [he, hs, joinedPorts, doubled, split] <;> rfl
      · simp [he, split]; rfl
    _ = _ := Fintype.sum_prod_type weight

/-- Replacing any finite set of cables of a finite pack by a joint profile
identity preserves its full tensor on every old external assignment. -/
theorem value_replace {J : Type*} [Fintype J] (S : Finset N.Edge) (table : N.Tables R)
    (profile : J → Network D (N.CutPorts S) (N.cutWidths S))
    (entry : ∀ j, (profile j).Tables R)
    (identity : ∀ s, N.cutEquality S s = ∑ j, (profile j).value (entry j) s)
    (x : Ports bits) :
    N.value table x = ∑ j, ((N.cut S).sew (profile j)).value
      ((N.cut S).sewTables (profile j) (N.cutTables S table) (entry j)) x := by
  rw [N.value_cut S table]
  simp only [identity, value_sew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingSelectorProfile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- The total width of any family of term cables is an integral linear
function of the specified histogram. -/
theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

/-- Each word has a unique valid fixed-width bit encoding. -/
theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

/-- The origin accepts precisely one assignment of selector bits per word. -/
theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in
/-- Contraction over all binary spokes sums each word once, even when
some field-valued local weights cancel. Unused codes contribute zero. -/
theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

/-- The contraction equals the ordinary product of the `j` selected
network tensors on their original external slots. -/
theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in
/-- The histogram network, including all binary selector spokes and the
ordinal banks of internal assignments, realizes the profile tensor of
Definition 3.1 with no multiplicity factors. -/
theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfileNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- All external ports occupy their prescribed locations. -/
theorem network_placedAt (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).PlacedAt place := fun _ => rfl

/-- Exact cost of the physical profile network, including the selector
spokes. The feeder cables have zero length. -/
theorem network_cost (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).cost =
      (j * Nat.clog 2 A : ℝ) * (∑ u, ‖place u‖) + ∑ a, (p a : ℝ) * (N a).cost := by
  classical
  have hplace (a : Fin A) (u : P) : (N a).position ((N a).attach u) = place u := hp a u
  unfold Network.cost
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp [hplace, Nat.cast_mul, ← Finset.mul_sum, mul_assoc]

/-- Cost bound using the paper's per-term cap and the unit-ball placement
of the terminals. -/
theorem network_cost_le (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ)
    (htotal : ∑ a, p a = j) (c : ℝ) (hc : ∀ a, (N a).cost ≤ c) :
    (network N place hball j p).cost ≤ j * (c + Fintype.card P * Nat.clog 2 A) := by
  rw [network_cost N place hball hp]
  have hnorm : ∑ u, ‖place u‖ ≤ (Fintype.card P : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => hball u)
  have hbank : ∑ a, (p a : ℝ) * (N a).cost ≤ (j : ℝ) * c := by
    calc
      _ ≤ ∑ a, (p a : ℝ) * c := by gcongr with a; exact hc a
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, htotal]
  have hsel := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (j : ℝ) * Nat.clog 2 A)
  linarith only [hsel, hbank]

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfileValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

private theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
private theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
private theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

/-- The physical histogram network computes the sum of the tensor products
of the original network values, over exactly the words of the specified
profile. Both the selector and internal bank assignments are summed in
`Network.value`. -/
theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

variable {K : Type*} [CommSemiring K]

private theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

private theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

universe u

variable {I : Type*} [Fintype I] {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

omit [Fintype I] in
/-- The origin of the translated tangent chart is the actual representative center. -/
theorem shiftTo_chart_zero (center : HyperbolicHost I) :
    shiftTo center (productChart 0) = center := by
  ext1 i
  apply UpperHalfPlane.ext_re_im
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).re = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re]
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).im = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im]

/-- The image of a positive axis terminal is its prescribed direction. Negative
terminals follow by linearity of the embedding. -/
theorem crossingAxes_axis (u : Direction D ℂ) (hu : ‖u‖ = 1) (j : Fin D) :
    crossingAxes u hu (EuclideanSpace.single j 1) = signedFlip j u := by
  change (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr ℝ (fun j => signedFlip j u)
      (EuclideanSpace.single j 1) = _
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr_basis ℝ _ j

/-- A strict profile saving in the Euclidean unit ball survives uniform
rescaling, embedding into any product tangent plane, translation to any
representative center, and terminal displacements. This single radius works
for every number of copies and every term histogram of the identity. -/
theorem place_profile_saving {ν : ℝ} (hν : 0 < ν) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ {D : ℕ} {P : Type u} [Fintype P] {bits : P → ℕ}
      (N : Crossing.Network D P bits)
      (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
      (center : HyperbolicHost I) (actual : P → HyperbolicHost I),
      let total := ∑ p, (bits p : ℝ)
      let place := fun v => shiftTo center (productChart (s • axes (N.position v)))
      let canonical := fun p => shiftTo center (productLine (axes (N.position (N.attach p))) s)
      N.cost ≤ (1 - ν) * total →
      (∀ p, dist (actual p) (canonical p) ≤ (ν / 4) * s) →
      placedCost N place + hookCost N place actual ≤ (1 - ν / 2) * s * total := by
  obtain ⟨h, hh, hhook⟩ := uniform_product_hooks (I := I) (show 0 < ν / 4 by positivity)
  refine ⟨h, hh, ?_⟩
  intro s hs D P inst bits N axes center actual total place canonical hc ha
  have hwire : placedCost N place ≤ s * N.cost := by
    unfold placedCost Crossing.Network.cost
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    dsimp only [place]
    rw [(shiftTo_isometry center).dist_eq, mul_left_comm s]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (productChart_dist_le _ _).trans_eq
    rw [dist_smul₀, axes.isometry.dist_eq, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hport : hookCost N place actual ≤ (ν / 2 * s) * total := by
    dsimp only [hookCost, total]
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_comm (ν / 2 * s)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hx := hhook s hs (axes (N.position (N.attach p)))
      (by simpa using N.in_ball (N.attach p))
    have hcan : dist (canonical p) (place (N.attach p)) ≤ ν / 4 * s := by
      dsimp only [canonical, place]
      rw [(shiftTo_isometry center).dist_eq, dist_comm]
      exact hx
    linarith only [dist_triangle (actual p) (canonical p) (place (N.attach p)), ha p, hcan]
  have hscaled := mul_le_mul_of_nonneg_left hc hs.1
  linarith only [hwire, hport, hscaled]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScanSpec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckMeanMath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

variable {J B G : Type*} [Fintype J]

/-- Common natural numerators for a finite rational probability distribution,
including candidates of probability zero. Their sum is the denominator. -/
theorem common_probability_denominator (prob : J → ℚ) (hn : ∀ c, 0 ≤ prob c)
    (hs : ∑ c, prob c = 1) :
    ∃ (P : ℕ) (pnum : J → ℕ), 0 < P ∧ ∑ c, pnum c = P ∧
      (∀ c, prob c = (pnum c : ℚ)/P) ∧ ∀ c, pnum c ≤ P := by
  let P := ∏ c, (prob c).den
  let pnum (c : J) := (prob c).num.natAbs * (P / (prob c).den)
  have hp : 0 < P := Finset.prod_pos (fun c _ => (prob c).den_pos)
  have hcast (c : J) : (pnum c : ℚ) = P * prob c := by
    have hdiv : (prob c).den ∣ P :=
      Finset.dvd_prod_of_mem (fun j : J => (prob j).den) (Finset.mem_univ c)
    have habs : ((prob c).num.natAbs : ℚ) = ((prob c).num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hn c)))
    dsimp only [pnum]
    rw [Nat.cast_mul,Nat.cast_div_charZero hdiv,habs]
    calc
      _ = (P : ℚ) * (((prob c).num : ℚ) / (prob c).den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  have hsum : ∑ c, pnum c = P := by
    have he : (∑ c, (pnum c : ℚ)) = P := by simp_rw [hcast]; rw [← Finset.mul_sum,hs,mul_one]
    exact_mod_cast he
  refine ⟨P,pnum,hp,hsum,?_,?_⟩
  · intro c
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr
    rw [hcast,mul_comm]
  · intro c
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (pnum j)) (Finset.mem_univ c)).trans_eq hsum

variable [Fintype G]

/-- The weighted total is bounded by the common bin bound times the mass of
the integer candidate weights. -/
theorem weighted_le (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) {R : ℕ}
    (h : ∀ c, ∑ g, counts c b g ≤ R) : weighted pnum counts b ≤ (∑ c, pnum c) * R := by
  simpa only [weighted,Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ => Nat.mul_le_mul_left (pnum c) (h c))

variable [Group G]

/-- Deck averaging removes the dependence on the destination tile. -/
theorem mean_eq (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) :
    mean prob counts b x = ∑ c, prob c * ((∑ g, (counts c b g : ℚ)) / Fintype.card G) := by
  apply Finset.sum_congr rfl
  intro c _
  have he : (∑ h, (counts c b (h*x) : ℚ)) = ∑ g, (counts c b g : ℚ) :=
    Equiv.sum_comp (Equiv.mulRight x) (fun g => (counts c b g : ℚ))
  rw [he]

/-- Multiplication by the candidate denominator times the deck order clears
the exact mean to its weighted natural numerator. -/
theorem scaled_mean {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * mean prob counts b x = (weighted pnum counts b : ℚ) := by
  have hP : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [mean_eq,weighted,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,hprob]
  apply Finset.sum_congr rfl
  intro c _
  field_simp
  exact Finset.mul_sum ..

/-- Updating the prior numerator by one weighted table computes exactly the
scaled sum of the previous mean and the new pack mean. -/
theorem scaled_update {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ)
    (old : B → ℕ) (base : B → ℚ)
    (hbase : ∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = old b) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (base b + mean prob counts b x) =
      ((old b + weighted pnum counts b : ℕ) : ℚ) := by
  rw [mul_add,hbase,scaled_mean hp hprob,Nat.cast_add]

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkHost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Crossing
open scoped BigOperators Classical

variable {H : Type*} [PseudoMetricSpace H] {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Exact accounting for the network that computes a profile summand. -/
theorem chargedLength_replace (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) =
      chargedLength N place charged - selectedLength N place S +
        (placedCost G sites + hookCost G sites (oldEndpoint N S place)) := by
  let old := fun e : N.Edge => if charged e then
    (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  let sides : ↥S ⊕ {e : N.Edge // e ∉ S} ≃ N.Edge := Equiv.sumCompl (fun e => e ∈ S)
  have hsplit := sides.sum_comp old
  rw [Fintype.sum_sum_type] at hsplit
  change (∑ e : ↥S, old e.val) + (∑ e : {e : N.Edge // e ∉ S}, old e.val) = ∑ e, old e at hsplit
  have hsel : (∑ e : ↥S, old e.val) = selectedLength N place S := by
    unfold selectedLength
    exact Finset.sum_congr rfl fun e _ => by simp [old, hc e.val e.property]
  rw [hsel] at hsplit
  unfold chargedLength
  change (∑ e : N.CutPorts S ⊕ ({e : N.Edge // e ∉ S} ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  change hookCost G sites (oldEndpoint N S place) +
    ((∑ e : {e : N.Edge // e ∉ S}, old e.val) + placedCost G sites) =
    (∑ e, old e) - selectedLength N place S + _
  linarith only [hsplit]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

set_option maxHeartbeats 1200000 in
/-- For every arbitrary input leaf tuple, the sum on the actual dependent
profile histories gives its full independent tensor product. -/
theorem tensor_histories (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (x : Ports (width bits k n)) :
    (parallelLeaves (pack 0) n a).tensor x =
      ∑ q, (pack n ((S.layer n).state ((S.histories n hn a).term q))).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (pack 0 a).tensor x)).symm
  | succ n ih =>
    let H := fun i : Fin k => S.histories n (by omega) (a i)
    let z := fun (i : Fin k) (t : (H i).Index) => (S.layer n).state ((H i).term t)
    refine (Network.parallel_value (fun i => (parallelLeaves (pack 0) n (a i)).layout)
      (fun i => (parallelLeaves (pack 0) n (a i)).table) x).trans ?_
    trans ∏ i : Fin k, ∑ h : (H i).Index, (pack n (z i h)).tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (a i) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ i, (H i).Index, (S.choose n (by omega) (fun i => z i (c i))).Index,
      (pack (n+1) ((S.choose n (by omega) (fun i => z i (y.1 i))).term y.2)).tensor x
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (pack n (z i (c i))).layout)
      (fun i => (pack n (z i (c i))).table) x).symm.trans (exact n (by omega) (fun i => z i (c i)) x)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfileSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Sum of the bit widths of all the selector spokes, zero-length feeders,
and internal term-bank cables. -/
theorem totalWidth (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ e, (network N place hball j p).width e) =
      j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        ∑ a, p a * (∑ e, (N a).width e) := by
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hp]
  simp only [Nat.cast_id]
  ring

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckEnergy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J]

private theorem mass (prob : J → ℚ) (hp : ∑ j, prob j = 1) : ∑ s : J × G, sampleWeight prob s = 1 := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simpa [sampleWeight, Fintype.sum_prod_type, nsmul_eq_mul, mul_div_cancel₀ _ hn, hn] using hp

omit [Fintype B] in
private theorem firstMoment (prob : J → ℚ) (C : J → B → G → ℕ) (b : B) (x : G) :
    (∑ s : J × G, sampleWeight prob s * C s.1 b (s.2*x)) = PackedDeckMean.mean prob C b 1 := by
  rw [PackedDeckMean.mean_eq prob C b 1, ← PackedDeckMean.mean_eq prob C b x]
  simp only [sampleWeight, Fintype.sum_prod_type, ← Finset.mul_sum, div_eq_mul_inv, PackedDeckMean.mean]
  apply sum_congr rfl
  intro j _
  ring

private theorem scalarVariance {S : Type*} [Fintype S] (p f : S → ℚ) (μ z : ℚ)
    (hp : ∑ s, p s = 1) (hf : ∑ s, p s*f s = μ) :
    (∑ s, p s*((f s-μ)^2 + 2*z*(f s-μ))) = (∑ s, p s*(f s)^2) - μ^2 := by
  have ht (s : S) : p s*((f s-μ)^2+2*z*(f s-μ)) =
      p s*(f s)^2 + (p s*f s)*(2*z-2*μ) + p s*(μ^2-2*z*μ) := by ring
  simp only [ht, sum_add_distrib, ← sum_mul, hf, hp, one_mul]
  ring

private theorem translate_energy (C : B → G → ℕ) (h : G) :
    energy (fun b g => (C b (h*g) : ℚ)) = energy (fun b g => (C b g : ℚ)) := by
  unfold energy
  apply sum_congr rfl
  intro b _
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => (C b g : ℚ)^2)

/-- The expected rational increment is the raw budget minus exactly the squared pack mean.
In particular, prior centered counts make no contribution to this expectation. -/
theorem average_increment (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) :
    let μ := fun b => PackedDeckMean.mean prob C b 1
    (∑ j, prob j * uniformScore A (C j) base μ) = rawBudget prob C - energy (fun (b : B) (_ : G) => μ b) := by
  intro μ
  let p := sampleWeight (G := G) prob
  let f (s : J × G) (b : B) (x : G) : ℚ := C s.1 b (s.2*x)
  let z (b : B) (x : G) : ℚ := (A b x : ℚ) - base b
  have average (g : J × G → ℚ) :
      (∑ j, prob j*((∑ h, g (j,h)) / Fintype.card G)) = ∑ s, p s*g s := by
    simp only [Fintype.sum_prod_type, p, sampleWeight, ← mul_sum, div_eq_mul_inv]
    apply sum_congr rfl
    intro j _
    ring
  let inc (s : J × G) := increment z (fun b g => (C s.1 b g : ℚ)) μ s.2
  change (∑ j, prob j*((∑ h, inc (j,h)) / Fintype.card G)) = _
  rw [average inc]
  change (∑ s, p s * ∑ b, ∑ x, ((f s b x-μ b)^2+2*z b x*(f s b x-μ b))) = _
  have cent (b : B) (x : G) := scalarVariance p (fun s => f s b x) (μ b) (z b x)
    (mass prob hp) (firstMoment prob C b x)
  calc
    _ = ∑ b, ∑ x, ∑ s, p s*((f s b x-μ b)^2 + 2*z b x*(f s b x-μ b)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b, ∑ x, ((∑ s, p s*(f s b x)^2) - μ b^2) := by simp only [cent]
    _ = (∑ s, p s*energy (f s)) - energy (fun (b : B) (_ : G) => μ b) := by
      simp only [energy, sum_sub_distrib, mul_sum]
      congr 1
      rw [sum_comm (f := fun s : J × G => fun b : B => ∑ x : G, p s * f s b x ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [f, translate_energy, Fintype.sum_prod_type, p, sampleWeight, sum_const, card_univ,
        nsmul_eq_mul, rawBudget]
      have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      congr 1
      apply sum_congr rfl
      intro j _
      field_simp

/-- Applying a selected candidate and translation to the physical count bank changes its squared
deviation by the exact score increment. -/
theorem bank_step (A C : B → G → ℕ) (base μ : B → ℚ) (h : G) :
    bankEnergy (fun b x => A b x + C b (h*x)) (fun b => base b+μ b) =
      bankEnergy A base + increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C b g : ℚ)) μ h := by
  simp only [bankEnergy, energy, increment, Nat.cast_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_congr rfl fun _ _ => by ring

/-- The actual motion chosen by the finite-list and digit circuits spends at most this pack's
raw energy budget. The hypothesis is their verified one-pack score comparison. -/
theorem bank_step_le (prob : J → ℚ) (hp : ∑ j, prob j = 1) (A : B → G → ℕ)
    (C : J → B → G → ℕ) (base : B → ℚ) (j : J) (h : G)
    (picked : increment (fun b g => (A b g : ℚ)-base b) (fun b g => (C j b g : ℚ))
        (fun b => PackedDeckMean.mean prob C b 1) h ≤
      ∑ u, prob u * uniformScore A (C u) base (fun b => PackedDeckMean.mean prob C b 1)) :
    bankEnergy (fun b x => A b x+C j b (h*x)) (fun b => base b+PackedDeckMean.mean prob C b 1) ≤
      bankEnergy A base + rawBudget prob C := by
  rw [bank_step]
  apply add_le_add_right
  exact picked.trans ((average_increment prob hp A C base).le.trans (sub_le_self _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckEnergyRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Successive updated banks contain the chosen translated raw counts and exact accumulated
means. The final squared deviation is bounded by the sum of the one-pack raw budgets. -/
theorem run_energy (prob : Fin K → J → ℚ) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1)) :
    bankEnergy (bank K) (base K) ≤ ∑ i, rawBudget (prob i) (C i) := by
  let budget (j : ℕ) := if h : j < K then rawBudget (prob ⟨j,h⟩) (C ⟨j,h⟩) else 0
  have cumulative (t : ℕ) (ht : t ≤ K) : bankEnergy (bank t) (base t) ≤ ∑ j ∈ range t, budget j := by
    induction t with
    | zero => simp [bankEnergy, energy, start]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have hb : bank (t+1) = fun b g => bank t b g + C i (choice i) b (deck i*g) :=
        funext fun b => funext (update i b)
      have hμ : base (t+1) = fun b => base t b + PackedDeckMean.mean (prob i) (C i) b 1 :=
        funext (means i)
      rw [hb,hμ,sum_range_succ]
      have hc : budget t = rawBudget (prob i) (C i) := by simp [budget, i, show t < K from ht]
      rw [hc]
      exact (bank_step_le (prob i) (hp i) (bank t) (C i) (base t) (choice i) (deck i) (picked i)).trans
        (add_le_add (ih (Nat.le_of_lt ht)) le_rfl)
  have full : (∑ i : Fin K, rawBudget (prob i) (C i)) = ∑ j ∈ range K, budget j := by
    rw [← Fin.sum_univ_eq_sum_range budget]
    exact sum_congr rfl fun i _ => by simp [budget, i.isLt]
  rw [full]
  exact cumulative K le_rfl

omit [Group G] in
/-- A one-pack uniform bound on translated raw energies controls its full probability-weighted
budget. Multiplying by the tile count is exactly the normalization of §6. -/
theorem rawBudget_le {tiles radius : ℝ} (prob : J → ℚ)
    (hpos : ∀ j, 0 ≤ prob j) (hp : ∑ j, prob j = 1) (C : J → B → G → ℕ)
    (bound : ∀ j, tiles * ((energy (fun b g => (C j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    tiles * (rawBudget prob C : ℝ) ≤ radius^2 := by
  have mass : ∑ j, ((prob j : ℚ) : ℝ) = 1 := by exact_mod_cast hp
  simp only [rawBudget, Rat.cast_sum, Rat.cast_mul, mul_sum]
  calc
    _ = ∑ j, (prob j : ℝ) * (tiles * (energy (fun b g => (C j b g : ℚ)) : ℝ)) :=
      sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, (prob j : ℝ) * radius^2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (by exact_mod_cast hpos j)
    _ = _ := by rw [← sum_mul, mass, one_mul]

omit [Group G] in
/-- Equation (6.2) for the chosen final bank, rather than merely for some outcome of independent
pack sampling. The bank and mean are divided by the number of original packs. -/
theorem normalized_bound (hK : 0 < K) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (A : B → G → ℕ) (base : B → ℚ) (cost : Fin K → ℚ)
    (hbank : bankEnergy A base ≤ ∑ i, cost i) (hcost : ∀ i, tiles * (cost i : ℝ) ≤ radius^2) :
    Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B =>
      (A z.2 z.1 : ℝ)/K - (base z.2 : ℝ)/K)) ≤ radius / Real.sqrt K := by
  let k : ℝ := K
  let E : ℝ := bankEnergy A base
  have hk : 0 < k := by dsimp [k]; exact_mod_cast hK
  have hE : 0 ≤ E := by
    change 0 ≤ ((∑ b, ∑ g, ((A b g : ℚ)-base b)^2 : ℚ) : ℝ)
    exact_mod_cast (sum_nonneg (s := univ) fun (b : B) _ => sum_nonneg (s := univ) fun (g : G) _ => sq_nonneg ((A b g : ℚ)-base b))
  have hcast : E ≤ ∑ i, (cost i : ℝ) := by dsimp [E]; exact_mod_cast hbank
  have hnorm : tiles * E ≤ k * radius^2 := calc
    _ ≤ tiles * ∑ i, (cost i : ℝ) := mul_le_mul_of_nonneg_left hcast ht
    _ = ∑ i, tiles*(cost i : ℝ) := mul_sum ..
    _ ≤ ∑ _ : Fin K, radius^2 := sum_le_sum fun i _ => hcost i
    _ = _ := by simp [k]
  have hscale : binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k) = E/k^2 := by
    simp only [binEnergy, Fintype.sum_prod_type, ← sub_div, div_pow, ← sum_div, E, bankEnergy, energy, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast]
    rw [sum_comm]
  change Real.sqrt tiles * Real.sqrt (binEnergy (fun z : G × B => (A z.2 z.1 : ℝ)/k - (base z.2 : ℝ)/k)) ≤ radius / Real.sqrt k
  rw [hscale, Real.sqrt_div hE, Real.sqrt_sq hk.le, ← mul_div_assoc, ← Real.sqrt_mul ht,
    div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius)*Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- The complete (6.2) estimate for the actual sequentially updated count bank on the
product deck group. The raw one-pack bound is the geometric concentration bound applied
to the fixed candidate before its final translation. -/
theorem run_concentrated (hK : 0 < K) {radius : ℝ} (hr : 0 ≤ radius)
    (prob : Fin K → J → ℚ) (hn : ∀ i j, 0 ≤ prob i j) (hp : ∀ i, ∑ j, prob i j = 1)
    (C : Fin K → J → B → G → ℕ) (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ)
    (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (picked : ∀ (i : Fin K), increment (fun b g => (bank i.val b g : ℚ)-base i.val b)
        (fun b g => (C i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean (prob i) (C i) b 1) (deck i) ≤
      ∑ j, prob i j * uniformScore (bank i.val) (C i j) (base i.val)
        (fun b => PackedDeckMean.mean (prob i) (C i) b 1))
    (bound : ∀ i j, (Fintype.card G : ℝ) * ((energy (fun b g => (C i j b g : ℚ)) : ℚ) : ℝ) ≤ radius^2) :
    Real.sqrt (Fintype.card G) * Real.sqrt (binEnergy (fun z : G × B =>
      (bank K z.2 z.1 : ℝ)/K - (base K z.2 : ℝ)/K)) ≤ radius / Real.sqrt K :=
  normalized_bound hK (Nat.cast_nonneg _) hr (bank K) (base K) _
    (run_energy prob hp C bank base choice deck start update means picked)
    (fun i => rawBudget_le (prob i) (hn i) (hp i) (C i) (bound i))

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric Set MeasureTheory

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- The placed chart varies continuously with both the center and the tangent
coordinate. This uses Mathlib's product and hyperbolic topologies. -/
theorem continuous_placed_chart :
    Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) := by
  have hc : Continuous tangentChart := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun v w => by simpa using dist_tangentChart_le v w)).continuous
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hcenter := (PiLp.continuous_apply (p := 2) (β := fun _ : I => UpperHalfPlane) i).comp
    (continuous_fst (Y := PiLp 2 fun _ : I => ℂ))
  have hcoord := hc.comp ((PiLp.continuous_apply (p := 2) (β := fun _ : I => ℂ) i).comp
    (continuous_snd (X := HyperbolicHost I)))
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
    ((cv.1 i).re : ℂ) + (cv.1 i).im • ((tangentChart (cv.2 i) : UpperHalfPlane) : ℂ))
  exact (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.comp hcenter)).add
    ((UpperHalfPlane.continuous_im.comp hcenter).smul (UpperHalfPlane.continuous_coe.comp hcoord))

/-- At every positive, sufficiently small scale one can choose null-frontier
bins so that both true endpoints of each oriented segment are within
`η * s` of the corresponding endpoints of its representative, including
zero-speed surface components. -/
theorem exists_endpointBins {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {S : Set X} (hS : IsCompact S)
    (center : X → HyperbolicHost I) (v : X → PiLp 2 (fun _ : I => ℂ))
    (hc : ContinuousOn center S) (hv : ContinuousOn v S) (hunit : ∀ x ∈ S, ‖v x‖ ≤ 1)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hhook : ∀ d : PiLp 2 (fun _ : I => ℂ), ‖d‖ ≤ 1 →
      dist (productChart (s • d)) (productLine d s) ≤ η/3*s) :
    ∃ bins : DirectionBins G X,
      (∀ b, MeasurableSet (bins.code ⁻¹' {b}) ∧ μ (frontier (bins.code ⁻¹' {b})) = 0) ∧
      (∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, bins.code x = bins.code y → ∀ positive : Bool,
        let dir := fun z => if positive then v z else -v z
        dist (shiftTo (center x) (productLine (dir x) s))
          (shiftTo (center y) (productLine (dir y) s)) ≤ η * s := by
  let d (b : Bool) (x : X) := if b then v x else -v x
  let chart (b : Bool) (x : X) := shiftTo (center x) (productChart (s • d b x))
  let endpoint (b : Bool) (x : X) := shiftTo (center x) (productLine (d b x) s)
  have tol (b : Bool) (x : X) (hx : x ∈ S) :
      dist (chart b x) (endpoint b x) ≤ (η / 3) * s := by
    dsimp only [chart, endpoint]
    rw [(shiftTo_isometry (center x)).dist_eq]
    apply hhook
    cases b <;> simpa [d] using hunit x hx
  have cont (b : Bool) : ContinuousOn (chart b) S := by
    change ContinuousOn ((fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) ∘ (fun z => (center z, s • d b z))) S
    apply continuous_placed_chart.continuousOn.comp (t := univ) _ (mapsTo_univ _ _)
    apply hc.prodMk
    apply (continuous_const_smul s).comp_continuousOn
    cases b <;> [exact hv.neg; exact hv]
  have scale (b : Bool) := uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous (cont b))
    (η/3*s) (mul_pos (by positivity) hs)
  choose δ hδ hdiam using scale
  obtain ⟨bins, hnull, hfine⟩ := exists_directionBins (G := G) μ hS
    (lt_min (lt_min (hδ true) (hδ false)) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨bins, hnull, fun x hx y he => (hfine x hx y he).trans_le (min_le_right _ _), ?_⟩
  intro x hx y hy he b
  have hxy := (hfine x hx y he).trans_le (min_le_left _ _)
  have hxy' : dist x y < δ b := by cases b <;> exact lt_of_lt_of_le hxy (by simp)
  have hcxy := hdiam b x hx y hy hxy'
  have ht := dist_triangle4 (endpoint b x) (chart b x) (chart b y) (endpoint b y)
  change dist (endpoint b x) (endpoint b y) ≤ η*s
  rw [dist_comm (endpoint b x) (chart b x)] at ht
  linarith only [ht, hcxy, tol b x hx, tol b y hy]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochCrossingBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory Set

variable {D : ℕ}

/-- Canonical bins on the actual hyperbolic configuration space, with each
`A_j` and the exact ideal probabilities exported together. -/
theorem canonical_crossing_bins {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0 : ℝ) h, ∀ (position : Measure (HyperbolicHost (Cube D))) [SFinite position]
      (speed : Cube D → ℝ) {K : Set (HyperbolicHost (Cube D))}, IsCompact K → ∃ (n : ℕ)
      (code : HyperbolicHost (Cube D) × Direction D ℂ → Fin n) (A : Fin D → Equiv.Perm (Fin n)),
      (∀ j c v, code (c, signedFlip j v) = A j (code (c,v))) ∧
      (∀ b, MeasurableSet (code ⁻¹' {b}) ∧ configurationLaw position speed (frontier (code ⁻¹' {b})) = 0) ∧
      (∀ j b, configurationLaw position speed (code ⁻¹' {A j b}) = configurationLaw position speed (code ⁻¹' {b})) ∧
      (∀ c ∈ K, ∀ v : Direction D ℂ, ‖v‖ = 1 → Function.Injective (fun j => A j (code (c,v)))) ∧
      ∀ c ∈ K, ∀ c' ∈ K, ∀ v v' : Direction D ℂ, ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 →
        code (c,v) = code (c',v') → ∀ b : Bool,
          dist (shiftTo c (productLine (if b then v else -v) s))
            (shiftTo c' (productLine (if b then v' else -v') s)) ≤ η*s := by
  classical
  obtain ⟨h,hh,hhook⟩ := uniform_product_hooks (I := Cube D) (show 0 < η/3 by positivity)
  refine ⟨h,hh,?_⟩
  intro s hs position inst speed K hK
  let G := signedFactorGroup (Cube D)
  let H := HyperbolicHost (Cube D)
  let V := Direction D ℂ
  let μ := configurationLaw position speed
  let : Fintype G := Fintype.ofFinite _
  let : MulAction G H := {
    smul := fun _ c => c
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let : ContinuousConstSMul G H := ⟨fun _ => continuous_id⟩
  let : SFinite μ := by dsimp [μ, configurationLaw]; infer_instance
  let : SMulInvariantMeasure G (H × V) μ := {
    measure_preimage_smul := fun g {E} hE => by
      have hdir := measurePreserving_smul g (idealDirectionLaw speed)
      have h := (MeasurePreserving.id position).prod hdir
      exact h.measure_preimage hE.nullMeasurableSet }
  let S := K ×ˢ Metric.closedBall (0 : V) 1
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  obtain ⟨bins,hnull,hfine,hend⟩ := exists_endpointBins (G := G) μ hS Prod.fst Prod.snd
    continuous_fst.continuousOn continuous_snd.continuousOn
    (fun x hx => by simpa [Metric.mem_closedBall] using hx.2) hη hs.1 (hhook s ⟨hs.1.le,hs.2⟩)
  let e := Fintype.equivFin bins.Address
  choose g hg using (exists_signedFactor_smul (D := D))
  let perm (j : Fin D) := e.symm.trans ((bins.perm (g j)).trans e)
  let code := e ∘ bins.code
  have hcode (a : bins.Address) : code ⁻¹' {e a} = bins.code ⁻¹' {a} := by
    ext x
    exact e.injective.eq_iff
  refine ⟨_,code,perm,?_,?_,?_,?_,?_⟩
  · intro j c v
    have he := bins.equivariant (g j) (c,v)
    change bins.code (c, g j • v) = _ at he
    rw [hg] at he
    simpa only [code, perm, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] using congrArg e he
  · intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [hcode]
    exact hnull a
  · intro j b
    obtain ⟨a,rfl⟩ := e.surjective b
    simp only [perm, Equiv.trans_apply, Equiv.symm_apply_apply, hcode]
    exact bins.ideal_mass μ (g j) a
  · intro c hc v hu j k hjk
    by_contra hj
    let vj := signedFlip j v
    let vk := signedFlip k v
    have hjn : ‖vj‖ = 1 := (signedFlip_orthonormal v hu).1 j
    have hkn : ‖vk‖ = 1 := (signedFlip_orthonormal v hu).1 k
    have he : bins.code (c,vj) = bins.code (c,vk) := by
      have e1 := bins.equivariant (g j) (c,v)
      have e2 := bins.equivariant (g k) (c,v)
      change bins.code (c,g j • v) = _ at e1
      change bins.code (c,g k • v) = _ at e2
      rw [hg] at e1 e2
      have e3 := e.injective (by simpa only [perm, code, Equiv.trans_apply, Function.comp_apply,
        Equiv.symm_apply_apply] using hjk)
      exact e1.trans (e3.trans e2.symm)
    have hdist := hfine (c,vj) ⟨hc,by simpa [Metric.mem_closedBall] using hjn.le⟩ (c,vk) he
    rw [dist_prod_same_left, dist_eq_norm] at hdist
    have hs : ‖vj - vk‖^2 = 2 := by
      rw [norm_sub_sq_real, hjn, hkn, signedFlip_orthogonal hj]
      norm_num
    nlinarith only [hs, hdist, norm_nonneg (vj-vk)]
  · intro c hc c' hc' v v' hv hv' he b
    apply hend (c,v) ⟨hc,by simpa [Metric.mem_closedBall] using hv⟩
      (c',v') ⟨hc',by simpa [Metric.mem_closedBall] using hv'⟩ (e.injective he) b

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.Computation.PoweringMachineRow
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.Runtime

theorem maxLabelPushes_ge {K : Type} {Γ : K → Type} {Λ σ : Type}
    (program : Λ → Turing.TM2.Stmt Γ Λ σ) (labels : List Λ) (label : Λ)
    (member : label ∈ labels) :
    statementPushBound (program label) ≤ maxLabelPushes program labels := by
  induction labels with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

theorem statement_le_programPushBound (tm : Turing.FinTM2) (label : tm.Λ) :
    statementPushBound (tm.m label) ≤ programPushBound tm := by
  apply maxLabelPushes_ge
  simpa using tm.ΛFin.complete label

theorem stepAuxStackLength {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (stmt : Turing.TM2.Stmt Γ Λ σ) (state : σ) (tapes : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux stmt state tapes).stk k).length ≤
      (tapes k).length + statementPushBound stmt := by
  induction stmt generalizing state tapes with
  | push j f next ih =>
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih state (Function.update tapes j (f state :: tapes j))
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | peek j f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using
        ih (f state (tapes j).head?) tapes
  | pop j f next ih =>
      have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
          (tapes k).length := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      have h := ih (f state (tapes j).head?) (Function.update tapes j (tapes j).tail)
      simp only [Turing.TM2.stepAux, statementPushBound]
      omega
  | load f next ih =>
      simpa only [Turing.TM2.stepAux, statementPushBound] using ih (f state) tapes
  | branch condition yes no ihYes ihNo =>
      cases decision : condition state with
      | false =>
          have h := ihNo state tapes
          have hm := Nat.le_max_right (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_false]
          omega
      | true =>
          have h := ihYes state tapes
          have hm := Nat.le_max_left (statementPushBound yes) (statementPushBound no)
          simp only [Turing.TM2.stepAux, statementPushBound, decision, Bool.cond_true]
          omega
  | goto f => simp [Turing.TM2.stepAux, statementPushBound]
  | halt => simp [Turing.TM2.stepAux, statementPushBound]

private theorem iterateSizeBound {α : Type} (f : α → α) (size : α → Nat) (C : Nat)
    (oneStep : ∀ x, size (f x) ≤ size x + C) (n : Nat) (x : α) :
    size ((f^[n]) x) ≤ size x + n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := oneStep ((f^[n]) x)
      have bound : size (f ((f^[n]) x)) ≤ size x + (n + 1) * C := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [Function.iterate_succ_apply'] using bound

theorem executionSizeBound {σ : Type} (step : σ → Option σ) (size : σ → Nat) (C : Nat)
    (oneStep : ∀ a b, step a = some b → size b ≤ size a + C)
    {start finish : σ} {budget : Nat}
    (execution : StateTransition.EvalsToInTime step start (some finish) budget) :
    size finish ≤ size start + budget * C := by
  let liftedSize : Option σ → Nat := fun state => (state.map size).getD 0
  have liftedStep : ∀ state : Option σ,
      liftedSize (state.bind step) ≤ liftedSize state + C := by
    intro state
    cases state with
    | none => simp [liftedSize]
    | some a =>
        cases transition : step a with
        | none => simp [liftedSize, transition]
        | some b => simpa [liftedSize, transition] using oneStep a b transition
  have bound := iterateSizeBound (fun state : Option σ => state.bind step)
    liftedSize C liftedStep execution.steps (some start)
  change liftedSize ((flip bind step)^[execution.steps] (some start)) ≤ _ at bound
  rw [execution.evals_in_steps] at bound
  simp only [liftedSize, Option.map_some, Option.getD_some] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left
    (Nat.mul_le_mul_right C execution.steps_le_m) _)

theorem stepStackLength (tm : Turing.FinTM2) (k : tm.K) (a b : tm.Cfg)
    (transition : tm.step a = some b) :
    (b.stk k).length ≤ (a.stk k).length + programPushBound tm := by
  cases a with
  | mk label state tapes =>
      cases label with
      | none => simp [Turing.FinTM2.step, Turing.TM2.step] at transition
      | some label =>
          have result := Option.some.inj transition
          rw [← result]
          exact Nat.le_trans (stepAuxStackLength _ _ _ _)
            (Nat.add_le_add_left (statement_le_programPushBound tm label) _)

theorem initialStackLength (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm input).stk k).length ≤ input.length := by
  simp only [Turing.initList]
  split
  next same => subst k; exact Nat.le_refl _
  next _ => simp

end BinPackingGames.Foundations.Complexity.Runtime

namespace BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

open Turing

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.MachineFixedBlockMap

namespace BinPackingGames.Foundations.Complexity.PoweringMachineRow

open Turing
open MachineFixedBlockMap
open BinPackingGames.Foundations.PCP

section Chains

variable {K Λ σ : Type} {N : Nat}

variable [DecidableEq K]

end Chains

section Block

variable {K Λ σ : Type} {N M : Nat}

variable [DecidableEq K]

end Block

end BinPackingGames.Foundations.Complexity.PoweringMachineRow

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.BoundedExecution
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

section Transition
variable {C : Type*}

end Transition

theorem run_succ (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (n : Nat) :
    run tm input (n + 1) = stickyNext tm (run tm input n) := by
  simp only [run, Function.iterate_succ_apply']

theorem run_stack_bound (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (n : Nat) (k : tm.K) :
    ((run tm input n).stk k).length ≤ input.length + n * Runtime.programPushBound tm := by
  have h := Runtime.executionSizeBound tm.step (fun c => (c.stk k).length)
    (Runtime.programPushBound tm) (Runtime.stepStackLength tm k)
    (executionToAbsorbing tm.step (Turing.initList tm input) n)
  exact h.trans (Nat.add_le_add_right (Runtime.initialStackLength tm input k) _)

theorem statement_budget (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n < T) (label : tm.Λ) (k : tm.K) :
    ((run tm input n).stk k).length + Runtime.statementPushBound (tm.m label) ≤
      stackCapacity tm input T := by
  have hlen := run_stack_bound tm input n k
  have hstmt := Runtime.statement_le_programPushBound tm label
  have htime := Nat.mul_le_mul_right (Runtime.programPushBound tm) (show n + 1 ≤ T by omega)
  rw [Nat.add_mul, Nat.one_mul] at htime
  unfold stackCapacity
  omega

section Statement
variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

theorem StatementSafe.mono {S S' : Nat} {stmt : Turing.TM2.Stmt Γ Λ σ}
    {state : σ} {tapes : ∀ k, List (Γ k)} (h : StatementSafe S stmt state tapes)
    (hSS' : S ≤ S') : StatementSafe S' stmt state tapes := by
  induction stmt generalizing state tapes with
  | push j f q ih =>
    exact ⟨fun k => (h.1 k).trans hSS', lt_of_lt_of_le h.2.1 hSS', ih h.2.2⟩
  | peek j f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | pop j f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | load f q ih => exact ⟨fun k => (h.1 k).trans hSS', ih h.2⟩
  | branch f yes no ihYes ihNo =>
    refine ⟨fun k => (h.1 k).trans hSS', ?_⟩
    cases decision : f state with
    | false =>
      have hs : StatementSafe S no state tapes := by simpa [decision] using h.2
      simpa [decision] using ihNo hs
    | true =>
      have hs : StatementSafe S yes state tapes := by simpa [decision] using h.2
      simpa [decision] using ihYes hs
  | goto f => exact fun k => (h k).trans hSS'
  | halt => exact fun k => (h k).trans hSS'

omit [DecidableEq K] in
private theorem stackBound_of_budget (S : Nat) (stmt : Turing.TM2.Stmt Γ Λ σ)
    (tapes : ∀ k, List (Γ k))
    (h : ∀ k, (tapes k).length + Runtime.statementPushBound stmt ≤ S) : StackBound S tapes := by
  intro k
  have hk := h k
  omega

theorem statementSafe_of_budget (S : Nat) (stmt : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (tapes : ∀ k, List (Γ k))
    (h : ∀ k, (tapes k).length + Runtime.statementPushBound stmt ≤ S) :
    StatementSafe S stmt state tapes := by
  induction stmt generalizing state tapes with
  | push j f q ih =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_, ?_⟩
    · have hj := h j
      simp only [Runtime.statementPushBound] at hj
      omega
    · apply ih
      intro k
      have hk := h k
      have changed : ((Function.update tapes j (f state :: tapes j)) k).length ≤
          (tapes k).length + 1 := by
        by_cases same : k = j
        · subst k; simp
        · simp [Function.update, same]
      simp only [Runtime.statementPushBound] at hk
      omega
  | peek j f q ih =>
    exact ⟨stackBound_of_budget S _ tapes h, ih _ _ h⟩
  | pop j f q ih =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_⟩
    apply ih
    intro k
    have hk := h k
    have changed : ((Function.update tapes j (tapes j).tail) k).length ≤
        (tapes k).length := by
      by_cases same : k = j
      · subst k; simp
      · simp [Function.update, same]
    simp only [Runtime.statementPushBound] at hk
    omega
  | load f q ih =>
    exact ⟨stackBound_of_budget S _ tapes h, ih _ _ h⟩
  | branch f yes no ihYes ihNo =>
    refine ⟨stackBound_of_budget S _ tapes h, ?_⟩
    cases decision : f state with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ihNo
      intro k
      have hk := h k
      have hm := Nat.le_max_right (Runtime.statementPushBound yes) (Runtime.statementPushBound no)
      simp only [Runtime.statementPushBound] at hk
      omega
    | true =>
      simp only [↓reduceIte]
      apply ihYes
      intro k
      have hk := h k
      have hm := Nat.le_max_left (Runtime.statementPushBound yes) (Runtime.statementPushBound no)
      simp only [Runtime.statementPushBound] at hk
      omega
  | goto f => exact stackBound_of_budget S _ tapes h
  | halt => exact stackBound_of_budget S _ tapes h

end Statement

theorem run_statement_safe (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (T n : Nat) (hn : n < T) (label : tm.Λ) :
    StatementSafe (stackCapacity tm input T) (tm.m label)
      (run tm input n).var (run tm input n).stk :=
  statementSafe_of_budget _ _ _ _ (statement_budget tm input T n hn label)

end BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution

end OAI

end

-- OAI.Computability.BinPacking.CookLevin.ConfigIndex
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

variable {Γ : Type*}

variable {K : Type} {Alphabet : K → Type} [DecidableEq K]

end BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

namespace BinPackingGames.Foundations.Complexity.CookLevin

open Target

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding BoundedExecution

namespace Expr

variable {ι : Type*}

end Expr

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem eval_table {ι A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (input : ι → Bool) (f : A → B) (x : A → Expr ι) (a : A)
    (hx : ∀ z, (x z).eval input = decide (a = z)) (b : B) :
    (table f x b).eval input = decide (f a = b) := by
  apply bool_ext
  simp only [table, Expr.eval_disjoin_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨z, _, rfl⟩, hz⟩
    simp only [Expr.eval, hx, Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with ⟨rfl, hz⟩
    exact decide_eq_true hz
  · intro h
    refine ⟨.and (x a) (.const (decide (f a = b))), ?_, ?_⟩
    · exact ⟨a, by simp, rfl⟩
    · simp [Expr.eval, hx, h]

theorem eval_table₂ {ι A B C : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (input : ι → Bool) (f : A → B → C) (x : A → Expr ι) (y : B → Expr ι)
    (a : A) (b : B) (hx : ∀ z, (x z).eval input = decide (a = z))
    (hy : ∀ z, (y z).eval input = decide (b = z)) (c : C) :
    (table₂ f x y c).eval input = decide (f a b = c) := by
  apply eval_table input _ _ (a, b)
  rintro ⟨za, zb⟩
  simp [Expr.eval, hx, hy, Prod.mk.injEq]

theorem size_table_le {ι A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → Expr ι) (b : B) (C : Nat) (h : ∀ a, (x a).size ≤ C) :
    (table f x b).size ≤ Fintype.card A * (C + 3) + 1 := by
  unfold table
  have hb : ∀ e ∈ Finset.univ.toList.map (fun a => Expr.and (x a)
      (.const (decide (f a = b)))), e.size ≤ C + 2 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simpa only [Expr.size, Nat.add_assoc] using Nat.add_le_add_right (h a) 2
  simpa [Nat.add_assoc] using Expr.size_disjoin_le _ (C + 2) hb

theorem size_table₂_le {ι A B D : Type*} [Fintype A] [Fintype B] [DecidableEq D]
    (f : A → B → D) (x : A → Expr ι) (y : B → Expr ι) (d : D) (C : Nat)
    (hx : ∀ a, (x a).size ≤ C) (hy : ∀ b, (y b).size ≤ C) :
    (table₂ f x y d).size ≤ (Fintype.card A * Fintype.card B) * (2 * C + 4) + 1 := by
  have h := size_table_le (fun p : A × B => f p.1 p.2)
    (fun p => Expr.and (x p.1) (y p.2)) d (2 * C + 1) (fun p => by
      have := hx p.1
      have := hy p.2
      simp only [Expr.size]
      omega)
  simpa only [table₂, Fintype.card_prod, Nat.add_assoc] using h

section Statements

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

theorem eval_readBits {A : Type} [DecidableEq A] {S : Nat}
    (input : ι → Bool) (bits : Fin S → Option A → Expr ι) (xs : List A)
    (hlen : xs.length ≤ S)
    (hbits : ∀ i a, (bits i a).eval input = decide (encode S xs i = a))
    (n : Nat) (a : Option A) :
    (readBits bits n a).eval input = decide (xs[n]? = a) := by
  by_cases hn : n < S
  · simp only [readBits, dite_eq_left hn]
    exact hbits ⟨n, hn⟩ a
  · have hx : xs[n]? = none := List.getElem?_eq_none (by omega)
    simp only [readBits, dite_eq_right hn, Expr.eval, hx]

omit [∀ stack, Fintype (Γ stack)] in
theorem realizes_pushBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Γ k) :
    (pushBits bits k f).Realizes input v (Function.update tapes k (f v :: tapes k)) := by
  refine ⟨h.1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [pushBits, Function.update_self]
    by_cases hi : i.val = 0
    · rw [dite_eq_left hi, eval_table input _ _ v h.1]
      simp [encode, hi]
    · rw [dite_eq_right hi, h.2]
      apply bool_ext
      simp [encode, List.getElem?_cons, hi]
      exact ⟨of_decide_eq_true, decide_eq_true⟩
  · simpa only [pushBits, Function.update_of_ne hj] using h.2 j i a

omit [DecidableEq K] in
theorem realizes_peekBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Option (Γ k) → σ) (hlen : (tapes k).length ≤ S) :
    (peekBits bits k f).Realizes input (f v (tapes k).head?) tapes := by
  refine ⟨?_, h.2⟩
  intro w
  apply eval_table₂ input _ _ _ v (tapes k).head? h.1
  intro a
  simpa [List.head?_eq_getElem?] using
    eval_readBits input (bits.cells k) (tapes k) hlen (h.2 k) 0 a

theorem realizes_popBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (k : K) (f : σ → Option (Γ k) → σ) (hlen : (tapes k).length ≤ S) :
    (popBits bits k f).Realizes input (f v (tapes k).head?)
      (Function.update tapes k (tapes k).tail) := by
  refine ⟨(realizes_peekBits bits input v tapes h k f hlen).1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [popBits, Function.update_self]
    rw [eval_readBits input (bits.cells k) (tapes k) hlen (h.2 k)]
    simp [encode, List.getElem?_tail]
  · simpa only [popBits, Function.update_of_ne hj] using h.2 j i a

omit [DecidableEq K] [∀ stack, Fintype (Γ stack)] in
theorem realizes_loadBits {S : Nat} (bits : DataBits ι Γ σ S) (input : ι → Bool)
    (v : σ) (tapes : ∀ k, List (Γ k)) (h : bits.Realizes input v tapes)
    (f : σ → σ) : (loadBits bits f).Realizes input (f v) tapes := by
  exact ⟨fun w => eval_table input f bits.state v h.1 w, h.2⟩

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem realizes_muxResult {S : Nat} (input : ι → Bool) (condition : Expr ι)
    (yes no : ResultBits ι Γ Λ σ S) (decision : Bool) (hc : condition.eval input = decision)
    (yesCfg noCfg : TM2.Cfg Γ Λ σ)
    (hy : decision = true → yes.Realizes input yesCfg)
    (hn : decision = false → no.Realizes input noCfg) :
    (muxResult condition yes no).Realizes input (if decision then yesCfg else noCfg) := by
  cases decision with
  | false =>
    rcases hn rfl with ⟨⟨hv, hs⟩, hl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hv v
    · intro k i a; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hs k i a
    · intro l; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hl l
  | true =>
    rcases hy rfl with ⟨⟨hv, hs⟩, hl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hv v
    · intro k i a; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hs k i a
    · intro l; simpa only [muxResult, Expr.eval_mux, hc, Bool.false_eq_true, ite_false, ite_true] using hl l

theorem compileAux_correct {S : Nat} (stmt : TM2.Stmt Γ Λ σ)
    (bits : DataBits ι Γ σ S) (input : ι → Bool) (v : σ) (tapes : ∀ k, List (Γ k))
    (safe : StatementSafe S stmt v tapes) (h : bits.Realizes input v tapes) :
    (compileAux stmt bits).Realizes input (TM2.stepAux stmt v tapes) := by
  induction stmt generalizing bits v tapes with
  | push k f next ih =>
    exact ih _ _ _ safe.2.2 (realizes_pushBits bits input v tapes h k f)
  | peek k f next ih =>
    exact ih _ _ _ safe.2 (realizes_peekBits bits input v tapes h k f (safe.1 k))
  | pop k f next ih =>
    exact ih _ _ _ safe.2 (realizes_popBits bits input v tapes h k f (safe.1 k))
  | load f next ih =>
    exact ih _ _ _ safe.2 (realizes_loadBits bits input v tapes h f)
  | branch guard yes no ihy ihn =>
    have hc : (table guard bits.state true).eval input = guard v := by
      rw [eval_table input guard bits.state v h.1]
      cases guard v <;> rfl
    have hy : guard v = true → (compileAux yes bits).Realizes input (TM2.stepAux yes v tapes) := by
      intro hg
      apply ihy bits v tapes _ h
      simpa [StatementSafe, hg] using safe.2
    have hn : guard v = false → (compileAux no bits).Realizes input (TM2.stepAux no v tapes) := by
      intro hg
      apply ihn bits v tapes _ h
      simpa [StatementSafe, hg] using safe.2
    have hm := realizes_muxResult input _ _ _ (guard v) hc _ _ hy hn
    cases hg : guard v <;> simpa [compileAux, TM2.stepAux, hg] using hm
  | goto label =>
    exact ⟨h, fun l => eval_table input _ bits.state v h.1 l⟩
  | halt => exact ⟨h, fun _ => rfl⟩

end Statements

section Encoding

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem inputBits_realizes (S : Nat) (v : σ) (tapes : ∀ k, List (Γ k)) :
    (inputBits S).Realizes (inputEncoding S v tapes) v tapes := by
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq K] [Fintype σ] [∀ stack, Fintype (Γ stack)] in
theorem resultExpr_eval {ι : Type} {S : Nat} (bits : ResultBits ι Γ Λ σ S)
    (input : ι → Bool) (cfg : TM2.Cfg Γ Λ σ) (h : bits.Realizes input cfg)
    (bit : ConfigBit Γ Λ σ S) :
    (resultExpr bits bit).eval input = configEncoding S cfg bit := by
  rcases bit with label | (v | ⟨k, i, a⟩)
  · exact h.2 label
  · exact h.1.1 v
  · exact h.1.2 k i a

theorem transitionExpr_eval (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (v : σ) (tapes : ∀ k, List (Γ k)) (safe : StatementSafe S stmt v tapes)
    (bit : ConfigBit Γ Λ σ S) :
    (transitionExpr S stmt bit).eval (inputEncoding S v tapes) =
      configEncoding S (TM2.stepAux stmt v tapes) bit :=
  resultExpr_eval _ _ _ (compileAux_correct stmt _ _ v tapes safe
    (inputBits_realizes S v tapes)) bit

end Encoding

variable {K : Type} {Γ : K → Type} {Λ σ ι : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ]

theorem size_readBits_le {A : Type} [DecidableEq A] {S : Nat}
    (bits : Fin S → Option A → Expr ι) (C : Nat) (hC : 1 ≤ C)
    (h : ∀ i a, (bits i a).size ≤ C) (n : Nat) (a : Option A) :
    (readBits bits n a).size ≤ C := by
  unfold readBits
  split
  · exact h _ _
  · exact hC

omit [DecidableEq σ] [∀ stack, Fintype (Γ stack)] in
theorem pushBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat)
    (h : bits.Bounded C) (k : K) (f : σ → Γ k) :
    (pushBits bits k f).Bounded (max C (unaryCost σ C)) := by
  refine ⟨fun v => (h.1 v).trans (Nat.le_max_left _ _), ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simp only [pushBits, Function.update_self]
    split
    · exact (size_table_le _ _ _ C h.1).trans (Nat.le_max_right _ _)
    · exact (h.2 _ _ _).trans (Nat.le_max_left _ _)
  · simpa only [pushBits, Function.update_of_ne hj] using
      (h.2 j i a).trans (Nat.le_max_left C (unaryCost σ C))

omit [DecidableEq K] in
theorem peekBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C)
    (h : bits.Bounded C) (k : K) (f : σ → Option (Γ k) → σ) :
    (peekBits bits k f).Bounded (max C (headCost σ (Γ k) C)) := by
  refine ⟨?_, fun j i a => (h.2 j i a).trans (Nat.le_max_left _ _)⟩
  intro v
  exact (size_table₂_le _ _ _ v C h.1
    (fun a => size_readBits_le _ C hC (h.2 k) 0 a)).trans (Nat.le_max_right _ _)

theorem popBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C)
    (h : bits.Bounded C) (k : K) (f : σ → Option (Γ k) → σ) :
    (popBits bits k f).Bounded (max C (headCost σ (Γ k) C)) := by
  refine ⟨(peekBits_bounded bits C hC h k f).1, ?_⟩
  intro j i a
  by_cases hj : j = k
  · subst j
    simpa only [popBits, Function.update_self] using
      (size_readBits_le _ C hC (h.2 k) (i.val + 1) a).trans
        (Nat.le_max_left C (headCost σ (Γ k) C))
  · simpa only [popBits, Function.update_of_ne hj] using
      (h.2 j i a).trans (Nat.le_max_left C (headCost σ (Γ k) C))

omit [DecidableEq K] [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem loadBits_bounded {S : Nat} (bits : DataBits ι Γ σ S) (C : Nat)
    (h : bits.Bounded C) (f : σ → σ) :
    (loadBits bits f).Bounded (max C (unaryCost σ C)) := by
  exact ⟨fun v => (size_table_le f bits.state v C h.1).trans (Nat.le_max_right _ _),
    fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [∀ stack, Fintype (Γ stack)]
  [∀ stack, DecidableEq (Γ stack)] [DecidableEq Λ] in
theorem muxResult_bounded {S : Nat} (condition : Expr ι) (yes no : ResultBits ι Γ Λ σ S)
    (G Y N : Nat) (hc : condition.size ≤ G) (hy : yes.Bounded Y) (hn : no.Bounded N) :
    (muxResult condition yes no).Bounded (2 * G + Y + N + 4) := by
  have hm (x y : Expr ι) (hx : x.size ≤ Y) (hy : y.size ≤ N) :
      (Expr.mux condition x y).size ≤ 2 * G + Y + N + 4 := by
    simp only [Expr.mux, Expr.size]
    omega
  exact ⟨⟨fun v => hm _ _ (hy.1.1 v) (hn.1.1 v),
    fun k i a => hm _ _ (hy.1.2 k i a) (hn.1.2 k i a)⟩,
    fun l => hm _ _ (hy.2 l) (hn.2 l)⟩

theorem compileAux_bounded {S : Nat} (stmt : TM2.Stmt Γ Λ σ)
    (bits : DataBits ι Γ σ S) (C : Nat) (hC : 1 ≤ C) (h : bits.Bounded C) :
    (compileAux stmt bits).Bounded (statementCost stmt C) := by
  induction stmt generalizing bits C with
  | push k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (pushBits_bounded bits C h k f)
  | peek k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (peekBits_bounded bits C hC h k f)
  | pop k f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (popBits_bounded bits C hC h k f)
  | load f next ih =>
    exact ih _ _ (hC.trans (Nat.le_max_left _ _)) (loadBits_bounded bits C h f)
  | branch guard yes no ihy ihn =>
    exact muxResult_bounded _ _ _ _ _ _ (size_table_le guard bits.state true C h.1)
      (ihy bits C hC h) (ihn bits C hC h)
  | goto label =>
    exact ⟨⟨fun v => (h.1 v).trans (Nat.le_max_left _ _),
      fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩,
      fun l => (size_table_le _ _ l C h.1).trans (Nat.le_max_right _ _)⟩
  | halt =>
    exact ⟨⟨fun v => (h.1 v).trans (Nat.le_max_left _ _),
      fun k i a => (h.2 k i a).trans (Nat.le_max_left _ _)⟩,
      fun _ => Nat.le_max_right _ _⟩

theorem transitionExpr_size_le (S : Nat) (stmt : TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (transitionExpr S stmt bit).size ≤ statementCost stmt 1 := by
  have h := compileAux_bounded stmt (inputBits S) 1 (by decide)
    ⟨fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩
  rcases bit with label | (v | ⟨k, i, a⟩)
  · exact h.2 label
  · exact h.1.1 v
  · exact h.1.2 k i a

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

namespace BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

open StatementCircuit

variable {K : Type} (Γ : K → Type) (Λ σ : Type)

variable {Γ Λ σ}

end BinPackingGames.Foundations.Complexity.CookLevin.ConfigIndex

end OAI

end

-- OAI.Computability.BorderVNP.CrossingIdentity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- The bundled antipodal tensor is the product of the equality tests on all its slots. -/
theorem antipodalTensor_bundle (x : Ports (fun _ : Fin D × Bool => t * m)) :
    antipodalTensor K D (t*m) x =
      ∏ j : Fin t, antipodalTensor K D m (fun p => Network.portSlices x (j,p)) := by
  classical
  have hslice : (∀ i : Fin D, x (i, false) = x (i, true)) ↔
      ∀ (j : Fin t) (i : Fin D),
        Network.portSlices x (j, (i,false)) = Network.portSlices x (j, (i,true)) := by
    constructor
    · intro h j i
      funext k
      exact congrFun (h i) _
    · intro h i
      funext k
      obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (h j i) l
  unfold antipodalTensor
  by_cases h : ∀ i : Fin D, x (i,false) = x (i,true)
  · simp [h, hslice.mp h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt hslice.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

/-- Every profile is a network on the same physical antipodal terminals. -/
theorem profile_placedAt (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).PlacedAt antipodalPosition := Profile.network_placedAt e.net antipodalPosition terminal_ball j p

/-- Each profile realizes the sum over all ordered words with that histogram. -/
theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

/-- Summing the profile contractions gives exactly the widened antipodal tensor. -/
theorem profile_sum (e : PaidIdentity K D m) (j : ℕ) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (∑ p ∈ Finset.univ.image (@Profile.histogram e.count j),
      (e.profile j p).value (e.profileTables j p first) x) = antipodalTensor K D (j*m) x := by
  classical
  simp_rw [e.profile_value]
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
  rw [antipodalTensor_bundle]
  simp_rw [e.identity, Fintype.prod_sum]
  rfl

/-- Definition 3.1's strict saving fraction is fixed before selecting either the
number of copies or a histogram. All selector and feeder cables are counted. -/
theorem profile_uniform_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j (p : Fin e.count → ℕ), (∑ a, p a) = j →
      (e.profile j p).cost ≤ (1-ν) * (2*D*m*j) := by
  have hd : 0 < 2*(D:ℝ)*m := by positivity
  let ν := 1 - (e.cap + 2*D*(Nat.clog 2 e.count : ℝ)) / (2*D*m)
  refine ⟨ν, sub_pos.mpr ((div_lt_one hd).mpr e.strict), ?_⟩
  intro j p hp
  have h := Profile.network_cost_le e.net antipodalPosition terminal_ball e.placed j p hp e.cap e.cost_le
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at h
  calc
    _ ≤ j * (e.cap + (D:ℝ) * 2 * Nat.clog 2 e.count) := h
    _ = _ := by dsimp [ν]; field_simp; ring

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkBundle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Reading the common ordinal at a terminal retrieves the correctly oriented old slot. -/
theorem gather_order (s : Ports (N.cutWidths S)) (e : ↥S) (k : Fin (N.width e.val))
    (side : Bool) :
    b.gather s (b.axis e, side) (b.order (b.axis e) ⟨⟨e, rfl⟩, k⟩) =
      if b.positive e = side then s (.inl e) k else s (.inr e) k := by
  let t : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) := ⟨⟨e,rfl⟩, k⟩
  let read := fun z : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) =>
    let loc := b.locatePart (b.axis e, side) z
    s loc.1.val loc.2
  change read ((b.order (b.axis e)).symm ((b.order (b.axis e)) t)) = _
  refine (congrArg read ((b.order (b.axis e)).symm_apply_apply t)).trans ?_
  let readSlot := fun z : Σ q : {q : N.CutPorts S // b.terminal q = (b.axis e, side)},
        Fin (N.cutWidths S q.val) => s z.1.val z.2
  by_cases hs : b.positive e = side
  · rw [ite_eq_left hs]
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inl e, Prod.ext rfl hs⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc
  · rw [ite_eq_right hs]
    have hn : (!b.positive e) = side := by cases he : b.positive e <;> cases side <;> simp_all
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inr e, Prod.ext rfl hn⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc

/-- Equality of the gathered antipodal words tests exactly the joint equality
on all cut ends, irrespective of the orientation of their intervals. -/
theorem cutEquality_gather {K : Type*} [Field K] (s : Ports (N.cutWidths S)) :
    N.cutEquality S s = antipodalTensor K D w (b.gather s) := by
  have hiff : ((fun e : ↥S => s (.inl e)) = fun e : ↥S => s (.inr e)) ↔
      ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true) := by
    constructor
    · intro h i
      funext k
      obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := (b.order i).surjective k
      subst i
      have hbit := congrFun (congrFun h e) t
      simp only [gather_order]
      cases b.positive e
      · simpa using hbit
      · simpa using hbit.symm
    · intro h
      funext e k
      have hbit := congrFun (h (b.axis e)) (b.order (b.axis e) ⟨⟨e,rfl⟩, k⟩)
      have eq := (b.gather_order s e k false).symm.trans
        (hbit.trans (b.gather_order s e k true))
      cases he : b.positive e
      · simpa [he] using eq
      · simpa [he] using eq.symm
  unfold Network.cutEquality antipodalTensor
  by_cases h : ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

end Bundle

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Packing

universe u

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- Every attained histogram history over a given leaf tuple has exactly
that tuple's admissible leaves. -/
theorem fromInputs_histories (test : A 0 → Prop) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (ha : allLeaves test n a) (q : (S.histories n hn a).Index) :
    S.fromInputs test n ((S.histories n hn a).term q) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact fun i => ih (by omega) (a i) (ha i) (q.1 i)

/-- Passing to the chosen input leaves preserves both stage bounds. -/
theorem stageBounds_batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop)
    {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : (S.batch W X).StageBounds hk r V C) :
    (S.batchFrom W X test).StageBounds hk r V C := fun i z => rows i z.val

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

private theorem flat_product [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (parallelLeaves leaf b (leavesEquiv k A b flat)).tensor (nestedPorts bits k b x) =
      ∏ i, (leaf (flat i)).tensor (fun p => x (i,p)) := by
  induction b with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => (leaf (flat i)).tensor (fun p => x (i,p)))).symm
  | succ b ih =>
    let N := fun i : Fin k => parallelLeaves leaf b (leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))))
    have hprod := Network.parallel_value (fun i => (N i).layout) (fun i => (N i).table) (nestedPorts bits k (b+1) x)
    refine hprod.trans ?_
    let f (z : Fin (k^(b+1))) := (leaf (flat z)).tensor (fun p => x (z,p))
    have he := (copyIndex k b).prod_comp f
    rw [Fintype.prod_prod_type] at he
    apply Eq.trans _ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => flat (copyIndex k b (i,j)))
      (fun q => x (copyIndex k b (i,q.1),q.2))

/-- For every flat array of arbitrary input packs, nested parallel grouping has the same
tensor as their ordinary flat parallel union, with the exact free-port relabelling. -/
theorem tensor_parallelLeaves [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b (parallelLeaves leaf b (leavesEquiv k A b flat))).tensor x =
      (parallelPacks (fun i => leaf (flat i))).tensor x :=
  (flat_product leaf b flat x).trans (Network.parallel_value (fun i => (leaf (flat i)).layout)
    (fun i => (leaf (flat i)).table) x).symm

/-- The full dependent histogram sum for one inner epoch, exposed on the flat external ports
required by the next placement or sewing operation. -/
theorem System.tensor_flatHistories [CommSemiring R] {b : ℕ} {A : ℕ → Type*} (S : System k b A)
    (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R) (exact : S.Exact pack)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    (parallelPacks (fun i => pack 0 (flat i))).tensor x =
      ∑ q, (flattenPack n (pack n ((S.layer n).state ((S.histories n hn (leavesEquiv k (A 0) n flat)).term q)))).tensor x :=
  (tensor_parallelLeaves (pack 0) n flat x).symm.trans
    (S.tensor_histories pack exact n hn (leavesEquiv k (A 0) n flat) (nestedPorts bits k n x))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckEnergyArrays
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

omit [Fintype B] in

/-- The rational accumulator mean is exactly the real motionMean of the placed pack. -/
theorem mean_cast (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ) (i : Fin K) (a : G × B) :
    ((PackedDeckMean.mean (prob i) (C i) a.2 1 : ℚ) : ℝ) =
      motionMean (motionWeight prob) (moved C) i a := by
  rw [PackedDeckMean.mean_eq _ _ _ 1, ← PackedDeckMean.mean_eq _ _ _ a.1]
  simp only [PackedDeckMean.mean, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    motionMean, motionWeight, moved, Fintype.sum_prod_type, ← mul_sum]
  apply sum_congr rfl
  intro j _
  ring

omit [Group G] in

/-- The unshifted count matrix in the geometric single-pack bound has the same energy as
the cast of its exact rational energy. -/
theorem energy_cast_counts (f : B → G → ℕ) :
    ((energy (fun b g => (f b g : ℚ)) : ℚ) : ℝ) =
      binEnergy (fun a : G × B => (f a.2 a.1 : ℝ)) := by
  simp only [energy, binEnergy, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype B] in

/-- For every coordinate, the final centered bank is the sum of the chosen counts minus
the sum of the true independent-motion means. -/
theorem centered_final (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (a : G × B) :
    (bank K a.2 a.1 : ℝ) - (base K a.2 : ℝ) =
      (∑ i, moved C i (choice i,deck i) a) - ∑ i, motionMean (motionWeight prob) (moved C) i a := by
  let diff (i : Fin K) := moved C i (choice i,deck i) a - motionMean (motionWeight prob) (moved C) i a
  let term (j : ℕ) := if h : j < K then diff ⟨j,h⟩ else 0
  have hb (t : ℕ) (ht : t ≤ K) : (bank t a.2 a.1 : ℝ) - (base t a.2 : ℝ) = ∑ j ∈ range t, term j := by
    induction t with
    | zero =>
      have he : (bank 0 a.2 a.1 : ℝ) = (base 0 a.2 : ℝ) := by exact_mod_cast start a.2 a.1
      simp [he]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have ha := update i a.2 a.1
      have hμ := means i a.2
      change bank (t+1) a.2 a.1 = bank t a.2 a.1 + C i (choice i) a.2 (deck i*a.1) at ha
      change base (t+1) a.2 = base t a.2 + PackedDeckMean.mean (prob i) (C i) a.2 1 at hμ
      rw [ha,hμ,Nat.cast_add,Rat.cast_add,mean_cast _ _ i a, sum_range_succ, ← ih (by omega)]
      have hs : term t = diff i := by simp [term, i, show t < K from ht]
      rw [hs]
      dsimp only [diff,moved]
      ring
  rw [hb K le_rfl, ← Fin.sum_univ_eq_sum_range term, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [term,diff,i.isLt]

/-- The left side of (6.2) in the independent-motion convention is precisely the normalized
final-bank energy controlled by the actual greedy run. -/
theorem normalized_array (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1) :
    binEnergy (fun a : G × B => (bank K a.2 a.1 : ℝ)/K - (base K a.2 : ℝ)/K) =
      binEnergy (fun a => (∑ i, moved C i (choice i,deck i) a)/K -
        (∑ i, motionMean (motionWeight prob) (moved C) i a)/K) := by
  apply congrArg binEnergy
  funext a
  rw [← sub_div, ← sub_div, centered_final prob C bank base choice deck start update means a]

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- The pieces of a cable have its original total width. -/
theorem sum_bands_width (e : N.Edge) : ∑ j, (N.bands label).width (e,j) = N.width e := by
  simpa using Fintype.card_congr (N.bandIndex label e)

/-- Splitting the bands preserves contraction against every external assignment. -/
theorem value_bands {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits) :
    (N.bands label).value (N.bandTables label table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.bandAssignments label) _ _ fun _ => rfl

/-- Every weight depending only on the old cable charges the same total after splitting. -/
theorem weighted_bands (weight : N.Edge → ℝ) :
    ∑ c : (N.bands label).Edge, ((N.bands label).width c : ℝ) * weight c.1 =
      ∑ e, (N.width e : ℝ) * weight e := by
  change (∑ c : N.Edge × J, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ j, ((N.bands label).width (e,j) : ℝ) * weight e) = _
  exact (Finset.sum_mul _ _ _).symm.trans (congrArg (· * weight e) (by exact_mod_cast N.sum_bands_width label e))

/-- The inherited old charge mask preserves charged length in any metric placement. -/
theorem chargedLength_bands {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    Epoch.chargedLength (N.bands label) place (fun c => charged c.1) =
      Epoch.chargedLength N place charged := by
  unfold Epoch.chargedLength
  simpa only [bands, mul_ite, mul_zero] using N.weighted_bands label
    (fun e => if charged e then dist (place (N.src e)) (place (N.dst e)) else 0)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverProductSamplesCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W : Type*} [Group G] (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [Fintype I] [MeasurableSpace (Cosets Γ)] {d n : ℕ}

/-- Exact expectation of an integer count in a shared pack motion, expressed as the
permutation-averaged sum of individual frame event probabilities divided by the tile count. -/
theorem packBinCount_mean (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ e π, MeasurableSet (B e π)) :
    (↑(∑ s : PackSample Γ z I d n, packWeight Γ z s * (packBinCount Γ z wire x a tile B s : ℚ)) : ℝ) =
      ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
        ∑ e ∈ wire, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (B e π) := by
  push_cast
  simp only [packBinCount, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h := pack_single_address_mean Γ z (x e) (a e) tile (B e) (hB e)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases ha : shiftedAddress s.2.2 (a e s.1 s.2.1) = tile <;>
      by_cases he : productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1 <;> simp [ha,he]
  · simp only [Finset.mul_sum]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenBundleCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Bundle

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {S : Finset N.Edge} {w : ℕ}

/-- Width in each matched direction is the common terminal width. -/
theorem axisWidth (b : Bundle N S w) (d : Fin D) :
    (∑ e : {e : ↥S // b.axis e = d}, N.width e.val.val) = w := by
  simpa using Fintype.card_congr (b.order d)

/-- Matched bit width, with one copy per old cable. -/
theorem totalWidth (b : Bundle N S w) : (∑ e : ↥S, N.width e.val) = D * w := by
  rw [← Fintype.sum_fiberwise b.axis (fun e : ↥S => N.width e.val)]
  simp [b.axisWidth]

/-- Width delivered to the replacement, counting both endpoint hooks. -/
theorem hookWidth (b : Bundle N S w) :
    (∑ p : N.CutPorts S, (N.cutWidths S p : ℝ)) = 2 * (D : ℝ) * w := by
  rw [Fintype.sum_sum_type]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  change (∑ e : ↥S, (N.width e.val : ℝ)) + (∑ e : ↥S, (N.width e.val : ℝ)) = _
  linarith only [h]

/-- For equal-length old segments the matched length is exactly half the
segment length times the sum of the widths of the individual endpoint hooks. -/
theorem selectedLength_eq {H : Type*} [PseudoMetricSpace H] (b : Bundle N S w) (place : N.Site → H) (s : ℝ)
    (hlen : ∀ e : ↥S, dist (place (N.src e.val)) (place (N.dst e.val)) = 2*s) :
    selectedLength N place S = s * ∑ p : N.CutPorts S, (N.cutWidths S p : ℝ) := by
  unfold selectedLength
  simp_rw [hlen]
  rw [← Finset.sum_mul, b.hookWidth]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  rw [h]; ring

variable {I : Type*} [Fintype I]

end Shortening.Bundle

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressPartition
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

namespace AddressPartition

variable (t : AddressPartition N A)

/-- The joint wire tensor is exactly the product of the wire equalities at the seeds. -/
theorem equality_product {R : Type*} [CommSemiring R] (s : Ports (N.cutWidths t.selected)) :
    N.cutEquality t.selected s = ∏ a, (N.cutEquality (t.part a) (t.inputs s a) : R) := by
  unfold Network.cutEquality
  rw [Fintype.prod_boole]
  have he : ((fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)) ↔
      ∀ a, (fun e : ↥(t.part a) => t.inputs s a (.inl e)) = fun e => t.inputs s a (.inr e) := by
    constructor
    · intro h a; funext e; exact congrFun h (t.includeEdge a e)
    · intro h; funext e
      obtain ⟨⟨a,u⟩, rfl⟩ := t.edgeIndex.surjective e
      exact congrFun (h a) u
  by_cases h : (fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

variable {R : Type*} [CommSemiring R]

/-- Actual independent assignments at each seed factor the tensor of their parallel union. -/
theorem parallel_value (table : ∀ a, (G a).Tables R) (s : Ports (N.cutWidths t.selected)) :
    (t.parallel G).value (t.parallelTables G table) s =
      ∏ a, (G a).value (table a) (t.inputs s a) := by
  let e : (t.parallel G).Assignment ≃ ∀ a, (G a).Assignment :=
    Equiv.piCurry fun a (c : (G a).Edge) => Fin ((G a).width c) → Bool
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro z
  refine (Fintype.prod_sigma (fun v : Σ a, (G a).Site =>
    (t.parallel G).read (t.parallelTables G table) z s v)).trans ?_
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (table a v _)
  funext q
  rcases q with ⟨q | q, h⟩ <;> rfl

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressReplacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

omit [Fintype A] in
/-- Counts in an attained histogram sum to the number of matched blocks. -/
theorem profileCounts_total (q : ProfileCounts e j) (a : A) :
    ∑ u, (q a).val u = j a := by
  obtain ⟨word, _, hw⟩ := Finset.mem_image.mp (q a).property
  rw [← hw]
  simpa using (Profile.cableWidth word rfl (fun _ => 1)).symm

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Product of all physical seed networks realizes the joint wire equality
when summed over all public profile tuples. -/
theorem sum_seedNetworks (first : Fin D × Bool) (s : Ports (p.layout.cutWidths t.selected)) :
    p.layout.cutEquality t.selected s = ∑ q : ProfileCounts e j,
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)) s := by
  rw [t.equality_product]
  simp only [AddressPartition.parallel_value]
  let H := fun a => Finset.univ.image (@Profile.histogram e.count (j a))
  let val := fun a (q : ↥(H a)) =>
    (e.profile (j a) q.val).value (e.profileTables (j a) q.val first) ((b a).gather (t.inputs s a))
  have hsum (a : A) : p.layout.cutEquality (t.part a) (t.inputs s a) = ∑ q : ↥(H a), val a q := by
    rw [(b a).cutEquality_gather]
    exact (e.profile_sum (j a) first _).symm.trans (Finset.sum_coe_sort (H a) _).symm
  simp_rw [hsum, Fintype.prod_sum]
  rfl

/-- The pointwise pack identity, summed over the public count tuples themselves. -/
theorem sum_seedOutputs (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : ProfileCounts e j, (seedOutput e j t b first q).tensor x :=
  p.layout.value_replace t.selected p.table _ _ (sum_seedNetworks e j t b first) x

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A] {H : Type*} [PseudoMetricSpace H] (t : AddressPartition N A)
variable (place : N.Site → H)
variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
variable (sites : ∀ a, (G a).Site → H)

/-- The selected old length is the sum over seeds. -/
theorem AddressPartition.selectedLength_sum :
    selectedLength N place t.selected = ∑ a, selectedLength N place (t.part a) := by
  let f := fun c : ↥t.selected => (N.width c.val : ℝ) * dist (place (N.src c.val)) (place (N.dst c.val))
  exact (t.edgeIndex.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- Internal charged cost of the joint profile is the sum over seed gadgets. -/
theorem AddressPartition.placedCost_parallel :
    placedCost (t.parallel G) (t.parallelSites G sites) = ∑ a, placedCost (G a) (sites a) :=
  Fintype.sum_sigma _

/-- Each endpoint hook belongs to the unique seed that selected its interval. -/
theorem AddressPartition.hookCost_parallel :
    hookCost (t.parallel G) (t.parallelSites G sites) (oldEndpoint N t.selected place) =
      ∑ a, hookCost (G a) (sites a) (oldEndpoint N (t.part a) place) := by
  let f := fun q : N.CutPorts t.selected => (N.cutWidths t.selected q : ℝ) *
    dist (oldEndpoint N t.selected place q) (t.parallelSites G sites ((t.parallel G).attach q))
  refine (t.portIndex.sum_comp f).symm.trans ((Fintype.sum_sigma _).trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  change f (t.includePort a q) = _
  dsimp only [f]
  rw [t.attach_include G a q]
  cases q <;> rfl

/-- One profile's actual charged output: it loses all matched old wires and
pays for all hooks and profile interiors. -/
theorem AddressPartition.chargedLength_parallel (charged : N.Edge → Bool)
    (hc : ∀ a c, c ∈ t.part a → charged c = true) :
    chargedLength ((N.cut t.selected).sew (t.parallel G))
        (Sum.elim place (t.parallelSites G sites)) (profileCharges N t.selected _ charged) =
      chargedLength N place charged - (∑ a, selectedLength N place (t.part a)) +
        ∑ a, (placedCost (G a) (sites a) + hookCost (G a) (sites a) (oldEndpoint N (t.part a) place)) := by
  have hall (c : N.Edge) (hc' : c ∈ t.selected) : charged c = true := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hc'
    exact hc a c ha
  rw [chargedLength_replace N place charged t.selected hall, t.selectedLength_sum place,
    t.placedCost_parallel, t.hookCost_parallel, Finset.sum_add_distrib]

variable {I : Type*} [Fintype I]

variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : A → ℕ)
variable (p : Pack D P bits K) (u : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (u.part a) (j a * m))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

attribute [local instance] cableOrder

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Total matched width is precisely the pooled-bit count used in (6.3). -/
theorem pooledBits_eq (a : A) :
    Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) = D * common N bin perm m a := by
  simp [Epoch.pooledBits, common, blocks, Nat.mul_comm]

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsBundles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Charged length selected by all seeds equals the sum of their matched bit counts times lengths. -/
theorem selectedLength_eq [Fintype A] {H : Type*} [PseudoMetricSpace H]
    (place : N.Site → H) (length : A → ℝ)
    (hℓ : ∀ e c, bin e = some c → dist (place (N.src e)) (place (N.dst e)) = length c)
    (hperm : ∀ d a, length (perm d a) = length a) :
    Epoch.selectedLength (layout N bin perm m) place (partition N bin perm m).selected =
      ∑ a, length a * Epoch.pooledBits m (fun d : Fin D => count N bin (perm d a)) := by
  let t := partition N bin perm m
  let L := layout N bin perm m
  let weight := fun e : ↥t.selected =>
    (L.width e.val : ℝ) * dist (place (L.src e.val)) (place (L.dst e.val))
  change (∑ e : ↥t.selected, weight e) = _
  rw [← t.edgeIndex.sum_comp weight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  have hdist (e : ↥(t.part a)) :
      dist (place (L.src e.val)) (place (L.dst e.val)) = length a :=
    (hℓ _ _ (bin_selected N bin perm m e)).trans (hperm _ _)
  change (∑ e : ↥(t.part a), (L.width e.val : ℝ) *
    dist (place (L.src e.val)) (place (L.dst e.val))) = _
  simp_rw [hdist]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pooledBits_eq]
  rw [(bundle N bin perm m (fun _ => true) a).totalWidth]
  exact mul_comm _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineDecodeMatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Each bit contributes at most an input node, a negation, and a conjunction. -/
theorem size_matchAt (n j : ℕ) (word : Word) :
    (matchAt n j word).size ≤ 3 * word.length + 1 := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.size]
  | cons b word ih =>
    specialize ih (j + 1)
    by_cases hj : j < n
    · cases b <;> simp [matchAt, hj, literal, Expr.size] <;> omega
    · simp [matchAt, hj, Expr.size]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.MachineCircuit
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

open Turing StatementCircuit BoundedExecution
open scoped BigOperators

variable {K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype Λ] [DecidableEq Λ]
variable [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

omit [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem absorbing_live (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ)
    (label : Λ) (live : cfg.l = some label) :
    absorbingNext (TM2.step program) cfg = TM2.stepAux (program label) cfg.var cfg.stk := by
  cases cfg with
  | mk l v tapes =>
    change l = some label at live
    subst l
    rfl

omit [Fintype Λ] [DecidableEq Λ] [Fintype σ] [DecidableEq σ]
  [∀ stack, Fintype (Γ stack)] [∀ stack, DecidableEq (Γ stack)] in
theorem absorbing_halted (program : Λ → TM2.Stmt Γ Λ σ) (cfg : TM2.Cfg Γ Λ σ)
    (halted : cfg.l = none) : absorbingNext (TM2.step program) cfg = cfg := by
  apply absorbingNext_of_none
  cases cfg with
  | mk l v tapes =>
    change l = none at halted
    subst l
    rfl

omit [Fintype Λ] in
theorem liveCase_eval (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (cfg : TM2.Cfg Γ Λ σ) (safe : StepSafe S program cfg)
    (bit : ConfigBit Γ Λ σ S) (label : Λ) :
    (liveCase S program bit label).eval (configEncoding S cfg) =
      (decide (cfg.l = some label) &&
        configEncoding S (absorbingNext (TM2.step program) cfg) bit) := by
  by_cases live : cfg.l = some label
  · simp only [liveCase, Expr.eval, Expr.eval_rename, configEncoding, live,
      decide_true, Bool.true_and]
    rw [transitionExpr_eval S (program label) cfg.var cfg.stk (safe label live),
      absorbing_live program cfg label live]
    rfl
  · simp [liveCase, Expr.eval, configEncoding, live]

theorem stickyExpr_eval (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (cfg : TM2.Cfg Γ Λ σ) (safe : StepSafe S program cfg)
    (bit : ConfigBit Γ Λ σ S) :
    (stickyExpr S program bit).eval (configEncoding S cfg) =
      configEncoding S (absorbingNext (TM2.step program) cfg) bit := by
  have hactive :
      (Expr.disjoin (Finset.univ.toList.map (liveCase S program bit))).eval
        (configEncoding S cfg) = true ↔
      ∃ label, cfg.l = some label ∧
        configEncoding S (absorbingNext (TM2.step program) cfg) bit = true := by
    rw [Expr.eval_disjoin_true]
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, ⟨label, _, rfl⟩, he⟩
      rw [liveCase_eval S program cfg safe] at he
      exact ⟨label, by simpa only [Bool.and_eq_true, decide_eq_true_eq] using he⟩
    · rintro ⟨label, hl, hb⟩
      refine ⟨liveCase S program bit label, ?_, ?_⟩
      · exact ⟨label, by simp, rfl⟩
      · rw [liveCase_eval S program cfg safe]
        simp [hl, hb]
  apply bool_ext
  simp only [stickyExpr, Expr.eval, Bool.or_eq_true, Bool.and_eq_true, hactive]
  cases hl : cfg.l with
  | none =>
    rw [absorbing_halted program cfg hl]
    simp [configEncoding, hl]
  | some label => simp [configEncoding, hl]

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ]
  [∀ stack, DecidableEq (Γ stack)] in
theorem statementCost_le_programCost (program : Λ → TM2.Stmt Γ Λ σ) (label : Λ) :
    statementCost (program label) 1 ≤ programCost program := by
  unfold programCost
  exact Finset.single_le_sum (f := fun i : Λ => statementCost (program i) 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ label)

theorem stickyExpr_size_le (S : Nat) (program : Λ → TM2.Stmt Γ Λ σ)
    (bit : ConfigBit Γ Λ σ S) :
    (stickyExpr S program bit).size ≤ expressionCost program := by
  have hc : ∀ e ∈ Finset.univ.toList.map (liveCase S program bit),
      e.size ≤ programCost program + 2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨label, _, rfl⟩
    have h := (transitionExpr_size_le S (program label) bit).trans
      (statementCost_le_programCost program label)
    simp only [liveCase, Expr.size, Expr.size_rename]
    omega
  have hd := Expr.size_disjoin_le
    (Finset.univ.toList.map (liveCase S program bit)) (programCost program + 2) hc
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at hd
  simp only [Nat.add_assoc] at hd
  rw [show (2 : Nat) + 1 = 3 by decide] at hd
  simp only [stickyExpr, Expr.size, expressionCost]
  omega

end BinPackingGames.Foundations.Complexity.CookLevin.MachineCircuit

end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochFrameTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane
open scoped ComplexConjugate

private theorem disk_den_ne (z : UpperHalfPlane) : (z : ℂ) + Complex.I ≠ 0 := by
  intro hz
  have h := congrArg Complex.im hz
  simp at h
  linarith only [h,z.im_pos]

private theorem disk_injective : Function.Injective diskCoord := by
  intro x y he
  unfold diskCoord at he
  have h := (div_eq_div_iff (disk_den_ne x) (disk_den_ne y)).mp he
  apply UpperHalfPlane.ext
  have h' : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by linear_combination h
  exact sub_eq_zero.mp (mul_eq_zero.mp h' |>.resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private theorem disk_tangentChart (v : ℂ) :
    diskCoord (tangentChart v) = -Complex.I * v / ((timeCoord v : ℂ) + 1) := by
  let t := timeCoord v
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : (t : ℂ)+1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have htsq : t^2 = 1+v.re^2+v.im^2 := Real.sq_sqrt (by positivity)
  have hd : t-v.im ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at htsq
    nlinarith only [htsq,sq_nonneg v.re]
  unfold diskCoord
  apply (div_eq_div_iff (disk_den_ne _) ht1).mpr
  change ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ) - Complex.I) * (t+1) =
    -Complex.I * v * ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ)+Complex.I)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp <;>
    nlinarith only [htsq]

private theorem disk_spin (w : Circle) (z : UpperHalfPlane) :
    diskCoord (spin w • z) = (w : ℂ)^2 * diskCoord z := by
  let a : ℂ := ((w : ℂ).re : ℝ)
  let b : ℂ := ((w : ℂ).im : ℝ)
  let n := a*(z : ℂ)+b
  let d := -b*(z : ℂ)+a
  have hden : d ≠ 0 := by
    have h := denom_ne_zero (spin w) z
    change ((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hsm : ((spin w • z : UpperHalfPlane) : ℂ) = n/d := by
    rw [coe_specialLinearGroup_apply]
    change (((w : ℂ).re : ℂ) * (z : ℂ) + ((w : ℂ).im : ℂ)) /
      (((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ)) = _
    rw [Complex.ofReal_neg]
  have hplus : n+Complex.I*d = conj (w : ℂ) * ((z:ℂ)+Complex.I) := by
    have hw : conj (w : ℂ) = a-Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hminus : n-Complex.I*d = (w:ℂ)*((z:ℂ)-Complex.I) := by
    have hw : (w : ℂ) = a+Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hunit : (w:ℂ) * conj (w:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; norm_num
  unfold diskCoord
  rw [hsm, div_sub' hden, mul_comm d Complex.I, div_add' n Complex.I d hden, div_div_div_cancel_right₀ hden, hplus,hminus]
  have hn : conj (w:ℂ) ≠ 0 := by intro he; simp [he] at hunit
  rw [mul_div_mul_comm]
  congr 1
  apply (div_eq_iff hn).mpr
  linear_combination -(w:ℂ) * hunit

private theorem timeCoord_eq_norm (v : ℂ) : timeCoord v = Real.sqrt (1+‖v‖^2) := by
  simp only [timeCoord,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  ring

/-- The spin coordinate acts by its square on the whole unit-speed geodesic. -/
theorem spin_tangentLine (w : Circle) (u : ℂ) (t : ℝ) :
    spin w • tangentLine u t = tangentLine ((w:ℂ)^2 * u) t := by
  apply disk_injective
  rw [disk_spin, tangentLine, tangentLine,disk_tangentChart,disk_tangentChart]
  have hv : Real.sinh t • ((w:ℂ)^2 * u) = (w:ℂ)^2 * (Real.sinh t • u) := by
    rw [Complex.real_smul,Complex.real_smul]; ring
  rw [hv,timeCoord_eq_norm,timeCoord_eq_norm,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  ring

/-- The standard frame section gives exactly the affine center shift of the
hyperboloid chart. -/
theorem section_smul_eq_shiftFactor (c z : UpperHalfPlane) : c.toSL2R • z = shiftFactor c z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hn : (Real.sqrt c.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr c.im_pos).ne'
  rw [shiftFactor, coe_vadd, coe_pos_real_smul, Complex.real_smul]
  change (((Real.sqrt c.im : ℝ) : ℂ)*(z : ℂ) + ((c.re / Real.sqrt c.im : ℝ) : ℂ)) /
    (((0:ℝ) : ℂ)*(z : ℂ) + ((1 / Real.sqrt c.im : ℝ) : ℂ)) = _
  rw [Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  have hsq : (Real.sqrt c.im : ℂ)^2 = (c.im : ℂ) := by exact_mod_cast Real.sq_sqrt c.im_pos.le
  linear_combination (z : ℂ) * hsq

/-- Applying a whole-network motion to a framed geodesic translates its
center and rotates its tangent direction by the same physical fiber action
that appears in the Haar angle law. -/
theorem frame_smul_tangentLine (g : SL) (u : ℂ) (t : ℝ) :
    g • tangentLine u t = shiftFactor (g • I) (tangentLine (((spinCoordinate g : Circle) : ℂ)^2*u) t) := by
  calc
    _ = ((g • I).toSL2R * spin (spinCoordinate g)) • tangentLine u t := by rw [section_mul_spinCoordinate]
    _ = _ := by rw [mul_smul, spin_tangentLine, section_smul_eq_shiftFactor]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameDisintegration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory UpperHalfPlane Hecke Set
open scoped ENNReal Pointwise

attribute [local instance] angular_isHaar

/-- The quotient measure is the image of independent position and circle samples, using
the actual tile representatives and the actual quaternion lattice. -/
theorem quotient_frame_disintegration (l : ℕ) :
    tileHaar (frameGroup (l+1)) (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume)
      (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map (coset (frameGroup (l+1)) ∘ frameCoordinates.symm) := by
  have hq : Measurable (coset (frameGroup (l+1))) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup (l+1)))
  rw [tileHaar, frameVolume_disintegration, Measure.map_map hq frameCoordinates.symm.continuous.measurable]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochProfileWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A]

omit [Fintype A] in
/-- Hook widths and actual profile-internal widths at one seed are at most the
matched block count times the fixed width bound. -/
theorem seed_width_le (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
    (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
    (q : ProfileCounts e j) (a : A) :
    (∑ k, p.layout.cutWidths (t.part a) k) +
      (∑ x, (seedNetwork e j t b q a).width x) ≤ profileWidthBound e * j a := by
  have hhook : (∑ k, p.layout.cutWidths (t.part a) k) = 2 * D * (j a*m) := by
    exact_mod_cast (b a).hookWidth
  have hsum := profileCounts_total e j q a
  have terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
    rcases port with ⟨i,v⟩; cases v <;> simp [antipodalPosition]
  have hnet := Profile.totalWidth e.net antipodalPosition terminal_ball (j a) (q a).val hsum
  have hfactor (i : Fin e.count) : (q a).val i ≤ j a :=
    (single_le_sum (f := (q a).val) (fun k _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  have hbound : (∑ i, (q a).val i * ∑ x, (e.net i).width x) ≤
      j a * (∑ i, ∑ x, (e.net i).width x) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hfactor i)
  change _ + (∑ x, (Profile.network e.net antipodalPosition terminal_ball (j a) (q a).val).width x) ≤ _
  rw [hhook,hnet]
  unfold profileWidthBound
  linarith only [hbound]

omit [Fintype A] in
private theorem testedWidth_near {E : Type*} [Fintype E] (width : E → ℕ) (active : E → Prop)
    (addr : E → A) (near : Finset A) :
    testedWidth width (fun e => active e ∧ addr e ∈ near) =
      ∑ a ∈ near, addressWidth width active addr a := by
  unfold addressWidth testedWidth
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : active e <;> simp [he]

variable (e : PaidIdentity K D m) (j : A → ℕ) {p : Pack D P bits K}
  (t : AddressPartition p.layout A) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
  (q : ProfileCounts e j)

/-- Each old retained cable and each new charged hook or profile edge is
charged to a nearby donor address. In particular a single occupied bin with
a large bundle is counted at its full width. -/
theorem sewnProfile_width_le
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → A) (donor : Equiv.Perm A)
    (near : Finset A) (post : (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ x : {x : p.layout.Edge // x ∉ t.selected}, post (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near)
    (hhook : ∀ a k, post (.inl (t.includePort a k)) → donor a ∈ near)
    (hnew : ∀ a x, post (.inr (.inr ⟨a,x⟩)) → donor a ∈ near)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a)) :
    testedWidth (sewnProfile e j t b q).width post ≤
      (1 + profileWidthBound e) * ∑ a ∈ near, addressWidth p.layout.width active addr a := by
  classical
  let count := addressWidth p.layout.width active addr
  let nets := seedNetwork e j t b q
  let keep (x : {x : p.layout.Edge // x ∉ t.selected}) :=
    if post (.inr (.inl x)) then p.layout.width x.val else 0
  let hook (k : p.layout.CutPorts t.selected) :=
    if post (.inl k) then p.layout.cutWidths t.selected k else 0
  let new (a : A) (x : (nets a).Edge) :=
    if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0
  have hdecomp : testedWidth (sewnProfile e j t b q).width post =
      (∑ x, keep x) + ∑ a, ((∑ k, hook (t.includePort a k)) + ∑ x, new a x) := by
    change (∑ x : p.layout.CutPorts t.selected ⊕
      ({x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge)),
      if post x then (sewnProfile e j t b q).width x else 0) = _
    rw [Fintype.sum_sum_type]
    change (∑ k, hook k) + (∑ x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge),
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0) = _
    rw [Fintype.sum_sum_type (fun x : {x : p.layout.Edge // x ∉ t.selected} ⊕ (Σ a, (nets a).Edge) =>
      if post (.inr x) then (sewnProfile e j t b q).width (.inr x) else 0)]
    change (∑ k, hook k) + ((∑ x, keep x) + ∑ x : Σ a, (nets a).Edge, new x.1 x.2) = _
    rw [← Equiv.sum_comp t.portIndex hook, Fintype.sum_sigma, Fintype.sum_sigma, sum_add_distrib]
    change (∑ a, ∑ k, hook (t.includePort a k)) + ((∑ x, keep x) + ∑ a, ∑ x, new a x) = _
    omega
  have hkeep : (∑ x, keep x) ≤ ∑ a ∈ near, count a := by
    let f (x : p.layout.Edge) := if active x ∧ addr x ∈ near then p.layout.width x else 0
    have hp (x : {x : p.layout.Edge // x ∉ t.selected}) : keep x ≤ f x.val := by
      dsimp [keep, f]
      by_cases h : post (.inr (.inl x))
      · simp [h,hretain x h]
      · simp [h]
    calc
      _ ≤ ∑ x : {x : p.layout.Edge // x ∉ t.selected}, f x.val := sum_le_sum fun x _ => hp x
      _ ≤ ∑ x, f x := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ t.selected) f]
        exact Nat.le_add_right _ _
      _ = ∑ a ∈ near, count a := by
        rw [← testedWidth_near p.layout.width active addr near]
        apply sum_congr rfl
        intro x _
        by_cases hx : active x ∧ addr x ∈ near <;> simp [f,hx]
  have hparts (a : A) :
      (∑ k, hook (t.includePort a k)) + (∑ x, new a x) ≤
        if donor a ∈ near then profileWidthBound e * count (donor a) else 0 := by
    by_cases hn : donor a ∈ near
    · rw [ite_eq_left hn]
      apply le_trans _ (le_trans (seed_width_le e j t b q a) (Nat.mul_le_mul_left _ (hwidth a)))
      apply Nat.add_le_add
      · apply sum_le_sum
        intro k _
        have hk : p.layout.cutWidths t.selected (t.includePort a k) = p.layout.cutWidths (t.part a) k :=
          by cases k <;> rfl
        dsimp only [hook]
        rw [hk]
        split_ifs <;> omega
      · apply sum_le_sum
        intro x _
        change (if post (.inr (.inr ⟨a,x⟩)) then (nets a).width x else 0) ≤ (nets a).width x
        split_ifs <;> omega
    · have hh (k) : ¬post (.inl (t.includePort a k)) := fun h => hn (hhook a k h)
      have hN (x : (nets a).Edge) : ¬post (.inr (.inr ⟨a,x⟩)) := fun h => hn (hnew a x h)
      simp [hn,hook,new,hh,hN]
  have hsum := sum_le_sum (s := univ) fun a _ => hparts a
  have hdonor : (∑ a, if donor a ∈ near then profileWidthBound e * count (donor a) else 0) =
      profileWidthBound e * ∑ a ∈ near, count a := by
    rw [Equiv.sum_comp donor (fun a => if a ∈ near then profileWidthBound e * count a else 0)]
    rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, mul_sum]
  rw [hdecomp, add_mul, one_mul]
  exact Nat.add_le_add hkeep (hsum.trans_eq hdonor)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochLocalRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

private theorem aggregate_testedWidth {E : Type*} [Fintype E] (weight : E → ℕ) (addr : E → T) (near : Finset T) :
      testedWidth weight (fun x => addr x ∈ near) = ∑ o ∈ near, testedWidth weight (fun x => addr x = o) := by
  classical
  unfold testedWidth
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Cost on any set of input tiles is the sum of the separate tile costs,
including all retained boxes and both physical cable ends. -/
theorem localRecords_near (N : Network D P bits) (expanded : Bool) (prior payload : N.Site → ℕ)
    (tile : N.Site → T) (near : Finset T) :
    localRecords N expanded prior payload (fun v => tile v ∈ near) =
      ∑ o ∈ near, localRecords N expanded prior payload (fun v => tile v = o) := by
  classical
  simp only [localRecords, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aggregate_testedWidth _ tile near) (aggregate_testedWidth _ (fun e => tile (N.src e)) near))
    (aggregate_testedWidth _ (fun e => tile (N.dst e)) near))
    (aggregate_testedWidth _ (fun i => tile (N.attach i)) near)

/-- Passing from a parent cable to its `J` ordered bands charges its widths
exactly once, even when the table materializes records for empty bands. -/
theorem bands_localRecords {J : Type} [Fintype J] [Nonempty J] (N : Network D P bits)
    (label : ∀ e : N.Edge, Fin (N.width e) → J) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.bands label) expanded prior payload test ≤
      Fintype.card J * localRecords N expanded prior payload test := by
  classical
  let C := Fintype.card J
  have hC : 1 ≤ C := Fintype.card_pos
  have he (get : N.Edge → N.Site) :
      (∑ eb : N.Edge × J, if test (get eb.1) then recordCost expanded ((N.bands label).width eb) else 0) ≤
        C * testedWidth (fun e => recordCost expanded (N.width e)) (fun e => test (get e)) := by
    rw [Fintype.sum_prod_type, testedWidth, mul_sum]
    apply sum_le_sum
    intro e _
    by_cases ht : test (get e)
    · simp only [ht,ite_true]
      cases expanded with
      | false => simp [recordCost,C]
      | true =>
        simp only [recordCost, ite_true, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_one, N.sum_bands_width label e, mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hC) C
    · simp [ht]
  let boxes := testedWidth (fun v => boxCost expanded (prior v) (payload v)) test
  let ports := testedWidth (fun i => recordCost expanded (bits i)) (fun i => test (N.attach i))
  have hbox := Nat.le_mul_of_pos_left boxes hC
  have hport := Nat.le_mul_of_pos_left ports hC
  have hs := he N.src
  have hd := he N.dst
  change boxes + _ + _ + ports ≤ C * (boxes + _ + _ + ports)
  simp only [mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbox hs) hd) hport

/-- Uniform bound on expanded individual bank uses at one seed. -/
theorem sum_bankUses_le {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (j : ℕ) (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    ∑ v, bankUses e j q v ≤ j * ∑ i, Fintype.card (e.net i).Site := by
  change (∑ v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)), bankUses e j q v) ≤ _
  rw [Fintype.sum_sum_type (fun v : Unit ⊕ ((Fin D × Bool) ⊕ (Σ i, (e.net i).Site)) => bankUses e j q v),
    Fintype.sum_sum_type (fun v : (Fin D × Bool) ⊕ (Σ i, (e.net i).Site) =>
    bankUses e j q (.inr v)), Fintype.sum_sigma]
  simp only [bankUses, sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  exact sum_le_sum fun i _ => (Nat.mul_le_mul_left _ ((single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hq)).trans_eq (Nat.mul_comm _ _)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressQuotient
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- A nonexpanding projection does not increase interior wire lengths. -/
theorem placedCost_project (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y) :
    placedCost G (π ∘ sites) ≤ placedCost G sites :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hπ _ _) (Nat.cast_nonneg _)

/-- A separate lift of every old endpoint bounds the corresponding hook. -/
theorem hookCost_project [Fintype P] (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (old : P → Q) (lifts : P → HyperbolicHost I) (hl : ∀ i, π (lifts i) = old i) :
    hookCost G (π ∘ sites) old ≤ hookCost G sites lifts := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← hl i]
  exact hπ _ _

variable {m : ℕ} {K : Type*} [Field K] {A : Type} [Fintype A]

/-- All profiles save the same fraction of the matched length in the quotient.
The original segment lengths are measured there. The only lifts needed are
the individual hook endpoints for each seed. -/
theorem quotient_combining_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (t : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
      (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
      (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D)
      (lifts : ∀ a, p.layout.CutPorts (t.part a) → HyperbolicHost I),
      (∀ a x y, dist (π a x) (π a y) ≤ dist x y) →
      (∀ a u, π a (lifts a u) = oldEndpoint p.layout (t.part a) old u) →
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ t.part a → charged c = true) →
      (∀ a (c : ↥(t.part a)), dist (old (p.layout.src c.val)) (old (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a u, dist (lifts a u) ((charts a).atTerminal ((b a).terminal u)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedQuotientLength e j p t b old charged π charts q ≤
        chargedLength p.layout old charged - (ν/2) * ∑ a, selectedLength p.layout old (t.part a) := by
  obtain ⟨ν,hν,budget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h,hh,placeBound⟩ := place_profile_saving (I := I) hν
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p A _ t j b old charged π charts lifts hπ hlift hr hc hlen hnear q
  let nets := seedNetwork e j t b q
  let up := fun a v => (charts a).atSite ((nets a).position v)
  let down := fun a => π a ∘ up a
  have hlocal (a : A) :
      placedCost (nets a) (down a) + hookCost (nets a) (down a) (oldEndpoint p.layout (t.part a) old) ≤
        (1-ν/2) * selectedLength p.layout old (t.part a) := by
    refine (add_le_add (placedCost_project _ _ (π a) (hπ a))
      (hookCost_project _ _ (π a) (hπ a) _ _ (hlift a))).trans ?_
    have hcost : (nets a).cost ≤ (1-ν) * ∑ u : p.layout.CutPorts (t.part a),
        (p.layout.cutWidths (t.part a) u : ℝ) := by
      rw [(b a).hookWidth, Nat.cast_mul]
      change (e.profile (j a) (q a).val).cost ≤ _
      convert budget (j a) (q a).val (profileCounts_total e j q a) using 1
      ring
    have hnear' (u : p.layout.CutPorts (t.part a)) : dist (lifts a u)
        (shiftTo (charts a).center (productLine ((charts a).axes ((nets a).position ((nets a).attach u)))
          (charts a).radius)) ≤ ν/4*(charts a).radius := by
      have hpos : (nets a).position ((nets a).attach u) = antipodalPosition ((b a).terminal u) :=
        e.profile_placedAt (j a) (q a).val ((b a).terminal u)
      rw [hpos]
      exact hnear a u
    have hx := placeBound (charts a).radius (hr a) (nets a) (charts a).axes (charts a).center
      (lifts a) hcost hnear'
    let V := ∑ u : p.layout.CutPorts (t.part a), (p.layout.cutWidths (t.part a) u : ℝ)
    have hraw : placedCost (nets a) (up a) + hookCost (nets a) (up a) (lifts a) ≤
        (1-ν/2) * (charts a).radius * V := hx
    rw [(b a).selectedLength_eq old (charts a).radius (hlen a)]
    exact hraw.trans_eq (mul_assoc _ _ _)
  change chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets down)) (profileCharges p.layout t.selected _ charged) ≤ _
  apply (t.chargedLength_parallel old nets down charged hc).le.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum]

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCombiningStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool)

/-- Subdivision and all profile insertions together preserve the full pack tensor. -/
theorem exact_sum (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : Counts e p bin perm, (output e p bin perm positive first q).tensor x := by
  refine (p.layout.value_bands (label p.layout bin perm m) p.table x).symm.trans ?_
  exact sum_seedOutputs e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) first x

variable (I : Type*) [Fintype I] (Q : Type*) [PseudoMetricSpace Q]

variable {I Q}

/-- Every actual output at a combining step obeys the first inequality of
(6.3). The matched-length saving, pool rounding, preservation of all tensors,
and quotient projection have all been accounted for on the concrete networks.
The two motion hypotheses are the mean coverage and the deviation in (6.2). -/
theorem normalized_length (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {T B : Type} [Fintype T] [Fintype B]
      (bin : p.layout.Edge → Option (T × B)) (perm : Fin D → Equiv.Perm (T × B))
      (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q),
      g.fits p bin perm positive h ν → ∀ copies : ℝ, 0 < copies →
      ∀ (mean : T × B → ℝ) (err : ℝ),
      (g.input p bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
      Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun a => (count p.layout bin a : ℝ) / copies - mean a)) ≤ err →
      ∀ q : Counts e p bin perm, g.result e p bin perm positive q / copies ≤
        (1 - (ν/2)/2) * (g.input p bin perm / copies) +
        (ν/2) * ((D : ℝ) * ((2*h) * (Real.sqrt (Fintype.card B) * err))) +
        (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / copies) := by
  obtain ⟨ν,hν,h,hh,hsave⟩ := quotient_combining_saving (I := I) e
    (Nat.pos_of_ne_zero (NeZero.ne D)) hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p T B _ _ bin perm positive g fits copies hk mean err hmean hdev q
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let l := fun a : T × B => 2*(g.chart a).radius
  have hl (a : T × B) : 0 ≤ l a ∧ l a ≤ 2*h :=
    ⟨mul_nonneg (by norm_num) (fits.1 a).1, mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)⟩
  have hinv (i : Fin D) (a) : l (perm i a) = l a := by dsimp [l]; rw [g.invariant i a]
  have charged (a) (c) (hc : c ∈ t.part a) : (bin c.1).isSome = true := by
    have he := bin_selected p.layout bin perm m (a := a) ⟨c,hc⟩
    rw [he]; rfl
  have lengths (a) (c : ↥(t.part a)) : dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1)) =
      2*(g.chart a).radius := (g.bin_length _ _ (bin_selected p.layout bin perm m c)).trans (hinv _ _)
  have raw := hsave (pieces (m := m) p bin perm) t _ b g.old (fun c => (bin c.1).isSome)
    g.project g.chart g.lift g.nonexpanding g.projects fits.1 charged lengths fits.2 q
  have hsel := (t.selectedLength_sum g.old).symm.trans
    (SeedIntervals.selectedLength_eq p.layout bin perm m g.old l g.bin_length hinv)
  have hraw : g.result e p bin perm positive q ≤ g.input p bin perm - (ν/2) *
      (∑ a, l a * pooledBits m (fun d => count p.layout bin (perm d a))) := by
    exact raw.trans_eq (congrArg₂ (fun x y : ℝ => x - (ν/2)*y)
      (p.layout.chargedLength_bands (label p.layout bin perm m) g.old (fun c => (bin c).isSome)) hsel)
  have hdiv := div_le_div_of_nonneg_right hraw hk.le
  rw [sub_div, mul_div_assoc] at hdiv
  simpa only [Fintype.card_fin] using normalized_length_saving perm l hl (by positivity) hinv
    (count p.layout bin) mean hk (show 0 ≤ ν/2 by positivity) hm hmean hdev hdiv

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

set_option maxHeartbeats 1000000 in
/-- Re-presenting a pack in stable row order leaves its full tensor unchanged. -/
theorem value_layout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (layout N rows dummy).value (tables N rows dummy T) x = N.value T x := by
  let _ : DecidableEq (layout N rows dummy).Edge := Classical.decEq _
  unfold Network.value
  refine @Fintype.sum_equiv (layout N rows dummy).Assignment N.Assignment R _ _ _
    (assignmentEquiv N rows dummy) (fun a => ∏ v, (layout N rows dummy).read (tables N rows dummy T) a x v)
    (fun a => ∏ v, N.read T a x v) ?_
  exact fun _ => rfl

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Reordering the real cable records preserves the tensor on every exterior input. -/
theorem value_denseLayout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (denseLayout N rows).value (tables N (denseRank N rows).toEmbedding
      (fun i => N.src ((denseRank N rows).symm i)) T) x = N.value T x :=
  value_layout N _ _ T x

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSewnConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Finset
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {T B : Type} [Fintype T] [Fintype B]

/-- The second estimate in (6.3) with the left-hand side computed from
the eligible physical edges of the concrete simultaneous profile replacement.
Eligibility can select precisely the positive-length charged segments whose
midpoint lies in the given output tile. -/
theorem sewnProfile_concentration (e : PaidIdentity K D m) (j : T × B → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout (T × B))
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)
    (active : p.layout.Edge → Prop) (addr : p.layout.Edge → T × B) (donor : Equiv.Perm (T × B))
    (near : T → Finset (T × B)) (post : T → (sewnProfile e j t b q).Edge → Prop)
    (hretain : ∀ o (x : {x : p.layout.Edge // x ∉ t.selected}), post o (.inr (.inl x)) →
      active x.val ∧ addr x.val ∈ near o)
    (hhook : ∀ o a k, post o (.inl (t.includePort a k)) → donor a ∈ near o)
    (hnew : ∀ o a x, post o (.inr (.inr ⟨a,x⟩)) → donor a ∈ near o)
    (hwidth : ∀ a, j a ≤ addressWidth p.layout.width active addr (donor a))
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (g : T × B → ℝ) {k W err : ℝ} (hk : 0 < k)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt
      (binEnergy fun a => addressWidth p.layout.width active addr a / k - g a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (sewnProfile e j t b q).width (post o) / k)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let G : ℝ := (1 + profileWidthBound e : ℕ)
  let s (a : T × B) : ℝ := addressWidth p.layout.width active addr a / k
  let x (o : T) : ℝ := testedWidth (sewnProfile e j t b q).width (post o) / k
  have hG : 0 < G := by dsimp [G]; positivity
  have hx (o : T) : 0 ≤ x o / G := by dsimp [x]; positivity
  have hload (o : T) : x o / G ≤ ∑ a ∈ near o, s a := by
    have h := sewnProfile_width_le e j t b q active addr donor (near o) (post o)
      (hretain o) (hhook o) (hnew o) hwidth
    have hcast : (testedWidth (sewnProfile e j t b q).width (post o) : ℝ) ≤
        G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ) := by
      dsimp only [G]
      exact_mod_cast h
    rw [div_le_iff₀ hG]
    dsimp only [x,s]
    rw [← Finset.sum_div]
    calc
      _ ≤ (G * ∑ a ∈ near o, (addressWidth p.layout.width active addr a : ℝ)) / k :=
        div_le_div_of_nonneg_right hcast hk.le
      _ = _ := by ring
  have h := normalized_concentration near s g (fun o => x o / G) fanIn fanOut
    hx hload hIn hOut hmean hdev
  have henergy : binEnergy (fun o => x o / G) = binEnergy x / G^2 := by
    simp only [binEnergy, div_pow, Finset.sum_div]
  have hsqrt : Real.sqrt (binEnergy (fun o => x o / G)) = Real.sqrt (binEnergy x) / G := by
    rw [henergy,Real.sqrt_div (show 0 ≤ binEnergy x from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hG.le]
  rw [hsqrt, ← mul_div_assoc, div_le_iff₀ hG] at h
  change Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x) ≤ G * _ * _
  calc
    _ ≤ (Real.sqrt ((fanIn : ℝ) * fanOut) * (W+err)) * G := h
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCombiningConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- The widths of all active interval bands at a bin sum to its original population. -/
theorem bandAddressWidth (addr : p.layout.Edge → A)
    (haddr : ∀ c a, bin c = some a → addr c = a) (a : A) :
    addressWidth (layout p.layout bin perm m).width (fun c => (bin c.1).isSome = true)
      (fun c => addr c.1) a = count p.layout bin a := by
  unfold addressWidth testedWidth
  rw [count_eq_sum]
  refine (Fintype.sum_prod_type (fun c : p.layout.Edge × Band D =>
    @ite ℕ ((bin c.1).isSome = true ∧ addr c.1 = a) (Classical.propDecidable _)
      ((layout p.layout bin perm m).width c) 0)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  have he : ((bin c).isSome = true ∧ addr c = a) ↔ bin c = some a := by
    cases hb : bin c with
    | none => simp
    | some a' => simp [haddr c a' hb]
  by_cases hc : bin c = some a
  · simpa [hc, haddr c a hc] using p.layout.sum_bands_width (label p.layout bin perm m) c
  · simp [he, hc]

omit [Field K] [Fintype A] in
/-- The first direction supplies at least one input bit per block whenever
the one-copy width is positive. -/
theorem blocks_le_donor (hm : 0 < m) (a : A) :
    blocks p.layout bin perm m a ≤ count p.layout bin (perm 0 a) := by
  have h := take_le p.layout bin perm m (perm 0 a) 0
  simp only [take, Equiv.symm_apply_apply, common] at h
  exact (Nat.le_mul_of_pos_right _ hm).trans (h.trans (Nat.div_le_self ..))

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

variable {T B : Type} [Fintype T] [Fintype B]

/-- The second line of (6.3) for the concrete sorted-interval output, using
the measured support of retained midpoints, hooks and new profile segments.
All population and donor-width estimates come from the actual pool allocation. -/
theorem normalized_concentration (p : Pack D P bits K) (bin : p.layout.Edge → Option (T × B))
    (perm : Fin D → Equiv.Perm (T × B)) (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (addr : p.layout.Edge → T × B) (haddr : ∀ c a, bin c = some a → addr c = a)
    (near : T → Finset (T × B))
    (hretain : ∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}),
      g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o)
    (hhook : ∀ o a k, g.inTile p bin perm e positive q tile o
      (.inl ((partition p.layout bin perm m).includePort a k)) → perm 0 a ∈ near o)
    (hnew : ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o)
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (Finset.univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (mean : T × B → ℝ) {copies W err : ℝ} (hk : 0 < copies)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy mean) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy fun a => count p.layout bin a / copies - mean a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) / copies)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let n := layout p.layout bin perm m
  let active := fun c : n.Edge => (bin c.1).isSome = true
  let label := fun c : n.Edge => addr c.1
  have hcount (a) : addressWidth (pieces (m := m) p bin perm).layout.width active label a = count p.layout bin a :=
    bandAddressWidth (m := m) p bin perm addr haddr a
  apply sewnProfile_concentration e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q active label
    (perm 0) near (g.inTile p bin perm e positive q tile)
    (fun o c hc => ⟨hc.1, hretain o c hc⟩) hhook hnew _ fanIn fanOut hIn hOut mean hk hmean
  · simpa only [hcount] using hdev
  · intro a; rw [hcount]; exact blocks_le_donor p bin perm hm a

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCanonicalChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Set
open scoped Classical

variable {D : ℕ}

/-- The terminal positions of the actual gadget are the two signed geodesic endpoints. -/
theorem BinChart.terminal_eq {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) (j : Fin D) (neg : Bool) :
    (C.seed b).atTerminal (j,neg) = endpoint (C.center b) (signedFlip j (C.vector b)) s neg := by
  cases neg <;> simp [SeedChart.atTerminal,BinChart.seed,antipodalPosition,endpoint,crossingAxes_axis]

/-- Canonical representatives exist at every sufficiently short scale, with the
Haar-null frontier and invariant masses of the same tests used in the motion law. -/
theorem exists_binChart_subset {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (allowed : Set (HyperbolicHost (Cube D))), allowed ⊆ window →
      ∀ (c₀ : HyperbolicHost (Cube D)) (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D allowed s η,
        (∀ b, C.center b ∈ allowed ∨ C.center b = c₀) ∧
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbins⟩ := canonical_crossing_bins (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin allowed hal c₀ u₀ hu₀
  obtain ⟨n,code,A,ha,hnull,hinv,_,hnear⟩ := hbins s hs pos speed hwin
  let good (b : Fin n) (x : HyperbolicHost (Cube D) × Direction D ℂ) :=
    x.1 ∈ allowed ∧ ‖x.2‖ = 1 ∧ code x = b
  let rep (b : Fin n) := if H : ∃ x, good b x then H.choose else (c₀,u₀)
  have hrs (b : Fin n) (H : ∃ x, good b x) : good b (rep b) := by simpa only [rep,dite_eq_left H] using H.choose_spec
  have hu (b : Fin n) : ‖(rep b).2‖ = 1 := by
    by_cases H : ∃ x, good b x
    · exact (hrs b H).2.1
    · simpa only [rep,dite_eq_right H] using hu₀
  refine ⟨⟨n,code,A,ha,fun b => (rep b).1,fun b => (rep b).2,hu,?_⟩,?_,hnull,hinv⟩
  swap
  · intro b
    by_cases H : ∃ x, good b x
    · exact Or.inl (hrs b H).1
    · exact Or.inr (by simp only [rep,dite_eq_right H])
  intro b j c hc v hv hcode sign
  have hx : code (c,signedFlip j v) = b := by
    apply (A j).injective
    rw [← ha, signedFlip_involutive]
    exact hcode
  have hr := hrs b ⟨(c,signedFlip j v),hc,(signedFlip_orthonormal v hv).1 j,hx⟩
  have hsame : code (c,v) = code ((rep b).1,signedFlip j (rep b).2) := by rw [ha,hr.2.2,hcode]
  have hterminal := hnear c (hal hc) (rep b).1 (hal hr.1) v (signedFlip j (rep b).2) hv.le
    ((signedFlip_orthonormal _ (hu b)).1 j).le hsame (!sign)
  cases sign <;> exact hterminal

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCanonicalPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CanonicalPlacement

open Epoch Crossing SeedIntervals CombiningStep Set
open scoped Classical

variable {D : ℕ} {T S : Type} {window : Set (HyperbolicHost (Cube D))} {η : ℝ}

variable (r : S → ℝ) (C : ∀ s, BinChart D window (r s) η)

/-- A classified segment in the appropriate signed bin can attach both of its terminals. -/
theorem hook_bound (a : Address r C T) (j : Fin D) (y : Segment T S window)
    (hy : address r C y = perm r C j a) (neg : Bool) :
    dist (endpoint y.center y.direction (r y.kind) neg) ((chart r C a).atTerminal (j,neg)) ≤
      η * (chart r C a).radius := by
  rcases a with ⟨t,s,b⟩
  rcases y with ⟨t',s',c,v,hc,hv⟩
  change ((t', ⟨s',(C s').code (c,v)⟩) : Address r C T) = (t,⟨s,(C s).perm j b⟩) at hy
  have hkind := congrArg (fun a : Address r C T => a.2.1) hy
  change s' = s at hkind
  subst s'
  have hcode := Sigma.mk.inj_iff.mp (congrArg Prod.snd hy)
  change dist (endpoint c v (r s) neg) ((C s).seed b |>.atTerminal (j,neg)) ≤ η * r s
  rw [BinChart.terminal_eq]
  exact (C s).close b j c hc v hv (eq_of_heq hcode.2) neg

variable {P : Type*} {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {m : ℕ} [NeZero D]
    (p : Pack D P bits K) (data : p.layout.Edge → Option (Segment T S window))

private theorem selected_data {a : Address r C T}
    (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
    ∃ y, data e.val.1 = some y ∧ address r C y = perm r C (direction e.val.2) a := by
  have h := bin_selected p.layout (bin r C p data) (perm r C) m e
  unfold bin at h
  cases he : data e.val.1 with
  | none => simp [he] at h
  | some y => exact ⟨y,rfl,Option.some.inj (by simpa only [he,Option.map_some] using h)⟩

variable [Fintype T] [Fintype S] (old : p.layout.Site → Q)
    (π : T → HyperbolicHost (Cube D) → Q) (nonexpanding : ∀ t u v, dist (π t u) (π t v) ≤ dist u v)

variable (realized : Realizes r p data old π)

omit [Fintype T] [Fintype S] in
include nonexpanding realized in
/-- Build the physical placement and the fits certificate together, using
the real interval partition and both endpoint slots of each selected edge. -/
theorem exists_placement {h ν : ℝ} (hr : ∀ s, r s ∈ Icc (0:ℝ) h) (hη : η ≤ ν/4) :
    ∃ g : Placement (m := m) p (bin r C p data) (perm r C) (Cube D) Q,
      g.old = old ∧ g.chart = chart r C ∧ g.project = (fun a => π a.1) ∧
      g.fits p (bin r C p data) (perm r C) (fun _ => true) h ν := by
  let pick {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :=
    (selected_data r C p data e).choose
  have spec {a} (e : ↥((partition p.layout (bin r C p data) (perm r C) m).part a)) :
      data e.val.1 = some (pick e) ∧ address r C (pick e) = perm r C (direction e.val.2) a :=
    (selected_data r C p data e).choose_spec
  let lift (a : Address r C T) : (layout p.layout (bin r C p data) (perm r C) m).CutPorts
      ((partition p.layout (bin r C p data) (perm r C) m).part a) → HyperbolicHost (Cube D) :=
    Sum.elim (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) true)
      (fun e => endpoint (pick e).center (pick e).direction (r (pick e).kind) false)
  refine ⟨{
    old := old
    chart := chart r C
    project := fun a => π a.1
    lift := lift
    nonexpanding := fun a => nonexpanding a.1
    projects := ?_
    bin_length := ?_
    invariant := ?_
  },rfl,rfl,rfl,?_⟩
  · intro a q
    cases q with
    | inl e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.src _ _ (spec e).1
    | inr e =>
      have ht : (pick e).tile = a.1 := congrArg Prod.fst (spec e).2
      exact ht ▸ realized.dst _ _ (spec e).1
  · intro e a hbin
    unfold bin at hbin
    cases he : data e with
    | none => simp [he] at hbin
    | some y =>
      have ha : address r C y = a := Option.some.inj (by simpa only [he,Option.map_some] using hbin)
      subst a
      exact realized.length _ _ he
  · intro j a; rfl
  · refine ⟨fun a => hr a.2.1,?_⟩
    intro a q
    cases q with
    | inl e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 true).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)
    | inr e =>
      exact (hook_bound r C a _ (pick e) (spec e).2 false).trans (mul_le_mul_of_nonneg_right hη (hr a.2.1).1)

end Shortening.CanonicalPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochProfileRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K]

private theorem sum_recordCost {E : Type*} [Fintype E] (exp : Bool) (v : E → ℕ) :
    ∑ i, recordCost exp (v i) = Fintype.card E + if exp then ∑ i, v i else 0 := by
  cases exp <;> simp [recordCost, sum_add_distrib]

/-- Total number of internal descriptors and expanded costs of one actual seed
profile. External hooks will be charged to the old cable ends separately. -/
theorem seed_internal_records_le (e : PaidIdentity K D m) (exp : Bool) (j : ℕ)
    (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    (∑ v, recordCost exp (bankUses e j q v)) +
      2 * (∑ c, recordCost exp ((e.profile j q).width c)) ≤
    profileDescriptorBound e + (if exp then profilePayloadBound e * j else 0) := by
  rw [sum_recordCost, sum_recordCost]
  have he : (∑ c, (e.profile j q).width c) ≤ j * profileWidthBound e := by
    have ht (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by rcases u with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
    have hw := Profile.totalWidth e.net antipodalPosition ht j q hq
    change (∑ c, (Profile.network e.net antipodalPosition ht j q).width c) ≤ _
    rw [hw]
    have hqle (i : Fin e.count) : q i ≤ j :=
      (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hq
    have hbank : (∑ i, q i * ∑ c, (e.net i).width c) ≤ j * ∑ i, ∑ c, (e.net i).width c := by
      rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hqle i)
    unfold profileWidthBound
    nlinarith only [hbank,Nat.zero_le (j*(2*D*m))]
  have hcardS : Fintype.card (e.profile j q).Site = Fintype.card (e.profile 0 (fun _ => 0)).Site := rfl
  have hcardE : Fintype.card (e.profile j q).Edge = Fintype.card (e.profile 0 (fun _ => 0)).Edge := rfl
  rw [hcardS,hcardE]
  cases exp with
  | false => simp [profileDescriptorBound]
  | true =>
    simp only [ite_true, profileDescriptorBound, profilePayloadBound]
    linarith only [he, sum_bankUses_le e j q hq]

/-- The old ends exposed as hooks form a subset of the old end records. -/
theorem hook_records_le {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (exp : Bool) (test : N.Site → Prop) :
    (∑ k : N.CutPorts S, if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0) ≤
      endRecords N exp test := by
  classical
  have side (f : N.Edge → ℕ) : (∑ e : ↥S, f e.val) ≤ ∑ e, f e := by
    rw [Finset.sum_coe_sort]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sum_type (fun k : ↥S ⊕ ↥S =>
    if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0)]
  exact Nat.add_le_add (side (fun c => if test (N.src c) then recordCost exp (N.width c) else 0))
    (side (fun c => if test (N.dst c) then recordCost exp (N.width c) else 0))

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSurfaceMotionDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Hecke BorderVNP.Cover.Frame UpperHalfPlane

/-- Exact fiber cardinality of the paper's hyperbolic surface covering map, uniform
over every target point at stable depth. -/
theorem surfaceMotion_card {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : Surface (d+2)) :
    Nat.card {x // surfaceMotion hg (d+2) x = y} = (7^3)^(2*a) := by
  rcases y with ⟨y⟩
  let e := surfaceMotionFiber hg (d+1) y
  exact (Nat.card_congr (e.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))).trans
    (movedLattice_index_eq hg d)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverFrameTangentAngle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix UpperHalfPlane
open scoped ComplexConjugate

/-- Passing from a spin frame to a physical direction preserves angular Haar probability. -/
theorem square_preserving : MeasurePreserving (fun w : Circle => w^2) Epoch.angularHaar Epoch.angularHaar := by
  have hH : Epoch.angularHaar.IsHaarMeasure := by unfold Epoch.angularHaar; infer_instance
  let p : Circle →* Circle := powMonoidHom 2
  have hp : Continuous p := continuous_id.pow 2
  have hH' := Measure.isHaarMeasure_map_of_isFiniteMeasure Epoch.angularHaar p hp circle_square_surjective
  have hP' := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure Epoch.angularHaar)
  exact ⟨hp.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    (Epoch.angularHaar.map p) Epoch.angularHaar⟩

/-- Position and physical orientation have independent laws in the product frame chart. -/
theorem physicalAngle_preserving (l : ℕ) : MeasurePreserving
    (fun p : ℍ × Circle => (p.1,p.2^2)) ((positionLaw l).prod Epoch.angularHaar)
    ((positionLaw l).prod Epoch.angularHaar) := (MeasurePreserving.id _).prod square_preserving

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochFramedSegments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Actual frame action on the reference geodesic agrees with the full
geodesic in the squared-angle chart used to choose the bins. -/
theorem framePoint_chart (speed : I → ℝ) (hs : ∀ i, 0 ≤ speed i) (f : I → SL) (t : ℝ) :
    framePoint speed f t = shiftTo (WithLp.toLp 2 fun i => f i • UpperHalfPlane.I)
      (productLine (frameVelocity speed f) t) := by
  ext1 i
  let u : ℂ := ((spinCoordinate (f i) : Circle) : ℂ)^2
  have hu : ‖u‖ = 1 := by simp only [u, norm_pow, Circle.norm_coe, one_pow]
  change f i • tangentLine 1 (t * speed i) = shiftFactor _
    (tangentLine (unitDirection (speed i • u)) (t * ‖speed i • u‖))
  rw [factor_speed _ hu (hs i), frame_smul_tangentLine, mul_one]

omit [Fintype I] in
/-- The chosen frame follows exactly the geodesic specified by the product tangent,
with the norm of each component as its speed. -/
theorem framePoint_ofTangent (c : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    framePoint (fun i => ‖v i‖) (fun i => frameOfTangent (c i) (v i)) t = shiftTo c (productLine v t) := by
  ext1 i
  let w : Circle := ⟨unitDirection (v i),mem_sphere_zero_iff_norm.mpr (unitDirection_norm _)⟩
  let root := (circle_square_surjective w).choose
  have hroot : root^2 = w := (circle_square_surjective w).choose_spec
  change ((c i).toSL2R * spin root) • tangentLine 1 (t*‖v i‖) =
    shiftFactor _ (tangentLine (unitDirection (v i)) (t*‖v i‖))
  rw [mul_smul,spin_tangentLine,section_smul_eq_shiftFactor,mul_one,← Circle.coe_pow,hroot]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochQuotientMidpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Epoch

variable {I : Type*} [Fintype I]

/-- Both incident half-lengths of the chosen midpoint. -/
theorem surfaceMidpoint_dist {d : ℕ} (x y : SurfaceHost I d) :
    dist (surfaceMidpoint x y) x = dist x y / 2 ∧ dist (surfaceMidpoint x y) y = dist x y / 2 :=
  (exists_surface_midpoint x y).choose_spec

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSewnRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

private theorem ite_record_mono (w : ℕ) {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then w else 0) ≤ if q then w else 0 := by by_cases hp : p <;> simp [hp,h]

private theorem tested_mono {E : Type*} [Fintype E] (w : E → ℕ) {p q : E → Prop}
    (h : ∀ x, p x → q x) : testedWidth w p ≤ testedWidth w q :=
  sum_le_sum fun x _ => ite_record_mono _ (h x)

private theorem tested_keep_le {E : Type*} [Fintype E] (w : E → ℕ) (S : Finset E)
    {p : {x : E // x ∉ S} → Prop} {q : E → Prop} (h : ∀ x, p x → q x.val) :
    testedWidth (fun x => w x.val) p ≤ testedWidth w q := by
  classical
  refine (tested_mono _ h).trans ?_
  let f (x : E) := if q x then w x else 0
  change (∑ x : {x : E // x ∉ S}, f x.val) ≤ ∑ x, f x
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∉ S) f]
  exact Nat.le_add_right _ _

private theorem sew_tested_sums {U V A : Type} [Fintype U] [Fintype V] [Fintype A]
    {E : A → Type} [∀ a, Fintype (E a)] (w : U ⊕ (V ⊕ Σ a, E a) → ℕ)
    (p : U ⊕ (V ⊕ Σ a, E a) → Prop) :
    testedWidth w p =
      testedWidth (fun u => w (.inl u)) (fun u => p (.inl u)) +
      testedWidth (fun v => w (.inr (.inl v))) (fun v => p (.inr (.inl v))) +
      ∑ a, testedWidth (fun e => w (.inr (.inr ⟨a,e⟩))) (fun e => p (.inr (.inr ⟨a,e⟩))) := by
  simp only [testedWidth,Fintype.sum_sum_type,Fintype.sum_sigma,add_assoc]

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)
    {p : Pack D P bits K} (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a*m)) (q : ProfileCounts e j)

/-- Tile record cost of an actual replacement. The hypotheses specify the
locality of old sites, hook ends and inserted seed boxes. -/
theorem sewnProfile_records_le (expanded : Bool) (prior payload : p.layout.Site → ℕ)
    (region : p.layout.Site → Prop) (near : Finset A)
    (post : (sewnProfile e j t b q).Site → Prop)
    (hold : ∀ v, post (.inl v) → region v)
    (hhook : ∀ k, post (.inr ((t.parallel (seedNetwork e j t b q)).attach k)) →
      region (oldHookSite p.layout t.selected k))
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near) :
    localRecords (sewnProfile e j t b q) expanded (sewnPrior e j t b q prior)
      (sewnPayload e j t b q payload) post ≤
      3 * localRecords p.layout expanded prior payload region +
      ∑ a ∈ near, (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) := by
  classical
  let N := p.layout
  let G := seedNetwork e j t b q
  let S := sewnProfile e j t b q
  let bo (v : N.Site) := boxCost expanded (prior v) (payload v)
  let bn (a : A) (v : (G a).Site) := recordCost expanded (bankUses e (j a) (q a).val v)
  let ho (k : N.CutPorts t.selected) := recordCost expanded (N.cutWidths t.selected k)
  let eo (c : N.Edge) := recordCost expanded (N.width c)
  let en (a : A) (c : (G a).Edge) := recordCost expanded ((G a).width c)
  let ew (c : S.Edge) := recordCost expanded (S.width c)
  let pw (i : P) := recordCost expanded (bits i)
  let pin (a : A) (v : (G a).Site) := post (.inr ⟨a,v⟩)
  let new (a : A) := testedWidth (bn a) (pin a) +
    testedWidth (en a) (fun c => pin a ((G a).src c)) +
    testedWidth (en a) (fun c => pin a ((G a).dst c))
  let hout (k : N.CutPorts t.selected) := post (.inl (oldHookSite N t.selected k))
  let hin (k : N.CutPorts t.selected) := post (.inr ((t.parallel G).attach k))
  let keep (get : N.Edge → N.Site) := testedWidth (fun c : {c : N.Edge // c ∉ t.selected} => eo c.val)
    (fun c => post (.inl (get c.val)))
  have hbox : testedWidth bo (fun v => post (.inl v)) ≤ testedWidth bo region := tested_mono _ hold
  have hp : testedWidth pw (fun i => post (.inl (N.attach i))) ≤
      testedWidth pw (fun i => region (N.attach i)) := tested_mono _ (fun i => hold _)
  have hk (get : N.Edge → N.Site) : keep get ≤ testedWidth eo (fun c => region (get c)) :=
    tested_keep_le eo t.selected (fun c => hold _)
  have hook0 : testedWidth ho hout ≤ endRecords N expanded region :=
    (tested_mono _ (fun k => hold (oldHookSite N t.selected k))).trans (hook_records_le _ _ _ _)
  have hook1 : testedWidth ho hin ≤ endRecords N expanded region :=
    (tested_mono _ hhook).trans (hook_records_le _ _ _ _)
  have hh (a : A) : new a ≤ if a ∈ near then
      profileDescriptorBound e + (if expanded then profilePayloadBound e * j a else 0) else 0 := by
    by_cases ha : a ∈ near
    · rw [ite_eq_left ha]
      refine le_trans ?_ (seed_internal_records_le e expanded (j a) (q a).val (profileCounts_total e j q a))
      have full {E : Type} [Fintype E] (w : E → ℕ) (test : E → Prop) : testedWidth w test ≤ ∑ x, w x :=
        sum_le_sum fun x _ => by change (if test x then w x else 0) ≤ w x; split_ifs <;> omega
      change testedWidth _ _ + testedWidth _ _ + testedWidth _ _ ≤ (∑ v, bn a v) + 2 * ∑ c, en a c
      have h1 := full (bn a) (pin a)
      have h2 := full (en a) (fun c => pin a ((G a).src c))
      have h3 := full (en a) (fun c => pin a ((G a).dst c))
      omega
    · have hn (v) : ¬pin a v := fun h => ha (hnew a v h)
      simp [new,testedWidth,hn,ha]
  have hall : (∑ a, new a) ≤ ∑ a ∈ near,
      (profileDescriptorBound e + if expanded then profilePayloadBound e * j a else 0) :=
    (sum_le_sum (s := univ) fun a _ => hh a).trans_eq (by rw [←sum_filter,filter_mem_eq_inter,univ_inter])
  have src := sew_tested_sums ew (fun c => post (S.src c))
  have dst := sew_tested_sums ew (fun c => post (S.dst c))
  change testedWidth ew (fun c => post (S.src c)) =
    testedWidth ho hout + keep N.src + ∑ a, testedWidth (en a) (fun c => pin a ((G a).src c)) at src
  change testedWidth ew (fun c => post (S.dst c)) =
    testedWidth ho hin + keep N.dst + ∑ a, testedWidth (en a) (fun c => pin a ((G a).dst c)) at dst
  have site : testedWidth (fun v => boxCost expanded (sewnPrior e j t b q prior v)
      (sewnPayload e j t b q payload v)) post = testedWidth bo (fun v => post (.inl v)) +
      ∑ a, testedWidth (bn a) (pin a) := by
    change (∑ v : N.Site ⊕ Σ a, (G a).Site, if post v then boxCost expanded
      (sewnPrior e j t b q prior v) (sewnPayload e j t b q payload v) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [testedWidth,bo,bn,pin,boxCost,sewnPrior,sewnPayload,Sum.elim]
    congr 1
  change testedWidth _ post + testedWidth ew _ + testedWidth ew _ + testedWidth pw _ ≤ _
  rw [site,src,dst]
  dsimp only [new] at hall
  rw [sum_add_distrib,sum_add_distrib] at hall
  change _ ≤ 3 * (testedWidth bo region + testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) + testedWidth pw (fun i => region (N.attach i))) + _
  change testedWidth ho hout ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook0
  change testedWidth ho hin ≤ testedWidth eo (fun c => region (N.src c)) +
    testedWidth eo (fun c => region (N.dst c)) at hook1
  have hs := hk N.src
  have hd := hk N.dst
  change _ + testedWidth pw (fun i => post (.inl (N.attach i))) ≤ _
  omega

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRecordCap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ}
variable {K : Type*} [Field K] {A : Type} [Fintype A]
variable (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Expanded costs of all matched blocks at the nearby seeds are paid by old
source-end records in the input neighborhood. -/
theorem nearby_blocks_le (hm : 0 < m) (prior payload : p.layout.Site → ℕ)
    (near : Finset A) (region : p.layout.Site → Prop)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → region (p.layout.src c)) :
    ∑ a ∈ near, blocks p.layout bin perm m a ≤ localRecords p.layout true prior payload region := by
  classical
  have hp (c : p.layout.Edge) : (∑ a ∈ near, if bin c = some (perm 0 a) then p.layout.width c else 0) ≤
      if region (p.layout.src c) then recordCost true (p.layout.width c) else 0 := by
    by_cases ex : ∃ a ∈ near, bin c = some (perm 0 a)
    · obtain ⟨a,ha,hc⟩ := ex
      have eq (b : A) : (bin c = some (perm 0 b)) ↔ b = a := by rw [hc]; simp [eq_comm]
      simp [eq,ha,hdonor c a ha hc,recordCost]
    · have hn (a) (ha : a ∈ near) : bin c ≠ some (perm 0 a) := fun he => ex ⟨a,ha,he⟩
      rw [sum_eq_zero (fun a ha => ite_eq_right (hn a ha))]; exact Nat.zero_le _
  have hsum : (∑ a ∈ near, count p.layout bin (perm 0 a)) ≤
      testedWidth (fun c => recordCost true (p.layout.width c)) (fun c => region (p.layout.src c)) := by
    simp_rw [count_eq_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => hp c
  have h := (sum_le_sum (s := near) (fun a _ => blocks_le_donor p bin perm hm a)).trans hsum
  unfold localRecords
  omega

set_option maxHeartbeats 1000000 in
/-- Per-tile descriptor or expanded cost of the actual sorted, matched and sewn
pack. Both neighborhood cardinalities are independent of the old tile load,
histogram, and quotient depth. -/
theorem physical_records_le {T : Type*} (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
    (expanded : Bool) (prior payload : p.layout.Site → ℕ) (tile : p.layout.Site → T)
    (tiles : Finset T) (near : Finset A) (post : (physical p bin perm e positive q).Site → Prop)
    (M U V : ℕ) (hcap : ∀ o, localRecords p.layout expanded prior payload (fun v => tile v = o) ≤ M)
    (hu : tiles.card ≤ U) (hv : near.card ≤ V)
    (hold : ∀ v, post (.inl v) → tile v ∈ tiles)
    (hhook : ∀ k, post (.inr (((partition p.layout bin perm m).parallel
      (seedNetwork e _ (p := pieces (m := m) p bin perm) _ (bundle p.layout bin perm m positive) q)).attach k)) →
      tile (oldHookSite (layout p.layout bin perm m) _ k) ∈ tiles)
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → tile (p.layout.src c) ∈ tiles) :
    let t := partition p.layout bin perm m
    let b := bundle p.layout bin perm m positive
    let j := blocks p.layout bin perm m
    1 + localRecords (physical p bin perm e positive q) expanded
      (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior) (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload) post ≤
      (1 + (3 * Fintype.card (Band D) + profilePayloadBound e) * U +
        V * profileDescriptorBound e) * (1 + M) := by
  classical
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let j := blocks p.layout bin perm m
  let region (v : p.layout.Site) := tile v ∈ tiles
  let C := Fintype.card (Band D)
  have hreg : localRecords p.layout expanded prior payload region ≤ U * M := by
    rw [localRecords_near]
    exact (sum_le_sum (s := tiles) (fun o _ => hcap o)).trans (by simpa using Nat.mul_le_mul_right M hu)
  have hband := (bands_localRecords p.layout (label p.layout bin perm m) expanded prior payload region).trans
    (Nat.mul_le_mul_left C hreg)
  have hfixed : (∑ _a ∈ near, profileDescriptorBound e) ≤ V * profileDescriptorBound e := by
    simpa using Nat.mul_le_mul_right (profileDescriptorBound e) hv
  have huse : (∑ a ∈ near, if expanded then profilePayloadBound e * j a else 0) ≤
      profilePayloadBound e * (U * M) := by
    cases expanded with
    | false => simp
    | true =>
      have h := (nearby_blocks_le p bin perm hm prior payload near region hdonor).trans hreg
      simpa only [ite_true, ← mul_sum] using Nat.mul_le_mul_left (profilePayloadBound e) h
  have hs := sewnProfile_records_le e j (p := pieces (m := m) p bin perm) t b q expanded prior payload
    region near post hold hhook hnew
  rw [sum_add_distrib] at hs
  change localRecords (pieces (m := m) p bin perm).layout expanded prior payload region ≤ C * (U*M) at hband
  change 1 + localRecords (physical p bin perm e positive q) expanded _ _ post ≤
    (1 + (3*C + profilePayloadBound e)*U + V * profileDescriptorBound e)*(1+M)
  linarith only [hs,hband,hfixed,huse,Nat.zero_le M,Nat.zero_le ((3*C+profilePayloadBound e)*U),
    Nat.zero_le (V*profileDescriptorBound e*M)]

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackMotions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)

omit [Fintype M] in
/-- Populations of the moved copies add exactly before matching. -/
theorem joint_count (ω : Fin copies → M) (a : A) :
    count (parallelPacks input).layout (jointBin input movedBin ω) a =
      ∑ i, count (input i).layout (movedBin i (ω i)) a := by
  simp only [count_eq_sum]
  exact Fintype.sum_sigma (fun z : Σ i, (input i).layout.Edge =>
    if movedBin z.1 (ω z.1) z.2 = some a then (input z.1).layout.width z.2 else 0)

variable {Q : Type*} [PseudoMetricSpace Q]

omit [Fintype M] in
/-- Length in the moved disjoint union is the sum of the individual moved
charged lengths. -/
theorem joint_length (ω : Fin copies → M) (place : ∀ i, M → (input i).layout.Site → Q) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
      (fun c => (jointBin input movedBin ω c).isSome) =
      ∑ i, chargedLength (input i).layout (place i (ω i)) (fun c => (movedBin i (ω i) c).isSome) := by
  unfold chargedLength
  exact Fintype.sum_sigma (fun c : Σ i, (input i).layout.Edge =>
    if (movedBin c.1 (ω c.1) c.2).isSome then ((input c.1).layout.width c.2 : ℝ) *
      dist (place c.1 (ω c.1) ((input c.1).layout.src c.2)) (place c.1 (ω c.1) ((input c.1).layout.dst c.2))
    else 0)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackMotionMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)
variable (prob : Fin copies → M → ℝ)

private theorem sum_active {E R : Type*} [Fintype E] [AddCommMonoid R] (tag : E → Bool) (f : E → R)
    (hf : ∀ e, tag e ≠ true → f e = 0) :
    (∑ e, f e) = ∑ e : {e : E // tag e = true}, f e.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => tag e = true) f]
  have h : (∑ e : {e : E // ¬ tag e = true}, f e.val) = 0 :=
    Finset.sum_eq_zero fun e _ => hf e.val e.property
  rw [h, add_zero]

private theorem wire_mean (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (i : Fin copies) (a : A) :
    motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a =
      ∑ e : {e : (input i).layout.Edge // charged i e = true},
        ((input i).layout.width e.val : ℝ) * finiteWireLaw input charged movedBin prob ⟨i,e⟩ a := by
  unfold motionMean
  simp only [count_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  let f := fun e : (input i).layout.Edge => ∑ m, prob i m *
    (if movedBin i m e = some a then ((input i).layout.width e : ℝ) else 0)
  change ∑ e, f e = _
  rw [sum_active (charged i) f]
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ m, prob i m * (if movedBin i m e.val = some a then _ else 0)) = _
    rw [finiteWireLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : movedBin i m e.val = some a <;> simp [he, mul_comm]
  · intro e h
    apply Finset.sum_eq_zero
    intro m _
    have hn : movedBin i m e ≠ some a := by
      intro hsome
      apply h
      rw [← hmask i m e, hsome]
      rfl
    simp [hn]

/-- The actual mean of moved sorted bin populations is the sum of the normalized single-wire laws. -/
theorem binMean_eq_binCounts (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e) :
    binMean input movedBin prob =
      binCounts (normalizedWidth input charged) (finiteWireLaw input charged movedBin prob) := by
  funext a
  rw [binMean, Finset.sum_div, binCounts, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [wire_mean input charged movedBin prob hmask, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold normalizedWidth
  ring

/-- If a marginal probability is nonzero, at least one motion actually put that cable in the bin. -/
theorem finiteWireLaw_support (w : Active input charged) (a : A)
    (hw : finiteWireLaw input charged movedBin prob w a ≠ 0) :
    ∃ m, movedBin w.1 m w.2.val = some a := by
  by_contra! h
  apply hw
  simp [finiteWireLaw, h]

variable {Q : Type*} [PseudoMetricSpace Q]
variable (place : ∀ i, M → (input i).layout.Site → Q)

omit [Fintype M] in
/-- Normalized charged length of the actual moved union is the sum over the original tagged
cables of their normalized widths times their motion-invariant lengths. -/
theorem normalized_joint_length (ω : Fin copies → M) (wireLength : Active input charged → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies =
      ∑ w : Active input charged, normalizedWidth input charged w * wireLength w := by
  rw [joint_length input movedBin, Finset.sum_div, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold chargedLength
  simp_rw [hmask]
  let f := fun e : (input i).layout.Edge => if charged i e then
    ((input i).layout.width e : ℝ) * dist (place i (ω i) ((input i).layout.src e))
      (place i (ω i) ((input i).layout.dst e)) else 0
  change (∑ e, f e) / copies = _
  rw [sum_active (charged i) f (fun e h => by simp [f,h]), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [f, e.property, ite_true]
  rw [hmove ⟨i,e⟩ (ω i)]
  unfold normalizedWidth
  ring

/-- The first half-mean inequality of (6.3) for the actual input union, proved from the finite
law's single-wire variation estimates and the ideal wire laws' symmetry and length support. -/
theorem half_binMean [NeZero D] [Fintype A] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm A)
    (length : A → ℝ) (wireLength : Active input charged → ℝ) (ideal : Active input charged → A → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hwire : ∀ w, 0 ≤ wireLength w) (hbin : ∀ a, 0 ≤ length a)
    (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hprob : ∀ w, ∑ a, ideal w a = 1)
    (hsupp : ∀ w a, ideal w a ≠ 0 → length a = wireLength w)
    (hinv : ∀ w j a, ideal w (perm j a) = ideal w a)
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - ideal w a| ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  rw [normalized_joint_length input charged movedBin place ω wireLength hmask hmove,
    binMean_eq_binCounts input charged movedBin prob hmask]
  apply half_mean_length_of_wire_mixing perm (normalizedWidth input charged) wireLength length
    (finiteWireLaw input charged movedBin prob) ideal (fun w => by unfold normalizedWidth; positivity)
    hwire hbin hlen hprob _ hsupp hinv
  · simpa only [Fintype.card_fin] using hclose
  · intro w a h
    obtain ⟨m,hm⟩ := finiteWireLaw_support input charged movedBin prob w a h
    exact htag w m a hm

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Packing MeasureTheory Set
open scoped BigOperators Classical

variable {X : Type*} {B T : Type} [MeasurableSpace X] [Fintype B] [Fintype T]

/-- All actual relative bins and tiles account for one unit of ideal mass. -/
theorem tileBinLaw_sum [Nonempty T] (μ : Measure X) [IsProbabilityMeasure μ]
    (code : X → B) (hm : ∀ b, MeasurableSet (code ⁻¹' {b})) :
    ∑ a : T × B, tileBinLaw μ code a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ b, μ.real (code ⁻¹' {b})) = 1 := by
    simpa using (sum_measureReal_preimage_singleton (μ := μ) Finset.univ (f := code) (fun b _ => hm b))
  simp only [tileBinLaw, ← Finset.sum_div, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype B] in
/-- A nonzero ideal bin mass has a configuration carrying that address. -/
theorem tileBinLaw_support (μ : Measure X) (code : X → B) (a : T × B) :
    tileBinLaw μ code a ≠ 0 → ∃ x, code x = a.2 := by
  intro h
  by_contra! he
  have hem : code ⁻¹' {a.2} = ∅ := by ext x; simp [he x]
  simp [tileBinLaw,hem] at h

variable {D copies : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} {M : Type} [Fintype M]
variable (input : Fin copies → Pack D P bits K)
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ)
variable {Q : Type*} [PseudoMetricSpace Q] (place : ∀ i, M → (input i).layout.Site → Q)

/-- Applying continuous configuration-bin estimates and uniform deck translation to the actual
pack counts proves the required half-length bound. The length labels and signed-permutation
invariance concern the individual geometric bins, before aggregation into any pack mean. -/
theorem half_binMean_of_measure [Nonempty T] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm (T × B))
    (length : T × B → ℝ) (wireLength : Active input charged → ℝ)
    (μ : Active input charged → Measure X) [∀ w, IsProbabilityMeasure (μ w)]
    (code : Active input charged → X → B)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hbin : ∀ a, 0 ≤ length a) (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hm : ∀ w b, MeasurableSet ((code w) ⁻¹' {b}))
    (hgeom : ∀ w t x, length (t, code w x) = wireLength w)
    (hinv : ∀ w j a, μ w ((code w) ⁻¹' {(perm j a).2}) = μ w ((code w) ⁻¹' {a.2}))
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - tileBinLaw (μ w) (code w) a|
      ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  apply half_binMean input charged movedBin prob place ω perm length wireLength
    (fun w => tileBinLaw (μ w) (code w)) hmask hmove _ hbin hlen htag _ _ _ hclose
  · intro w
    rw [← hmove w (ω w.1)]
    exact dist_nonneg
  · intro w
    exact tileBinLaw_sum (μ w) (code w) (hm w)
  · intro w a h
    obtain ⟨x,hx⟩ := tileBinLaw_support (μ w) (code w) a h
    rw [← hgeom w a.1 x, hx]
  · intro w j a
    exact congrArg (fun mass => ENNReal.toReal mass / Fintype.card T) (hinv w j a)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_le (es : List (Expr ι)) (D : Nat)
    (h : ∀ e ∈ es, e.size ≤ D) : cost es ≤ es.length * D := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun f hf => h f (by simp [hf]))
    simp only [cost_cons, List.length_cons, Nat.succ_mul]
    omega

theorem cost_ofFn {n : Nat} (es : Fin n → Expr ι) :
    cost (List.ofFn es) = ∑ i, (es i).size := by
  simp [cost, List.map_ofFn, List.sum_ofFn]

theorem cost_ofFn_le {n : Nat} (es : Fin n → Expr ι) (D : Nat)
    (h : ∀ i, (es i).size ≤ D) : cost (List.ofFn es) ≤ n * D := by
  have hc := cost_le (List.ofFn es) D (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact h i)
  simpa only [List.length_ofFn] using hc

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_sum (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length = f.fragment.gates.length + ∑ i, (es i).size := by
  rw [step_gate_count, Batch.cost_ofFn]

theorem step_gate_count_le (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) (D : Nat) (h : ∀ i, (es i).size ≤ D) :
    (f.step es).fragment.gates.length ≤ f.fragment.gates.length + newWidth * D := by
  rw [step_gate_count]
  exact Nat.add_le_add_left (Batch.cost_ofFn_le es D h) _

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

variable [Fintype Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.VPVNP.VerifierMachineNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

theorem steps_size_le (f : Frame σ τ) (es : ℕ → τ → Expr τ) (T D : ℕ)
    (h : ∀ t < T, ∀ i, (es t i).size ≤ D) :
    (f.steps es T).size ≤ f.size + T * (Fintype.card τ * D) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [steps_succ, Nat.succ_mul]
    have hp := ih fun t ht => h t (by omega)
    have hs := step_size_le (f.steps es T) (es T) D (h T (by omega))
    omega

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedChoiceMux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

theorem read_size {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : (read flag value).size ≤ 4*m+1 := by
  apply (StatementCircuit.Expr.size_disjoin_le _ 3 ?_).trans_eq (by simp [Nat.mul_comm])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem read_eval {σ : Type*} {m : ℕ} (flag value : Fin m → σ) (x : σ → Bool)
    (j : Fin m) (h : ∀ i, x (flag i) = true ↔ i = j) : (read flag value).eval x = x (value j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [read,StatementCircuit.Expr.eval_disjoin_true,List.mem_map,List.mem_finRange,true_and,
    exists_exists_eq_and,StatementCircuit.Expr.eval,Bool.and_eq_true,h,exists_eq_left]

end PackedChoiceMux

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*} [Fintype σ] {b w : ℕ}

private theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

private theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

private theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

private theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

private theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

variable [Fintype σ]

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

theorem firstMin_size (m w : ℕ) : (firstMin m w).size ≤ m * ((15*w+3)*m+1) := by
  apply (Frame.step_size_le _ _ ((15*w+3)*m+1) ?_).trans (by simp)
  intro i
  apply every_size _ (15*w+2)
  intro j
  split <;> simp [StatementCircuit.Expr.size, leExpr_size]

/-- The selector agrees with the manuscript's first-minimum list routine, including ties. -/
theorem firstMin_eval (z : Fin m × Fin w → Bool) (i : Fin m) :
    (firstMin m w).eval z i = true ↔ (List.finRange m).argmin (fun l => value (fun d => z (l,d))) = some i := by
  let f (j : Fin m) := value (fun d => z (j,d))
  have hi : (Frame.initial (id : Fin m × Fin w → _)).eval z = z := funext (Frame.initial_eval id z)
  have check (j : Fin m) :
      ((if j < i then StatementCircuit.Expr.not (leExpr (fun d : Fin w => (j,d)) (fun d => (i,d)))
        else leExpr (fun d => (i,d)) (fun d => (j,d)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, f, Function.comp_def]
  simp only [firstMin, Frame.step_eval, hi, wins, every_eval, check, List.argmin_eq_some_iff,
    List.mem_finRange, true_and, true_implies, List.idxOf_finRange]
  change (∀ j, if j < i then f i < f j else f i ≤ f j) ↔
    (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i.val ≤ j.val
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

/-- Applying a function to an ordered child list commutes with choosing its minimum,
when the compared scores are transported exactly. -/
theorem argmin_map {T S : Type*} [LinearOrder S] (g : Fin m → T) (s : T → S) :
    (List.ofFn g).argmin s = ((List.finRange m).argmin (s ∘ g)).map g := by
  have aux (l : List (Fin m)) : (l.map g).argmin s = (l.argmin (s ∘ g)).map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
      cases l.argmin (s ∘ g) with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        split <;> rfl
  simpa [List.finRange, List.map_ofFn, Function.comp_def] using aux (List.finRange m)

/-- Identical weak orders, including ties, give the same first list minimum. -/
theorem argmin_congr {T R S : Type*} [LinearOrder R] [LinearOrder S]
    (a : T → R) (b : T → S) (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (l : List T) :
    l.argmin a = l.argmin b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.argmin_cons, List.argmin_cons, ih]
    cases l.argmin b with
    | none => rfl
    | some j =>
      change (if a j < a v then some j else some v) = if b j < b v then some j else some v
      have hlt : a j < a v ↔ b j < b v := by simpa only [not_le] using (h v j).not
      simp only [hlt]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {b k w : ℕ}

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.VerifierNetwork

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- A finite family of verifier frames with potentially different output arities
has one combined frame. Only a single shared initialization gate is needed. -/
theorem exists_parallelFrames {ι : Type*} [Fintype ι] {out : ι → Type*} [∀ i, Fintype (out i)]
    (f : ∀ i, Frame σ (out i)) :
    ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i, (f i).size ∧
      ∀ x i j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
  classical
  have partials (s : Finset ι) :
      ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i ∈ s, (f i).size ∧
        ∀ i ∈ s, ∀ x j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
    induction s using Finset.induction_on with
    | empty =>
      let start : Frame σ Empty := Frame.initial Empty.elim
      let init : Frame σ Unit := start.step fun _ => .const false
      have h := Frame.step_size_le start (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
      exact ⟨init.select (fun _ => ()), by simpa [init, start] using h, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hsize, h⟩ := ih
      let pick (a : Σ j, out j) : (Σ j, out j) ⊕ out i :=
        if h : a.1 = i then .inr (h ▸ a.2) else .inl a
      refine ⟨(parallelFrame p (f i)).select pick, ?_, ?_⟩
      · simp only [Frame.select_size, parallelFrame_size, Finset.sum_insert hi]
        omega
      · intro j hj x v
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [pick]
        · have hne : j ≠ i := fun e => hi (e ▸ hj)
          simpa [pick, hne] using h j hj x v
  obtain ⟨p, hp, he⟩ := partials Finset.univ
  exact ⟨p, hp, fun x i j => he i (Finset.mem_univ _) x j⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

private theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Above zero rows the padded size is strictly less than twice the source plus query count. -/
theorem layout_size (U Q : Type*) [Fintype U] [Fintype Q] (h : 0 < Fintype.card U + Fintype.card Q) :
    2^(Nat.clog 2 (Fintype.card U + Fintype.card Q)) < 2*(Fintype.card U + Fintype.card Q) :=
  TeamSorting.padding_lt_twice h

private theorem zeroValue : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value, zeroValue w]

private theorem key_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    keyValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (ks u) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem key_query (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (q : Q) :
    keyValue (assignment e ks vs qs x) (e.symm (.inr (.inl q))) = wordValue x (qs q) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem value_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    weightValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (vs u) := by
  simp [weightValue, assignment, encode, wordValue]

private theorem value_other (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (o : Q ⊕ P) :
    weightValue (assignment e ks vs qs x) (e.symm (.inr o)) = 0 := by
  cases o <;> simp [weightValue, assignment, encode, StatementCircuit.Expr.eval, zeroValue]

variable [Fintype U] [Fintype Q] [Fintype P]

private theorem assignment_bucket (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (a : ℕ) :
    bucket (keyValue (assignment e ks vs qs x)) (weightValue (assignment e ks vs qs x)) a =
      ∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0 := by
  classical
  unfold bucket
  rw [← e.symm.sum_comp (fun i => if keyValue (assignment e ks vs qs x) i = a then
    weightValue (assignment e ks vs qs x) i else 0), Fintype.sum_sum_type]
  simp [key_source, value_source, value_other]

variable [Fintype σ]

/-- Every request reads exactly the sum of source rows at its key. -/
theorem queries_value (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool)
    (fits : ∀ a, (∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0) < 2^w) (q : Q) :
    value (fun j => (queries e ks vs qs).eval x (q,j)) =
      ∑ u, if wordValue x (ks u) = wordValue x (qs q) then wordValue x (vs u) else 0 := by
  let z := assignment e ks vs qs x
  have he : ((Frame.initial id).step (encode e ks vs qs)).eval x = z := by
    have hid : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval id x i
    funext p
    simp [z, assignment, hid]
  have hq : isQuery z (e.symm (.inr (.inl q))) = true := by simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval]
  have hz (l) (hl : isQuery z l = true) : weightValue z l = 0 := by
    obtain ⟨o,rfl⟩ := e.symm.surjective l
    rcases o with u | v
    · simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval] at hl
    · exact value_other _ _ _ _ _ v
  have hf a : bucket (keyValue z) (weightValue z) a < 2^w := (assignment_bucket _ _ _ _ _ _).trans_lt (fits a)
  simp only [queries, Frame.select_eval, Frame.subst_eval, he]
  rw [frame_value z hz hf _ hq, assignment_bucket, key_query]

omit [Fintype U] [Fintype P] in
/-- Charging at most D gates per raw address or payload bit preserves the near-linear gate count. -/
theorem queries_size (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ u j, (ks u j).size ≤ D) (hv : ∀ u j, (vs u j).size ≤ D)
    (hq : ∀ q j, (qs q j).size ≤ D) :
    (queries e ks vs qs).size ≤ 2^b * ((k+1+w)*D + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have hb (p : Raw b k w) : (encode e ks vs qs p).size ≤ D := by
    rcases he : e p.1 with u | q | pad <;> rcases hp : p.2 with i | tag | j <;>
      simp [encode, he, hp, StatementCircuit.Expr.size, hD, hk, hv, hq]
  have hs := Frame.step_size_le (Frame.initial (id : σ → σ)) (encode e ks vs qs) D hb
  simp only [Raw, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Frame.initial_size, zero_add] at hs
  simp only [queries, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add hs (frame_size b k w)).trans (by ring_nf; rfl)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

omit [Fintype Q] [Fintype P] [Fintype σ] in
private theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open Turing RationalHitting.StackLanguage RationalHitting.TMTime
open BinPackingGames.Foundations.Complexity.CookLevin
open FiniteAlgebraicEnvelopes.MachineRealization

variable {K : Type} [DecidableEq K] [Fintype K]

private theorem absorbing_of_exec {A : Type*} (step : A → Option A)
    (n : ℕ) {a b : A} (he : exec step n a = some b) :
    (BoundedExecution.absorbingNext step)^[n] a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj he
  | succ n ih =>
    cases hs : step a with
    | none => simp [exec, hs] at he
    | some c =>
      rw [Function.iterate_succ_apply, BoundedExecution.absorbingNext_of_some step hs]
      exact ih (by simpa [exec, hs] using he)

private theorem embed_sticky (p : Program K) (ki ko : K) :
    Function.Semiconj (FiniteTM2.embedCfg (support p))
      (BoundedExecution.stickyNext (finiteMachine p ki ko))
      (BoundedExecution.absorbingNext (TM2.step (machine p))) := by
  intro c
  let f := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  let step := TM2.step (FiniteTM2.machine (machine p) (support p) (machine_supported p))
  have hs : (step c).map f = TM2.step (machine p) (f c) :=
    FiniteTM2.embed_step (machine p) (support p) (machine_supported p) c
  change f ((step c).getD c) = (TM2.step (machine p) (f c)).getD (f c)
  rw [← hs]
  cases step c <;> rfl

/-- After a successful stack evaluation, the finite machine halts with exactly
the prescribed output and stays there at any later clock horizon. There are two
additional steps, for entry and halt. -/
theorem run_of_eval (p : Program K) (ki ko : K) {w y : List Bool} {t T : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (ht : t ≤ T) :
    BoundedExecution.run (finiteMachine p ki ko) w (T+2) = haltList (finiteMachine p ki ko) y := by
  let tm := finiteMachine p ki ko
  let embed := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  have hi : embed (initList tm w) = ⟨some none, none, single ki w⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ki
    · subst k; simp [initList, tm, finiteMachine, single]
    · simp [initList, tm, finiteMachine, single, hk]
  have ho : embed (haltList tm y) = ⟨none, none, single ko y⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ko
    · subst k; simp [haltList, tm, finiteMachine, single]
    · simp [haltList, tm, finiteMachine, single, hk]
  apply FiniteTM2.embedCfg_injective (support p)
  let raw := BoundedExecution.absorbingNext (TM2.step (machine p))
  change embed ((BoundedExecution.stickyNext tm)^[T+2] (initList tm w)) = embed (haltList tm y)
  calc
    _ = raw^[T+2] (embed (initList tm w)) :=
      (embed_sticky p ki ko).iterate_right (T+2) (initList tm w)
    _ = raw^[T+2] ⟨some none, none, single ki w⟩ := congrArg raw^[T+2] hi
    _ = ⟨none, none, single ko y⟩ := by
      have hs : raw^[t+2] ⟨some none, none, single ki w⟩ = ⟨none, none, single ko y⟩ :=
        absorbing_of_exec _ _ (complete_run h)
      rw [show T+2 = (T-t)+(t+2) by omega, Function.iterate_add_apply, hs]
      exact Function.iterate_fixed (BoundedExecution.absorbingNext_of_none _ rfl) _
    _ = embed (haltList tm y) := ho.symm

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackBooleanFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage Turing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity
open CookLevin CookLevin.StatementCircuit

variable {K : Type} [DecidableEq K] [Fintype K]

private theorem initialExpr_eval (p : Program K) (ki ko : K) {W S : ℕ} (w : List Bool)
    (hw : w.length ≤ W) (i : Bits p S) :
    (initialExpr p ki ko W S i).eval (padded W w) =
      configEncoding S (initList (finiteMachine p ki ko) w) i := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · by_cases hk : k = ki
    · subst k
      by_cases hj : j.val < W
      · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine,
          StatementCircuit.Expr.eval, hj, padded]
      · have he : w[j.val]? = none := List.getElem?_eq_none (by omega)
        simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, StatementCircuit.Expr.eval,
          hj, he]
    · simp [initialExpr, configEncoding, inputEncoding, initList, finiteMachine, hk, StatementCircuit.Expr.eval]

private theorem initialExpr_size (p : Program K) (ki ko : K) (W S : ℕ) (i : Bits p S) :
    (initialExpr p ki ko W S i).size ≤ 1 := by
  rcases i with l | v | ⟨k,j,b⟩
  · rfl
  · rfl
  · simp only [initialExpr]
    split_ifs <;> rfl

private theorem layers_correct (p : Program K) (ki ko : K) {W T : ℕ}
    (w : List Bool) (hw : w.length ≤ W) (t : ℕ) (ht : t ≤ T+2) :
    (layers p ki ko W (capacity p ki ko W T) t).eval (padded W w) =
      configEncoding (capacity p ki ko W T) (BoundedExecution.run (finiteMachine p ki ko) w t) := by
  let tm := finiteMachine p ki ko
  let S := capacity p ki ko W T
  induction t with
  | zero =>
    funext i
    change ((Frame.initial id).step _).eval _ _ = _
    rw [Frame.step_eval]
    have h0 : (Frame.initial id).eval (padded W w) = padded W w := funext (fun j => by simp)
    rw [h0]
    exact initialExpr_eval p ki ko w hw i
  | succ t ih =>
    funext i
    change ((layers p ki ko W S t).step (MachineCircuit.stickyExpr S tm.m)).eval _ i = _
    rw [Frame.step_eval,ih (by omega)]
    rw [BoundedExecution.run_succ]
    refine MachineCircuit.stickyExpr_eval S tm.m (BoundedExecution.run tm w t) ?_ i
    intro label _
    apply (BoundedExecution.run_statement_safe tm w (T+2) t (by omega) label).mono
    exact Nat.add_le_add_right hw _

/-- On every stack word of length at most `W`, every genuine evaluation
completed within `T` ticks yields the correct output in each of the `W` slots. -/
theorem programFrame_correct (p : Program K) (ki ko : K) {W T : ℕ} {w y : List Bool} {t : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (hw : w.length ≤ W) (ht : t ≤ T) :
    (programFrame p ki ko W T).eval (padded W w) = padded W y := by
  funext ⟨j,b⟩
  rw [programFrame,Frame.select_eval,layers_correct p ki ko w hw (T+2) le_rfl,run_of_eval p ki ko h ht]
  simp [configEncoding,inputEncoding,haltList,finiteMachine,padded,Fin.castLE]

/-- The gate count is quadratic in the combined time and word-width budget.
The constant depends only on the finite control and register set of the program. -/
theorem programFrame_size (p : Program K) (ki ko : K) :
    ∃ C : ℕ, ∀ W T, (programFrame p ki ko W T).size ≤ C*(W+T+3)^2 := by
  let tm := finiteMachine p ki ko
  let k := Fintype.card K
  let l := Fintype.card ↥(support p)
  let b := Runtime.programPushBound tm
  let e := MachineCircuit.expressionCost tm.m
  refine ⟨(l+4+3*k)*(b+1)*(e+1),?_⟩
  intro W T
  let S := capacity p ki ko W T
  let n := W+T+3
  let first := (Frame.initial id).step (initialExpr p ki ko W S)
  have hinit : first.size ≤ Fintype.card (Bits p S) := by
    simpa [first] using Frame.step_size_le (Frame.initial id) (initialExpr p ki ko W S) 1
      (initialExpr_size p ki ko W S)
  have hsim := Frame.steps_size_le first (fun _ => MachineCircuit.stickyExpr S tm.m) (T+2) e
    (fun _ _ i => MachineCircuit.stickyExpr_size_le S tm.m i)
  have hwidth : Fintype.card (Bits p S) = l+4 + k*(S*3) := by
    simp [Bits,ConfigBit,InputBit,l,k,add_assoc,add_comm,add_left_comm]
    omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hs : S ≤ n*(b+1) := by
    change W+(T+2)*b ≤ _
    have ht' : T+2 ≤ n := by dsimp [n]; omega
    calc
      _ ≤ n+n*b := Nat.add_le_add (by dsimp [n]; omega) (Nat.mul_le_mul_right _ ht')
      _ = _ := by ring
  have hw : Fintype.card (Bits p S) ≤ (l+4+3*k)*(b+1)*n := by
    rw [hwidth]
    have hn' : 1 ≤ n*(b+1) := Nat.mul_pos hn (by omega)
    calc
      _ ≤ (l+4)*(n*(b+1)) + k*((n*(b+1))*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hn') (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 3 hs))
      _ = _ := by ring
  have ht' : T+2 ≤ n := by dsimp [n]; omega
  rw [programFrame,Frame.select_size]
  calc
    _ ≤ Fintype.card (Bits p S) + (T+2)*(Fintype.card (Bits p S)*e) :=
      hsim.trans (Nat.add_le_add_right hinit _)
    _ ≤ ((l+4+3*k)*(b+1)*n)*n + n*(((l+4+3*k)*(b+1)*n)*e) :=
      Nat.add_le_add (hw.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_le_mul ht' (Nat.mul_le_mul_right _ hw))
    _ = _ := by dsimp [n]; ring

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

private theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

private theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFramePairCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private theorem slotExpr_eval {σ : Type*} {W : ℕ} (wire : Slots W → σ) (u : σ → Bool)
    (w : List Bool) (hw : w.length ≤ W) (hu : ∀ j, u (wire j) = padded W w j)
    (i : ℕ) (b : Option Bool) :
    (slotExpr wire i b).eval u = decide (w[i]? = b) := by
  by_cases h : i < W
  · simp [slotExpr, h, Expr.eval, hu, padded]
  · simp [slotExpr, h, Expr.eval, List.getElem?_eq_none (show w.length ≤ i by omega)]

private theorem slotExpr_size {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ)
    (b : Option Bool) : (slotExpr wire i b).size = 1 := by
  unfold slotExpr
  split <;> rfl

private theorem atLength_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁) (k : ℕ) :
    (atLength k).eval (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (k = x.length) := by
  have hs (i : ℕ) := slotExpr_eval (W := W₁) Sum.inl
    (Sum.elim (padded W₁ x) (padded W₂ y)) x hx (fun _ => rfl) i none
  have hs' (i : ℕ) : (slotExpr Sum.inl i none).eval
      (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (x.length ≤ i) := by
    rw [hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.getElem?_eq_none_iff]
  by_cases h : k = 0
  · subst k
    simp only [atLength, ite_true, Expr.eval, hs', Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [atLength, ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, hs', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

private theorem atLength_size {W₁ W₂ : ℕ} (k : ℕ) : (atLength (W₁ := W₁) (W₂ := W₂) k).size ≤ 4 := by
  unfold atLength
  split_ifs <;> simp [Expr.size, slotExpr_size]

private theorem codeWord_lookup (x : List Bool) (j : ℕ) (hj : j < 2*x.length) :
    (codeWord x)[j]? = if j % 2 = 0 then some false else x[j / 2]? := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < 2*x.length := by simp only [List.length_cons] at hj; omega
        have hd : (j+1+1)/2 = j/2+1 := by omega
        have hm : (j+1+1)%2 = j%2 := by omega
        simpa [codeWord, hd, hm] using ih j hj'

private theorem codeWord_end (x : List Bool) : (codeWord x)[2*x.length]? = some true := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [codeWord, Nat.mul_add] using ih

private theorem pairSlot_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁)
    (hy : y.length ≤ W₂) (j : ℕ) (b : Option Bool) :
    (pairSlot x.length j b).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      decide ((codeWord x ++ y)[j]? = b) := by
  have hl := codeWord_length x
  by_cases h : j < 2*x.length
  · rw [List.getElem?_append_left (by omega), codeWord_lookup x j h]
    by_cases hm : j%2 = 0
    · simp [pairSlot, h, hm, Expr.eval]
    · simpa only [pairSlot, ite_eq_left h, ite_eq_right hm] using
        slotExpr_eval Sum.inl _ x hx (fun _ => rfl) (j/2) b
  · by_cases he : j = 2*x.length
    · rw [List.getElem?_append_left (by omega), he, codeWord_end]
      simp [pairSlot, Expr.eval]
    · rw [List.getElem?_append_right (by omega), hl]
      simpa only [pairSlot, ite_eq_right h, ite_eq_right he] using
        slotExpr_eval Sum.inr _ y hy (fun _ => rfl) _ b

private theorem pairSlot_size {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) :
    (pairSlot (W₁ := W₁) (W₂ := W₂) k j b).size = 1 := by
  unfold pairSlot
  split_ifs <;> simp [Expr.size, slotExpr_size]

/-- Framing agrees bit for bit with the actual variable-length serialization. -/
theorem pairCodeFrame_correct {W₁ W₂ Wout : ℕ} (x y : List Bool)
    (hx : x.length ≤ W₁) (hy : y.length ≤ W₂) :
    (pairCodeFrame W₁ W₂ Wout).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      padded Wout (pairCode id id (x,y)) := by
  let u := Sum.elim (padded W₁ x) (padded W₂ y)
  have hi : (Frame.initial id).eval u = u := funext fun _ => by simp
  funext o
  change ((Frame.initial id).step pairOutput).eval u o = _
  rw [Frame.step_eval, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [pairOutput, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    Expr.eval, Bool.and_eq_true, u, atLength_eval x y hx, decide_eq_true_eq,
    padded, pairCode, id_eq]
  constructor
  · rintro ⟨k,hk,hv⟩
    rw [hk,pairSlot_eval x y hx hy] at hv
    exact hv
  · intro h
    refine ⟨⟨x.length, by omega⟩,rfl,?_⟩
    rw [pairSlot_eval x y hx hy]
    exact h

/-- Each one-hot output slot uses a linear scan of the first-field width. -/
theorem pairCodeFrame_size (W₁ W₂ Wout : ℕ) :
    (pairCodeFrame W₁ W₂ Wout).size ≤ 30 * Wout * (W₁+1) := by
  have h (o : Slots Wout) : (pairOutput (W₁ := W₁) (W₂ := W₂) o).size ≤ 10*(W₁+1) := by
    unfold pairOutput
    apply (Expr.size_disjoin_le _ 6 ?_).trans
    · simp; omega
    · intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size, pairSlot_size]
      have h := atLength_size (W₁ := W₁) (W₂ := W₂) k.val
      omega
  apply (Frame.step_size_le (Frame.initial id) _ _ h).trans
  simp [Slots]
  nlinarith

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting RationalHitting.StackLanguage
open VPVNP.VerifierNetwork (Frame)
open ParseBatchSort ParseBatchCounts

/-- Numeric pairing produces exactly the pair accepted by the arithmetic programs. -/
theorem numericPairFrame_correct {w : ℕ} (W : ℕ) (x y : Fin w → Bool) :
    (numericPairFrame w W).eval (Sum.elim x y) =
      padded W (pairCode Nat.bits Nat.bits (value x,value y)) := by
  let a := (value x).bits
  let b := (value y).bits
  have hx : (Frame.initial Sum.inl).eval (Sum.elim x y) = x := funext fun _ => by simp
  have hy : (Frame.initial Sum.inr).eval (Sum.elim x y) = y := funext fun _ => by simp
  have hp : (Crossing.parallelFrame ((natEncodeFrame w).subst (Frame.initial Sum.inl))
      ((natEncodeFrame w).subst (Frame.initial Sum.inr))).eval (Sum.elim x y) =
      Sum.elim (padded w a) (padded w b) := by
    funext i
    cases i <;> simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr,
      Frame.subst_eval, hx, hy, natEncodeFrame_correct, Sum.elim_inl, Sum.elim_inr, a, b]
  funext i
  rw [numericPairFrame, Frame.subst_eval, hp]
  exact congrFun (pairCodeFrame_correct (Wout := W) a b
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt x))
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt y))) i

/-- Serialization and pairing together cost at most quadratically many gates. -/
theorem numericPairFrame_size (w W : ℕ) :
    (numericPairFrame w W).size ≤ 24*w*(w+1) + 30*W*(w+1) := by
  simp only [numericPairFrame, Frame.subst_size, Crossing.parallelFrame_size,
    Frame.initial_size, zero_add]
  have h := natEncodeFrame_size w
  have hp := pairCodeFrame_size w w W
  nlinarith only [h,hp]

/-- A fixed two-input binary stack procedure becomes a polynomial-size
numerical Boolean frame when its answer fits the output word. -/
theorem binaryProcedureFrames {op : ℕ × ℕ → ℕ}
    (p : Procedure (pairCode Nat.bits Nat.bits) Nat.bits op)
    (fits : ∀ (w : ℕ) (x y : Fin w → Bool), op (value x,value y) < 2^(2*w)) :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = op (value x,value y) := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let wb : TimeBound := 3*TimeBound.variable
  let budget : TimeBound := 114*TimeBound.variable^2 +
    .const c * (wb + p.bound.comp wb + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,?_⟩
  intro w
  let W := 3*(w+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let out : Slots (2*w) → Slots W := fun i => (i.1.castLE (by dsimp [W]; omega), i.2)
  refine ⟨(natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W)), ?_, ?_⟩
  · simp only [Frame.subst_size, Frame.select_size, natDecodeFrame_size, Nat.add_zero]
    have hp := numericPairFrame_size w W
    have hsum : (numericPairFrame w W).size ≤ 114*(w+1)^2 := by dsimp [W] at hp; nlinarith
    apply (Nat.add_le_add hsum (hc W (p.bound.eval W))).trans
    simpa only [budget,wb,W,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_comp]
      using hg (w+1) (by omega)
  · intro x y
    let pair := (value x,value y)
    have hx : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    have hy : (value y).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt y)
    have hpair : (pairCode Nat.bits Nat.bits pair).length+1 ≤ W := by
      simp only [pair,pairCode_length,W]; omega
    obtain ⟨t,ht,he⟩ := p.correct pair
    have sim := programFrame_correct p.program p.input p.output he (W := W)
      (by omega) (ht.trans (p.bound.monotone hpair))
    have hout : ((f.select out).subst (numericPairFrame w W)).eval (Sum.elim x y) =
        padded (2*w) (op pair).bits := by
      funext i
      rw [Frame.subst_eval, Frame.select_eval, numericPairFrame_correct]
      exact congrFun sim (out i)
    let result : Fin (2^(2*w)) := ⟨op pair,fits w x y⟩
    have hd := natDecodeFrame_correct result
    have hn : ((natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W))).eval
        (Sum.elim x y) = (numberWords (2*w)).symm result := by
      funext j
      rw [Frame.subst_eval,hout]
      exact congrFun hd j
    rw [hn, value_encode]

/-- An exact full-width product of two numerical words computed by a shared
Boolean frame of polynomial size, uniformly in the input word width. -/
theorem multiplicationFrames :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = value x * value y := by
  apply binaryProcedureFrames Procedure.binaryMul
  intro w x y
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) (value_lt y)

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

private theorem zeros (k : ℕ) : value (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [value] using ih

private theorem extended_value (s : ℕ) (i : I) (x : I × Fin s → Bool) :
    wordValue x (extended s i) = value (fun j => x (i,j)) := by
  have h := prepend_map (StatementCircuit.Expr.eval x)
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  exact (congrArg value h).trans (by simp [value_prepend, Function.comp_def, StatementCircuit.Expr.eval, zeros])

private theorem extended_size (s : ℕ) (i : I) (j : Fin (sumBits I s)) : (extended s i j).size = 1 := by
  let h := prepend_map StatementCircuit.Expr.size
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (Nat.clog 2 (Fintype.card I+1)) => ())
    (fun _ : Fin s => ())
  exact congrFun (h.trans he.symm) j

theorem sumFrame_size (I : Type*) [Fintype I] (s : ℕ) :
    (sumFrame I s).size ≤ queryCost (batchBits I Unit) 0 (sumBits I s) := by
  simp only [sumFrame, Frame.select_size]
  simpa only [queryCost, batchBits, Nat.mul_one] using queries_size (layout I Unit)
    (fun _ (j : Fin 0) => j.elim0) (extended s) (fun _ (j : Fin 0) => j.elim0) 1 le_rfl
    (fun _ j => j.elim0) (fun i j => (extended_size s i j).le) (fun _ j => j.elim0)

/-- The summation circuit is exact for every input assignment. -/
theorem sumFrame_value (I : Type*) [Fintype I] (s : ℕ) (x : I × Fin s → Bool) :
    value ((sumFrame I s).eval x) = ∑ i, value (fun j => x (i,j)) := by
  have cap : (∑ i : I, value (fun j => x (i,j))) < 2^(sumBits I s) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (value_lt (fun j => x (i,j))).le)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    apply h.trans_lt
    rw [sumBits, pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)) (Nat.two_pow_pos s)
  let keys := fun (_ : I) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  let qs := fun (_ : Unit) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  have hzero (f : Fin 0 → Expr (I × Fin s)) : wordValue x f = 0 := rfl
  have hfit (a : ℕ) : (∑ i, if wordValue x (keys i) = a then wordValue x (extended s i) else 0) < 2^(sumBits I s) := by
    by_cases ha : a = 0
    · simpa only [hzero, ha, ite_true, extended_value] using cap
    · simp [hzero, Ne.symm ha]
  have h := queries_value (layout I Unit) keys (extended s) qs x hfit ()
  have he : (sumFrame I s).eval x = fun j => (queries (layout I Unit) keys (extended s) qs).eval x ((),j) :=
    funext fun j => Frame.select_eval _ _ _ _
  rw [he, h]
  simp only [hzero, ite_true, extended_value]

/-- One independent full-width multiplication per lane, followed by the exact shared sum. -/
theorem dotFrames :
    ∃ C e : ℕ, ∀ (I : Type*) [Fintype I] (w : ℕ),
      ∃ f : Frame (I × (Fin w ⊕ Fin w)) (Fin (sumBits I (2*w))),
        f.size ≤ 1 + Fintype.card I*(C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)) ∧
        ∀ x, value (f.eval x) = ∑ i, value (fun j => x (i,.inl j)) * value (fun j => x (i,.inr j)) := by
  obtain ⟨C,e,mult⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,?_⟩
  intro I inst w
  obtain ⟨f,hf,he⟩ := mult w
  let row (i : I) : Frame (I × (Fin w ⊕ Fin w)) (Fin (2*w)) := f.subst (Frame.initial (fun j => (i,j)))
  obtain ⟨all,ha,hw⟩ := Crossing.exists_parallelFrames (out := fun _ : I => Fin (2*w)) row
  let product := all.select fun ij : I × Fin (2*w) => ⟨ij.1,ij.2⟩
  refine ⟨(sumFrame I (2*w)).subst product, ?_, ?_⟩
  · simp only [row, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
    simp only [Frame.subst_size, product, Frame.select_size]
    exact Nat.add_le_add (ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _)) (sumFrame_size ..)
  · intro x
    have hval : ((sumFrame I (2*w)).subst product).eval x = (sumFrame I (2*w)).eval (product.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hval, sumFrame_value]
    apply Finset.sum_congr rfl
    intro i _
    have hz : (Frame.initial (fun j : Fin w ⊕ Fin w => (i,j))).eval x =
        Sum.elim (fun j => x (i,.inl j)) (fun j => x (i,.inr j)) := by
      funext j
      cases j <;> simp
    simpa only [product, Frame.select_eval, hw, row, Frame.subst_eval, hz] using
      he (fun j => x (i,.inl j)) (fun j => x (i,.inr j))

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate.Word

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ I : Type*} [Fintype σ] [Fintype I] {w a : ℕ}

private theorem repack (v : Fin (w+a) → Bool) : prepend (v ∘ highPin w) (v ∘ lowPin a) = v := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    simpa [prepend, highPin, lowPin, Function.comp_def] using congrFun (ih (v ∘ Fin.succ)) i

/-- Discarding the high field computes reduction modulo the low word capacity. -/
theorem low_value (v : Fin (w+a) → Bool) :
    value (v ∘ lowPin a) = value v % 2^w := by
  have he := congrArg value (repack v)
  rw [value_prepend] at he
  rw [← he, Nat.mul_comm _ (2^w), Nat.mul_add_mod, Nat.mod_eq_of_lt (value_lt _)]

private theorem cast_value {s t : ℕ} (h : s=t) (v : Fin t → Bool) : value (v ∘ Fin.cast h) = value v := by
  subst t
  rfl

theorem trim_value {s : ℕ} (h : w ≤ s) (f : Frame σ (Fin s)) (x : σ → Bool) :
    value ((trim h f).eval x) = value (f.eval x) % 2^w := by
  let eq : w+(s-w)=s := by omega
  let v := f.eval x ∘ Fin.cast eq
  have hbit : (trim h f).eval x = v ∘ lowPin (s-w) := by
    funext j
    exact Frame.select_eval _ _ _ _
  rw [hbit, low_value, cast_value]

private theorem add_value (x : Fin w ⊕ Fin w → Bool) :
    wordValue x (addExpr w) = (value (x ∘ Sum.inl) + value (x ∘ Sum.inr)) % 2^w := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inl j)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun j => .input (.inr j)
  have h := sumWord_value_carry x false a b
  change ((carryWord false a b).eval x).toNat*2^w + wordValue x (addExpr w) =
    value (x ∘ Sum.inl) + value (x ∘ Sum.inr) + 0 at h
  rw [Nat.add_zero] at h
  rw [← h, Nat.mul_comm _ (2^w), Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

namespace Formula

omit [Fintype I] in
/-- Reducing all field inputs before arithmetic preserves the final residue. -/
theorem eval_mod (p : Formula I) (x : I → ℕ) (m : ℕ) :
    p.eval (fun i => x i % m) % m = p.eval x % m := by
  induction p with
  | var i => simp [eval]
  | num n => rfl
  | add a b ha hb =>
    simp only [eval]
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
  | mul a b ha hb =>
    simp only [eval]
    rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-- The compiled expression gives the exact residue for every input, even if a subexpression overflows. -/
theorem compile_value (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w)))
    (hm : ∀ x y, value (mul.eval (Sum.elim x y)) = value x * value y)
    (p : Formula I) (z : I × Fin w → Bool) :
    value ((p.compile mul).eval z) = p.eval (fun i => value (fun j => z (i,j))) % 2^w := by
  induction p with
  | var i =>
    have hz : (Frame.initial (fun j : Fin w => (i,j))).eval z = fun j => z (i,j) := funext (Frame.initial_eval _ _)
    simp [compile, hz, eval, Nat.mod_eq_of_lt (value_lt _)]
  | num n =>
    change value (fun j => ((Frame.initial id).step _).eval z j) = n%2^w
    simp only [Frame.step_eval, fixed, StatementCircuit.Expr.eval, ParseBatchCounts.value_encode]
  | add a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have h := add_value t
    simp only [t, Function.comp_def, Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, ha, hb] at h
    change value (fun j => ((Formula.add a b).compile mul).eval z j) = _
    simpa only [compile, Frame.step_eval, wordValue, eval, Nat.add_mod_mod, Nat.mod_add_mod] using h
  | mul a b ha hb =>
    let t := (Crossing.parallelFrame (a.compile mul) (b.compile mul)).eval z
    have he : t = Sum.elim ((a.compile mul).eval z) ((b.compile mul).eval z) := by
      funext j
      cases j <;> simp [t]
    have hz : ((Formula.mul a b).compile mul).eval z = (trim (by omega : w ≤ 2*w) mul).eval t :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hz, trim_value, he, hm, ha, hb, Nat.mul_mod_mod, Nat.mod_mul_mod]
    rfl

/-- Word size times a local arithmetic cost bounds every node of a fixed expression. -/
theorem compile_size (mul : Frame (Fin w ⊕ Fin w) (Fin (2*w))) (p : Formula I) :
    (p.compile mul).size ≤ p.nodes * (mul.size + w*(16*w+22) + 1) := by
  induction p with
  | var i => simp [compile]
  | num n =>
    apply (Frame.step_size_le _ _ 1 (fun _ => le_rfl)).trans
    simp [nodes]
    nlinarith
  | add a b ha hb =>
    have h := Frame.step_size_le (Crossing.parallelFrame (a.compile mul) (b.compile mul)) (addExpr w) (16*w+22)
      (fun j => sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    exact h.trans (by simp only [nodes, Nat.add_mul, Nat.one_mul]; omega)
  | mul a b ha hb =>
    simp only [compile, trim, Frame.subst_size, Frame.select_size, Crossing.parallelFrame_size, nodes, Nat.add_mul, Nat.one_mul]
    omega

end Formula
end PackedDeckCandidate.Word

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateMoments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- One compiled frame returns all four moments, reduced to the installed working width. -/
theorem exists_moments :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (i : Fin m) (t : B),
      ∃ f : Frame (Input B G m w) (Fin 4 × Fin w), f.size ≤ momentCost G w C e ∧
        ∀ x l, value (fun j => f.eval x (l,j)) = moment x i t l % 2^w := by
  obtain ⟨C,e,hdot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w i t
  obtain ⟨dot,hd,he⟩ := hdot G w
  have hw : w ≤ sumBits G w := by simp [sumBits]
  have hw₂ : w ≤ sumBits G (2*w) := by dsimp [sumBits]; omega
  let single (p : Option (Fin m)) : Frame (Input B G m w) (Fin w) :=
    (Word.trim hw (sumFrame G w)).subst
      (Frame.initial (fun gj => .inl (p,t,gj.1,gj.2)))
  let src (a : G × (Fin w ⊕ Fin w)) : Input B G m w := .inl (some i,t,a.1, a.2.elim id id)
  let square := (Word.trim hw₂ dot).subst (Frame.initial src)
  let direct : Frame (Input B G m w) (Fin w) := Frame.initial (fun j => .inr (t,j))
  let fs : Fin 4 → Frame (Input B G m w) (Fin w) := ![direct,single none,single (some i),square]
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin 4 => Fin w) fs
  refine ⟨all.select (fun lj => ⟨lj.1,lj.2⟩), ?_, ?_⟩
  · simp only [Frame.select_size]
    apply hs.trans
    rw [Fin.sum_univ_four]
    change 1 + (direct.size + (single none).size + (single (some i)).size + square.size) ≤ _
    simp only [direct, single, square, Word.trim, Frame.subst_size, Frame.initial_size,
      Frame.select_size, zero_add, momentCost]
    have h := sumFrame_size G w
    omega
  · intro x l
    have sumval (p : Option (Fin m)) : value ((single p).eval x) = (∑ g, inputCounts x p t g) % 2^w := by
      let z := fun gj : G × Fin w => x (.inl (p,t,gj.1,gj.2))
      have hzin : (Frame.initial (fun gj : G × Fin w => Sum.inl (p,t,gj.1,gj.2))).eval x = z :=
        funext (Frame.initial_eval _ _)
      have hs' : (single p).eval x = (Word.trim hw (sumFrame G w)).eval z := by
        funext j
        simp only [single, Frame.subst_eval, hzin]
      rw [hs']
      exact (Word.trim_value hw (sumFrame G w) z).trans (congrArg (· % 2^w) (sumFrame_value G w z))
    have sqval : value (square.eval x) = (∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) % 2^w := by
      have hs' : square.eval x = (Word.trim hw₂ dot).eval
          ((Frame.initial src).eval x) := funext (Frame.subst_eval _ _ _)
      rw [hs', Word.trim_value, he]
      simp [Frame.initial_eval, src, inputCounts]
    simp only [Frame.select_eval, hv]
    fin_cases l
    · simpa [fs, direct, moment, meanNumerator] using (Nat.mod_eq_of_lt (value_lt (fun j => x (.inr (t,j))))).symm
    · exact sumval none
    · exact sumval (some i)
    · exact sqval

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CoverDeck
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H]
variable {m k w : ℕ}

omit [DecidableEq H] in
theorem part_size (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B) :
    (part (w := w) π index side i t).size ≤ queryCost (batchBits G H) k w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_).trans
  · simp [queryCost, batchBits]
  · intro h j
    cases side <;> exact le_rfl

/-- One translated or unshifted histogram, in the shared physical residue order. -/
theorem part_value [Mul H] (π : G → H) (index : H ↪ Fin (2^k)) (side : Bool) (i : Fin m) (t : B)
    (x : Input B G H m k w → Bool) (c : H)
    (haddr : ∀ v, translated x i v = (index (c*v)).val)
    (fits : ∀ v, histogram π (counts x side t) v < 2^w) (v : H) :
    value (fun j => (part π index side i t).eval x (v,j)) =
      histogram π (counts x side t) (if side then c*v else v) := by
  let vs (g : G) (j : Fin w) : Expr (Input B G H m k w) := .input (.inl (side,t,g,j))
  have src g : wordValue x (vs g) = counts x side t g := rfl
  have eq (h : H) : (∑ g, if (index (π g)).val = (index h).val then wordValue x (vs g) else 0) =
      histogram π (counts x side t) h := by
    simp [histogram, fiber, Finset.sum_filter, src, Fin.val_inj, index.injective.eq_iff]
  have hf (a : ℕ) : (∑ g, if wordValue x (fixed (index (π g))) = a then wordValue x (vs g) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨u,rfl⟩ := h
      exact (eq u).trans_lt (fits u)
    · have hn (g) : (index (π g)).val ≠ a := fun he => h ⟨π g,he⟩
      simp [hn]
  change value (fun j => (queries (layout G H) _ vs (queryWord index side i)).eval x (v,j)) = _
  rw [queries_value _ _ _ _ _ hf]
  have hq : wordValue x (queryWord index side i v) = (index (if side then c*v else v)).val := by
    cases side with
    | false => exact fixed_value x _
    | true => exact haddr v
  simp only [hq, fixed_value]
  exact eq _

variable [Group G] [Group H]

/-- For all input-dependent children, compute their integer numerators in independent output
words. Child and residue address wires from an earlier frame can be spliced in once. -/
theorem exists_scores_uniform :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H] (m k w : ℕ) (π : G →* H) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m × Fin (scoreBits B H w)),
        f.size ≤ 1 + m * childCost B G H k w C e ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, value (fun j => f.eval x (i,j)) = numerator π (counts x false) (counts x true) (child i) := by
  obtain ⟨C,e,dot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π index
  obtain ⟨d,hd,he⟩ := dot (B × H) w
  let hist (i : Fin m) (p : Bool × B) := part (w := w) (⇑π) index p.1 i p.2
  have hb (i : Fin m) := Crossing.exists_parallelFrames (out := fun _ : Bool × B => H × Fin w) (hist i)
  choose both hsize heval using hb
  let pick (p : (B × H) × (Fin w ⊕ Fin w)) : Σ _ : Bool × B, H × Fin w :=
    p.2.elim (fun j => ⟨(true,p.1.1),p.1.2,j⟩) (fun j => ⟨(false,p.1.1),p.1.2,j⟩)
  let one (i : Fin m) := d.subst ((both i).select pick)
  obtain ⟨all,hs,hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin (scoreBits B H w)) one
  refine ⟨all.select (fun p => ⟨p.1,p.2⟩), ?_, ?_⟩
  · have per (i : Fin m) : (one i).size ≤ childCost B G H k w C e := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (p : Bool × B) _ => part_size (w := w) (⇑π) index p.1 i p.2)
      change (∑ p : Bool × B, (hist i p).size) ≤ _ at h
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_id] at h
      simp only [one, Frame.subst_size, Frame.select_size, childCost]
      exact Nat.add_le_add ((hsize i).trans (Nat.add_le_add_left h _)) hd
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      hs.trans (Nat.add_le_add_left ht 1)
  · intro x child haddr fits i
    let z := ((both i).select pick).eval x
    have zout (j : Fin (scoreBits B H w)) : (all.select (fun p : Fin m × Fin (scoreBits B H w) => ⟨p.1,p.2⟩)).eval x (i,j) =
        d.eval z j := by simp only [Frame.select_eval, hv, one, Frame.subst_eval, z]
    simp only [zout, he, numerator, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro v _
    have left := part_value (⇑π) index true i t x (child i) (haddr i) (fits true t) v
    have right := part_value (⇑π) index false i t x (child i) (haddr i) (fits false t) v
    simp only [z, Frame.select_eval, pick, Sum.elim_inl, Sum.elim_inr, heval, hist]
    exact congrArg₂ Nat.mul left right

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckChoiceCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork CoverDeck

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- A real Boolean circuit produces the one-hot first minimizing child for the manuscript's
conditional score. The centered-array means can be arbitrary rational numbers per relative bin. -/
theorem exists_choices :
    ∃ C e : ℕ, ∀ (B : Type*) (G : Type*) (H : Type*)
      [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]
      (m k w : ℕ) (π : G →* H) (_ : Function.Surjective π) (index : H ↪ Fin (2^k)),
      ∃ f : Frame (Input B G H m k w) (Fin m),
        f.size ≤ 1 + m*childCost B G H k w C e + m*((15*scoreBits B H w+3)*m+1) ∧
        ∀ (x : Input B G H m k w → Bool) (child : Fin m → H) (base mean : B → ℚ),
          (∀ i v, translated x i v = (index (child i * v)).val) →
          (∀ side t v, histogram π (counts x side t) v < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun j => conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
              (fun t g => (counts x true t g : ℚ)) mean (child j)) = some i := by
  obtain ⟨C,e,h⟩ := exists_scores_uniform
  refine ⟨C,e,?_⟩
  intro B G H instB instG instH decH groupG groupH m k w π hπ index
  obtain ⟨score,hs,he⟩ := h B G H m k w π index
  refine ⟨(firstMin m (scoreBits B H w)).subst score, ?_, ?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hs (firstMin_size ..)
  · intro x child base mean haddr fits i
    rw [Frame.subst_eval, firstMin_eval]
    let a (j : Fin m) := numerator π (counts x false) (counts x true) (child j)
    let b (j : Fin m) := conditionalScore π (fun t g => (counts x false t g : ℚ) - base t)
        (fun t g => (counts x true t g : ℚ)) mean (child j)
    have ha : (fun l => value (fun d => score.eval x (l,d))) = a := funext (he x child haddr fits)
    rw [ha]
    change (List.finRange m).argmin a = some i ↔ (List.finRange m).argmin b = some i
    rw [argmin_congr a b (fun j l => (score_le_iff π hπ _ _ base mean (child j) (child l)).symm)]

omit [Fintype H] [DecidableEq H] [Group H] in
/-- Reading a flagged ordinal recovers exactly the selected child in the manuscript's list. -/
theorem chosen_child {m : ℕ} (child : Fin m → H) (s : H → ℚ) {i : Fin m}
    (h : (List.finRange m).argmin (s ∘ child) = some i) :
    chooseResidue s (List.ofFn child) = some (child i) := by
  simp only [chooseResidue, argmin_map, h, Option.map_some]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open ParseBatchSort ParseBatchVerifier VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m s : ℕ}

private theorem field_value (x : ScorePin m s → Bool) (i : Fin m) (neg : Bool) :
    wordValue x (field i neg) = channel x i neg := by
  simp [wordValue, field, value, channel, StatementCircuit.Expr.eval]

private theorem field_size (i : Fin m) (neg : Bool) (j : Fin (s+1)) : (field i neg j).size = 1 := by
  exact Fin.cases rfl (fun _ => rfl) j

private theorem cross_value (x : ScorePin m s → Bool) (i j : Fin m) :
    value (fun b => (cross m s).eval x ((i,j),b)) = channel x i false + channel x j true := by
  have hid : (Frame.initial (id : ScorePin m s → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [cross, Frame.step_eval, hid]
  change wordValue x (addWord _ _) = _
  have h₁ := value_lt (fun j : Fin s => x (i,false,j))
  have h₂ := value_lt (fun b : Fin s => x (j,true,b))
  rw [addWord_value, field_value, field_value]
  simp only [field_value, channel, pow_succ]
  omega

theorem compare_size (m s : ℕ) : (compare m s).size ≤
    m*m*(s+1)*(16*(s+1)+22) + m*((15*(s+1)+3)*m+1) := by
  have hs := Frame.step_size_le (Frame.initial (id : ScorePin m s → _))
    (fun ijb : (Fin m × Fin m) × Fin (s+1) => addWord (field ijb.1.1 false) (field ijb.1.2 true) ijb.2)
    (16*(s+1)+22) (fun ijb => sumWord_size_le false _ _ 1 (fun j => (field_size ..).le) (fun j => (field_size ..).le) ijb.2)
  change (cross m s).size ≤ _ at hs
  simp only [Frame.initial_size, zero_add, Fintype.card_fin, Fintype.card_prod] at hs
  have hb (i : Fin m) : (before (s := s) i).size ≤ (15*(s+1)+3)*m+1 := by
    apply every_size _ (15*(s+1)+2)
    intro j
    split <;> simp [StatementCircuit.Expr.size, leExpr_size]
  have hc := Frame.step_size_le (cross m s) before _ hb
  simpa only [compare, Fintype.card_fin] using hc.trans (Nat.add_le_add_right hs _)

/-- The hardware comparison agrees with the actual first minimum of any score function whose
weak order is that of the cross sums. -/
theorem compare_eval {S : Type*} [LinearOrder S] (x : ScorePin m s → Bool) (f : Fin m → S)
    (order : ∀ i j, channel x i false + channel x j true ≤ channel x j false + channel x i true ↔ f i ≤ f j)
    (i : Fin m) : (compare m s).eval x i = true ↔ (List.finRange m).argmin f = some i := by
  let z := (cross m s).eval x
  have val (i j : Fin m) : value (z ∘ (fun b => ((i,j),b))) = channel x i false + channel x j true := cross_value x i j
  have one (j : Fin m) : ((if j < i then StatementCircuit.Expr.not (leExpr (fun k => ((j,i),k)) (fun k => ((i,j),k)))
        else leExpr (fun k => ((i,j),k)) (fun k => ((j,i),k)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, val, order]
  rw [compare, Frame.step_eval]
  change (before i).eval z = true ↔ _
  simp only [before, every_eval, one, List.argmin_eq_some_iff, List.mem_finRange, true_and,
    true_implies, List.idxOf_finRange]
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

private theorem padded_le (U Q : Type*) [Fintype U] [Fintype Q] :
    2^(batchBits U Q) ≤ 2*(Fintype.card U + Fintype.card Q + 1) := by
  by_cases h : 0 < Fintype.card U + Fintype.card Q
  · exact (PackedHistogram.layout_size U Q h).le.trans (by omega)
  · have hz : Fintype.card U + Fintype.card Q = 0 := by omega
    simp [batchBits, hz]

/-- A per-child estimate linear in the tile counts, up to a polynomial in the input word
width and the logarithms of the batch lengths. The factor involving the number of relative
bins is fixed throughout the product-cover tower. -/
theorem childCost_le (B G H : Type*) [Fintype B] [Fintype G] [Fintype H] (k w C e : ℕ) :
    childCost B G H k w C e ≤
      2 + 600*Fintype.card B*(Fintype.card G+Fintype.card H+1)*(workBits B G H k w)^3 +
      Fintype.card B*Fintype.card H*C*(w+1)^e +
      2400*(Fintype.card B*Fintype.card H+2)*(workBits B G H k w)^3 := by
  let b₁ := batchBits G H
  let b₂ := batchBits (B × H) Unit
  let L := workBits B G H k w
  have h₁ : b₁+k+w+1 ≤ L := by simp [b₁, L, workBits]
  have hwidth : scoreBits B H w = 2*w+b₂ := by simp [sumBits, batchBits, b₂]
  have h₂ : b₂+0+scoreBits B H w+1 ≤ 2*L := by rw [hwidth]; dsimp [L,workBits,b₂]; omega
  have q₁ : queryCost b₁ k w ≤ (2*(Fintype.card G + Fintype.card H + 1))*(150*L^3) :=
    (queryCost_le ..).trans (Nat.mul_le_mul (padded_le G H)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)))
  have q₂ : queryCost b₂ 0 (scoreBits B H w) ≤
      (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3) := by
    apply (queryCost_le ..).trans
    apply Nat.mul_le_mul _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
    simpa only [Fintype.card_prod, Fintype.card_unit, Nat.add_assoc] using padded_le (B × H) Unit
  change 1 + (2*Fintype.card B)*queryCost b₁ k w +
    (1 + Fintype.card (B × H)*(C*(w+1)^e) + queryCost b₂ 0 (scoreBits B H w)) ≤ _
  calc
    _ ≤ 1 + (2*Fintype.card B)*((2*(Fintype.card G+Fintype.card H+1))*(150*L^3)) +
        (1 + Fintype.card (B × H)*(C*(w+1)^e) + (2*(Fintype.card B*Fintype.card H+2))*(150*(2*L)^3)) := by
      gcongr
    _ = _ := by simp only [Fintype.card_prod, L]; ring

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Sorting contributes a logarithmic-width polynomial per physical lane.
The estimate also covers the empty candidate list. -/
theorem meanCost_le (G : Type*) [Fintype G] (m w C e : ℕ) :
    let n := m * Fintype.card G + 1
    let b := Nat.clog 2 (n+1)
    meanCost G m w C e ≤ n*(2*w) + (1+n*(C*(w+1)^e)+2400*(n+1)*(b+w+1)^3) := by
  let I := Option (Fin m × G)
  let n := m * Fintype.card G + 1
  let b := Nat.clog 2 (n+1)
  have hn : Fintype.card I = n := by simp [I,n]
  have hb : batchBits I Unit = b := by simp [batchBits,hn,b]
  have hw : sumBits I (2*w) = 2*w+b := by simp [sumBits,hn,b]
  have hp : 2^b ≤ 2*(n+1) := by
    have hs := PackedHistogram.layout_size I Unit (by simp)
    simpa [b, hn] using hs.le
  have h₁ : b + 0 + (2*w+b) + 1 ≤ 2*(b+w+1) := by omega
  have hquery := (queryCost_le b 0 (2*w+b)).trans
    (Nat.mul_le_mul hp (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left h₁ 3)))
  have he : queryCost b 0 (2*w+b) ≤ 2400*(n+1)*(b+w+1)^3 := by
    exact hquery.trans_eq (by ring)
  change Fintype.card I*(2*w) + (1+Fintype.card I*(C*(w+1)^e)+
    queryCost (batchBits I Unit) 0 (sumBits I (2*w))) ≤ _
  rw [hn,hb,hw]
  exact Nat.add_le_add_left (Nat.add_le_add_left he _) _

/-- Compute all updated bin numerators simultaneously. The word width is
shared with the finite-candidate score and sufficient final range implies
exact output for each bin. -/
theorem numeratorFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (B × Fin w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        ∀ (x : Input B G m w → Bool) (b : B),
          value (fun j => f.eval x (b,j)) = nextNumerator pnum x b % 2^w := by
  obtain ⟨C,e,makeDot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  let I := Option (Fin m × G)
  let weight : I → Fin (2^w)
    | none => ⟨1,one_lt_pow₀ (by decide) (by omega)⟩
    | some p => ⟨pnum p.1,hp p.1⟩
  let raw (b : B) : I → Fin w → Input B G m w
    | none, j => .inr (b,j)
    | some p, j => .inl (some p.1,b,p.2,j)
  let pin (b : B) (z : I × (Fin w ⊕ Fin w)) : Expr (Input B G m w) :=
    z.2.elim (fun j => .const ((numberWords w).symm (weight z.1) j)) (fun j => .input (raw b z.1 j))
  let pins (b : B) := (Frame.initial id).step (pin b)
  obtain ⟨dot,hs,heval⟩ := makeDot I w
  have hwidth : w ≤ sumBits I (2*w) := by dsimp [sumBits]; omega
  let one (b : B) := Word.trim hwidth (dot.subst (pins b))
  have hpin (b : B) : (pins b).size ≤ Fintype.card I*(2*w) := by
    have h := Frame.step_size_le (Frame.initial id) (pin b) 1 (fun p => by rcases p with ⟨i,j|j⟩ <;> rfl)
    simpa [pins,two_mul] using h
  have hsize (b : B) : (one b).size ≤ meanCost G m w C e := by
    simpa only [one,Word.trim,Frame.select_size,Frame.subst_size,meanCost] using Nat.add_le_add (hpin b) hs
  have hval (x : Input B G m w → Bool) (b : B) :
      value ((one b).eval x) = nextNumerator pnum x b % 2^w := by
    rw [show value ((one b).eval x) = value ((dot.subst (pins b)).eval x) % 2^w from Word.trim_value ..]
    have hd : (dot.subst (pins b)).eval x = dot.eval ((pins b).eval x) :=
      funext (Frame.subst_eval dot (pins b) x)
    rw [hd,heval]
    have hleft (i : I) : (fun j => (pins b).eval x (i,Sum.inl j)) = (numberWords w).symm (weight i) := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    have hright (i : I) : (fun j => (pins b).eval x (i,Sum.inr j)) = x ∘ raw b i := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    simp_rw [hleft,value_encode,hright]
    congr 1
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [weight,raw,one_mul,nextNumerator,weighted,Finset.mul_sum,inputCounts,meanNumerator,Function.comp_def]
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) one
  let f := all.select fun p : B × Fin w => ⟨p.1,p.2⟩
  refine ⟨f,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hsize b)
    simpa [f] using ha.trans (Nat.add_le_add_left h 1)
  · intro x b
    have hrow : (fun j => f.eval x (b,j)) = (one b).eval x := by funext j; simp [f,hal]
    rw [hrow,hval]

/-- Retain the physical count banks and replace the old numerator by the
updated one. The finite-candidate comparison accepts this output directly. -/
theorem updateFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (Input B G m w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        (∀ x j, f.eval x (.inl j) = x (.inl j)) ∧
        ∀ x b, nextNumerator pnum x b < 2^w → meanNumerator (f.eval x) b = nextNumerator pnum x b := by
  obtain ⟨C,e,h⟩ := numeratorFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  obtain ⟨f,hs,hval⟩ := h B G m w hw pnum hp
  let out := f.withInput.select (Sum.elim (fun j => .inl (.inl j)) Sum.inr)
  refine ⟨out,by simpa [out] using hs,fun _ _ => by simp [out],?_⟩
  intro x b hb
  have he : (fun j => out.eval x (.inr (b,j))) = (fun j => f.eval x (b,j)) := by funext j; simp [out]
  rw [meanNumerator,he,hval,Nat.mod_eq_of_lt hb]

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateScore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

private theorem scalar_nodes (D n : ℕ) (neg : Bool) : (scalar D n neg).nodes ≤ 9 := by
  cases neg <;> simp [scalar, Word.Formula.nodes]

/-- All scalar charge circuits use the same constants, independent of the group and candidate list. -/
theorem scalarFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ)
      (i : Fin m) (neg : Bool) (t : B),
      ∃ f : Frame (Input B G m w) (Fin w), f.size ≤ scalarCost G w C e M z ∧
        ∀ x, value (f.eval x) = charge D x i neg t % 2^w := by
  obtain ⟨C,e,hfields⟩ := exists_moments
  obtain ⟨M,z,hmul⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D i neg t
  obtain ⟨fields,hf,he⟩ := hfields B G m w i t
  obtain ⟨mul,hs,hm⟩ := hmul w
  let p := scalar D (Fintype.card G) neg
  refine ⟨(p.compile mul).subst fields, ?_, ?_⟩
  · rw [Frame.subst_size]
    apply Nat.add_le_add hf
    apply (p.compile_size mul).trans
    apply Nat.mul_le_mul (scalar_nodes ..)
    omega
  · intro x
    have hw : ((p.compile mul).subst fields).eval x = (p.compile mul).eval (fields.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hw, p.compile_value _ hm]
    have hfield : (fun l => value (fun j => fields.eval x (l,j))) = fun l => moment x i t l % 2^w :=
      funext (he x)
    rw [hfield, p.eval_mod]
    rfl

/-- The accumulated wide channels give the two exact integer numerators. -/
theorem scoreFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ),
      ∃ f : Frame (Input B G m w) (ScorePin m (sumBits B w)),
        f.size ≤ 1 + m*2*channelCost B G w C e M z ∧
        ∀ x, (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i neg, channel (f.eval x) i neg =
            if neg then negative (meanNumerator x) (inputCounts x (some i))
            else positive D (inputCounts x none) (inputCounts x (some i)) := by
  obtain ⟨C,e,M,z,h⟩ := scalarFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D
  choose sf hsize he using h B G m w D
  have per (ij : Fin m × Bool) := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) (sf ij.1 ij.2)
  choose terms ht hb using per
  let out (ij : Fin m × Bool) :=
    (sumFrame B w).subst ((terms ij).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩))
  obtain ⟨all,ha,hval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m × Bool => Fin (sumBits B w)) out
  let names (p : ScorePin m (sumBits B w)) : Σ _ : Fin m × Bool, Fin (sumBits B w) := ⟨(p.1,p.2.1),p.2.2⟩
  refine ⟨all.select names, ?_, ?_⟩
  · have hc (ij : Fin m × Bool) : (out ij).size ≤ channelCost B G w C e M z := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hsize ij.1 ij.2 t)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hh
      simp only [out, Frame.subst_size, Frame.select_size, channelCost]
      exact Nat.add_le_add ((ht ij).trans (Nat.add_le_add_left hh 1)) (sumFrame_size ..)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun ij _ => hc ij)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_id] using ha.trans (Nat.add_le_add_left hh 1)
  · intro x fits i neg
    let y := ((terms (i,neg)).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩)).eval x
    have hs : channel ((all.select names).eval x) i neg = value ((sumFrame B w).eval y) := by
      apply congrArg value
      funext j
      simp only [Frame.select_eval, names, hval, out, Frame.subst_eval, y]
    have hy (t : B) : value (fun j => y (t,j)) = charge D x i neg t := by
      have hh := he i neg t x
      rw [Nat.mod_eq_of_lt (fits i neg t)] at hh
      simpa only [y, Frame.select_eval, hb] using hh
    rw [hs, sumFrame_value]
    simp only [hy]
    cases neg <;> rfl

/-- A full deterministic finite-candidate comparison chooses the first minimum of the exact
unconditioned rational increment, including the candidate-dependent squared norm. -/
theorem exists_choice :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] [Group G]
      (m w D : ℕ) (_ : 0 < D),
      ∃ f : Frame (Input B G m w) (Fin m),
        f.size ≤ 1 + m*2*channelCost B G w C e M z +
          m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1) ∧
        ∀ x (base mean : B → ℚ), (∀ t, (D:ℚ)*(base t+mean t) = meanNumerator x t) →
          (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun l => uniformScore (inputCounts x none) (inputCounts x (some l)) base mean) = some i := by
  obtain ⟨C,e,M,z,h⟩ := scoreFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG groupG m w D hd
  obtain ⟨f,hf,he⟩ := h B G m w D
  refine ⟨(compare m (sumBits B w)).subst f, ?_, ?_⟩
  · rw [Frame.subst_size]
    simpa only [Nat.add_assoc] using Nat.add_le_add hf (compare_size m (sumBits B w))
  · intro x base mean ht fits i
    rw [Frame.subst_eval]
    apply compare_eval
    intro j l
    simp only [he x fits, ite_false, ite_true, Bool.false_eq_true]
    exact (score_le_iff D hd (meanNumerator x) (inputCounts x none) (inputCounts x (some j))
      (inputCounts x (some l)) base mean ht).symm

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

variable {B G : Type*} [Fintype G] {m w : ℕ}

private theorem sum_bound (f : G → ℕ) (K : ℕ) (hk : ∀ g, f g ≤ K) : (∑ g, f g) ≤ Fintype.card G*K := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hk g)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using h

/-- The capacity needed in the score circuit follows from the magnitude of the raw counts and
the common-denominator numerators. -/
theorem charge_fits (D K L : ℕ) (x : Input B G m w → Bool)
    (counts_le : ∀ p t g, inputCounts x p t g ≤ K) (mean_le : ∀ t, meanNumerator x t ≤ L)
    (width : choiceBits (Fintype.card G) D K L ≤ w) (i : Fin m) (neg : Bool) (t : B) :
    charge D x i neg t < 2^w := by
  let n := Fintype.card G
  have h (p) := sum_bound (inputCounts x p t) K (counts_le p t)
  have hs := sum_bound (fun g => inputCounts x (some i) t g * inputCounts x (some i) t g)
    (K*K) (fun g => Nat.mul_le_mul (counts_le _ _ g) (counts_le _ _ g))
  have hc : charge D x i neg t ≤ K + L + 3*D*n^2*K^2 + 2*n^2*L*K := by
    cases neg with
    | false =>
      change D*n*(∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) +
        2*D*(∑ g, inputCounts x none t g)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ D*n*(n*(K*K)) + 2*D*(n*K)*(n*K) := Nat.add_le_add (Nat.mul_le_mul_left _ hs)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (h none)) (h (some i)))
        _ = 3*D*n^2*K^2 := by ring
        _ ≤ _ := by omega
    | true =>
      change 2*n*(meanNumerator x t)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ 2*n*L*(n*K) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mean_le t)) (h _)
        _ = 2*n^2*L*K := by ring
        _ ≤ _ := by omega
  exact (lt_of_le_of_lt hc Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right (by decide) width)

/-- Input fields are representable at the same working width. -/
theorem fields_fit (N D K L : ℕ) :
    K < 2^choiceBits N D K L ∧ L < 2^choiceBits N D K L := by
  have h : K + L + 3*D*N^2*K^2 + 2*N^2*L*K < 2^choiceBits N D K L := Nat.lt_log2_self
  omega

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckWeightedChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore
open VPVNP.VerifierNetwork (Frame)

/-- Positive common-denominator weights specialize the mean updater and
score network to the given distribution. The gate constants are independent
of the finite index types, weights, cover size, and working width. -/
theorem weightedChoice_frames :
    ∃ U t C e M z : ℕ, ∀ (m : ℕ) (prob : Fin m → ℚ) (_ : ∀ c, 0 ≤ prob c) (_ : ∑ c, prob c = 1),
      ∃ P : ℕ, 0 < P ∧ ∀ (B G : Type) [Fintype B] [Fintype G] [Group G] (w : ℕ), P < 2^w →
      ∃ f : Frame (Input B G m w) (Input B G m w ⊕ Fin m),
        f.size ≤ candidateCost B G m w U t C e M z ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x (.inl j)) ∧
        ∀ (x : Input B G m w → Bool) (base : B → ℚ) (K A : ℕ),
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = meanNumerator x b) →
          (∀ b, meanNumerator x b ≤ A) →
          (∀ s b g, inputCounts x s b g ≤ K) →
          choiceBits (Fintype.card G) (P * Fintype.card G) K (A+P*(Fintype.card G*K)) ≤ w →
          let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * (base b + μ b) =
            meanNumerator (f.eval x ∘ Sum.inl) b) ∧
          ∀ i, f.eval x (.inr i) = true ↔ (List.finRange m).argmin
            (fun j => uniformScore (inputCounts x none) (inputCounts x (some j)) base μ) = some i := by
  obtain ⟨U,t,makeUpdate⟩ := updateFrames
  obtain ⟨C,e,M,z,makeChoice⟩ := exists_choice
  refine ⟨U,t,C,e,M,z,?_⟩
  intro m prob hn hsum
  obtain ⟨P,pnum,hP,hnum,hprob,hmax⟩ := common_probability_denominator prob hn hsum
  refine ⟨P,hP,?_⟩
  intro B G instB instG groupG w hwidth
  have hw : 0 < w := by cases w with | zero => simp at hwidth; omega | succ _ => omega
  let n := Fintype.card G
  let D := P*n
  have hD : 0 < D := Nat.mul_pos hP Fintype.card_pos
  obtain ⟨upd,hu,bank,hup⟩ := makeUpdate B G m w hw pnum (fun c => (hmax c).trans_lt hwidth)
  obtain ⟨select,hs,hselect⟩ := makeChoice B G m w D hD
  let f := select.withInput.subst upd
  refine ⟨f,by simpa [f,candidateCost] using Nat.add_le_add hu hs,?_,?_⟩
  · intro x j
    simp [f,bank]
  · intro x base K A hbase hold hcount hbits
    let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
    let L := A+P*(n*K)
    let y := upd.eval x
    have hcounts (s : Option (Fin m)) : inputCounts y s = inputCounts x s := by
      funext b g
      simp [y,inputCounts,bank]
    have htotal (c : Fin m) (b : B) : ∑ g, inputCounts x (some c) b g ≤ n*K := by
      simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun g _ => hcount (some c) b g)
    have hnext (b : B) : nextNumerator pnum x b ≤ L := by
      apply Nat.add_le_add (hold b)
      simpa [hnum] using weighted_le pnum (fun c => inputCounts x (some c)) b (fun c => htotal c b)
    have hfit : L < 2^w := (fields_fit n D K L).2.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    have hnum' (b : B) : meanNumerator y b = nextNumerator pnum x b := hup x b ((hnext b).trans_lt hfit)
    have hscale (b : B) : (D : ℚ)*(base b+μ b) = meanNumerator y b := by
      rw [hnum']
      exact scaled_update hP hprob (fun c => inputCounts x (some c)) (meanNumerator x) base hbase b 1
    have hcharge : ∀ i neg b, charge D y i neg b < 2^w :=
      charge_fits D K L y (fun s b g => by rw [hcounts]; exact hcount s b g)
        (fun b => (hnum' b).le.trans (hnext b)) hbits
    have hfirst : f.eval x ∘ Sum.inl = y := by funext i; simp [f,y]
    refine ⟨fun b => by rw [hfirst]; exact hscale b,?_⟩
    intro i
    simpa [f,y,hcounts] using hselect y base μ hscale hcharge i

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckCandidateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

private theorem sumCost_le (U : Type*) [Fintype U] (s L : ℕ)
    (hl : batchBits U Unit + sumBits U s + 1 ≤ 2*L) :
    queryCost (batchBits U Unit) 0 (sumBits U s) ≤ 2400*(Fintype.card U+2)*L^3 := by
  have hp := PackedHistogram.layout_size U Unit (by simp)
  have hb : 2^batchBits U Unit ≤ 2*(Fintype.card U+2) := by
    change 2^(Nat.clog 2 (Fintype.card U + Fintype.card Unit)) ≤ _
    simp only [Fintype.card_unit] at hp ⊢
    omega
  calc
    _ ≤ 2^batchBits U Unit * (150*(batchBits U Unit+0+sumBits U s+1)^3) := queryCost_le ..
    _ ≤ (2*(Fintype.card U+2)) * (150*(2*L)^3) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using hl) _))
    _ = _ := by ring

/-- The per-channel gate count is linear in tile volume times a polynomial in count width and
logarithmic index width, for fixed relative bin count. -/
theorem channelCost_le (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :
    let L := workBits B G w
    channelCost B G w C e M z ≤
      1 + Fintype.card B * (2 + 7200*(Fintype.card G+2)*L^3 + Fintype.card G*(C*(w+1)^e) +
        9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by
  intro L
  have hg (s : ℕ) (hs : s ≤ 2*w) : batchBits G Unit + sumBits G s + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have hb : batchBits B Unit + sumBits B w + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have h₁ := sumCost_le G w L (hg w (by omega))
  have h₂ := sumCost_le G (2*w) L (hg _ le_rfl)
  have h₃ := sumCost_le B w L hb
  unfold channelCost scalarCost momentCost
  calc
    _ ≤ 1 + Fintype.card B * (2 + 2*(2400*(Fintype.card G+2)*L^3) + Fintype.card G*(C*(w+1)^e) +
        2400*(Fintype.card G+2)*L^3 + 9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by gcongr
    _ = _ := by ring

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckGreedy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

private theorem product_reduce_self (q l : ℕ) (x : Fin q → Deck l) :
    productReduction q (le_rfl : l ≤ l) x = x := by
  funext i
  change deckReduction le_rfl (x i) = x i
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (x i)
  rw [← hg]
  rfl

private theorem self_mean (q l : ℕ) (f : (Fin q → Deck l) → ℚ) (x : Fin q → Deck l) :
    CoverDeck.residueMean (productReduction q (le_rfl : l ≤ l)) f x = f x := by
  have he : CoverDeck.fiber (productReduction q (le_rfl : l ≤ l)) x = {x} := by
    ext y
    simp [CoverDeck.fiber,product_reduce_self]
  simp [CoverDeck.residueMean,CoverDeck.histogram,he]

private theorem resolve_mean {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d)
    (k : ℕ) (hk : d+k ≤ l) :
    ∃ v, refineDigits q d l prior candidate mean start k hk = some v ∧
      CoverDeck.residueMean (productReduction q hk) (CoverDeck.increment prior candidate mean) v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ l by omega))
        (CoverDeck.increment prior candidate mean) start := by
  induction k with
  | zero => exact ⟨start,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,hprior⟩ := ih (by omega)
    have hlist (w) : w ∈ digitChildren q (d+k) v ↔
        productReduction q (Nat.le_succ (d+k)) w = v := by
      simp [digitChildren,CoverDeck.fiber]
    obtain ⟨u,hu,_,hule⟩ := choose_product_digit q (d+k) l hk prior candidate mean
      v (digitChildren q (d+k) v) hlist
    exact ⟨u, by rw [refineDigits,hv,Option.bind_some]; exact hu, hule.trans hprior⟩

/-- Resolving every remaining digit returns an actual translation whose
unconditional increment in the selected placement meets the original
conditional bound. -/
theorem refineDigits_complete {B : Type*} [Fintype B] (q d k : ℕ)
    (prior candidate : B → (Fin q → Deck (d+k)) → ℚ) (mean : B → ℚ)
    (start : Fin q → Deck d) :
    ∃ v, refineDigits q d (d+k) prior candidate mean start k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ d+k by omega))
        (CoverDeck.increment prior candidate mean) start := by
  obtain ⟨v,hv,h⟩ := resolve_mean q d (d+k) prior candidate mean start k le_rfl
  exact ⟨v,hv,by rwa [self_mean] at h⟩

/-- The level-one starting residue is unique, so the fully resolved translation
meets the expectation over all product deck translations. -/
theorem refineDigits_uniform {B : Type*} [Fintype B] (q k : ℕ)
    (prior candidate : B → (Fin q → Deck (1+k)) → ℚ) (mean : B → ℚ) :
    ∃ v, refineDigits q 1 (1+k) prior candidate mean 1 k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
        (∑ h, CoverDeck.increment prior candidate mean h) / Fintype.card (Fin q → Deck (1+k)) := by
  have hroot (v : Deck 1) : v = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact (QuotientGroup.eq_one_iff _).mpr g.property
  have hπ (h : Fin q → Deck (1+k)) : productReduction q (show 1 ≤ 1+k by omega) h = 1 :=
    funext fun i => hroot _
  obtain ⟨v,hv,h⟩ := refineDigits_complete q 1 k prior candidate mean 1
  exact ⟨v,hv,by simpa [CoverDeck.residueMean,CoverDeck.histogram,CoverDeck.fiber,hπ] using h⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckChildFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open VPVNP.VerifierMachineDecode
open BinPackingGames.Foundations.Complexity.CookLevin

/-- The first quotient layer may be smaller than later layers. Every layer
used in digit refinement has at most this fixed number of children. -/
theorem childCount_le (q d : ℕ) (hd : 1 ≤ d) : childCount q d ≤ 7^(3*q) := by
  rcases d with _ | _ | d
  · omega
  · have h := Finset.card_le_univ (CoverDeck.fiber (productReduction q (Nat.le_succ 1)) 1)
    simp only [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at h
    exact h.trans ((Nat.pow_le_pow_left tileCount_two_bounds.2 q).trans_eq (pow_mul ..).symm)
  · exact (product_children_card q d 1).le

/-- The fiber over the identity contains the identity. -/
theorem childCount_pos (q d : ℕ) : 0 < childCount q d := by
  exact Finset.card_pos.mpr ⟨1,by simp [CoverDeck.fiber]⟩

theorem childAt_list (q d : ℕ) (u : Fin q → Deck d) :
    List.ofFn (childAt q d u) = digitChildren q d u := by
  apply List.ext_getElem (by simp [digitChildren_length])
  intros
  simp [childAt]

private theorem parentTest_eval (q d : ℕ) (u v : Fin q → Deck d) :
    (parentTest q d v).eval (keyWord q d u) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parentTest,eval_matchAt_drop,Nat.zero_le,List.drop_zero,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht⟩
    have hlen := congrArg List.length ht
    simp only [List.length_append,List.length_ofFn] at hlen
    have hempty : t = [] := List.length_eq_zero_iff.mp (by omega)
    have hw := List.ofFn_injective (by simpa [hempty] using ht)
    apply (productKey q d).injective
    exact congrArg (ParseBatchCounts.numberWords _) hw
  · rintro rfl
    exact ⟨[],by simp⟩

private theorem parentFlags_size (q d : ℕ) : (parentFlags q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) := by
  apply (Frame.step_size_le (Frame.initial id) (parentTest q d) _ ?_).trans_eq (Nat.zero_add _)
  intro u
  simpa [parentTest] using size_matchAt (keyWidth q d) 0 (List.ofFn (keyWord q d u))

/-- On canonical product-address wires, every output row is the indicated
child of the supplied parent. -/
theorem childrenFrame_eval (q d : ℕ) (u : Fin q → Deck d) (j : Fin (childCount q d))
    (b : Fin (keyWidth q (d+1))) :
    (childrenFrame q d).eval (keyWord q d u) (j,b) = keyWord q (d+1) (childAt q d u j) b := by
  rw [childrenFrame,Frame.step_eval]
  have hf (v : Fin q → Deck d) :
      (StatementCircuit.Expr.input v).eval ((parentFlags q d).eval (keyWord q d u)) = decide (u=v) := by
    have hid : (Frame.initial id).eval (keyWord q d u) = keyWord q d u :=
      funext (Frame.initial_eval id (keyWord q d u))
    simpa [parentFlags,StatementCircuit.Expr.eval,hid] using parentTest_eval q d u v
  simpa using StatementCircuit.eval_table ((parentFlags q d).eval (keyWord q d u))
    (fun v => keyWord q (d+1) (childAt q d v j) b) StatementCircuit.Expr.input u hf true

/-- The table circuit has linear cost in the actual number of parents at
fixed output arity and key width. -/
theorem childrenFrame_size (q d : ℕ) : (childrenFrame q d).size ≤
    Fintype.card (Fin q → Deck d) * (3 * keyWidth q d + 1) +
    (childCount q d * keyWidth q (d+1)) * (Fintype.card (Fin q → Deck d) * 4 + 1) := by
  unfold childrenFrame
  have h := Frame.step_size_le (parentFlags q d)
    (fun (p : Fin (childCount q d) × Fin (keyWidth q (d+1))) =>
      StatementCircuit.table (fun u => keyWord q (d+1) (childAt q d u p.1) p.2)
        StatementCircuit.Expr.input true) _ (fun _ => StatementCircuit.size_table_le _ _ _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (parentFlags_size q d) _)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverMotionFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame Expr)

/-- All slots of a bounded input are read from their correct shifted positions. -/
theorem prependFrame_correct (I O : ℕ) (pre x : List Bool) (hx : x.length ≤ I) :
    (prependFrame I O pre).eval (padded I x) = padded O (pre ++ x) := by
  funext ⟨j,b⟩
  rw [prependFrame,Frame.step_eval]
  by_cases h : j.val < pre.length
  · simp [prependExpr,h,padded,List.getElem?_append_left h,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
  · have he := List.getElem?_append_right (l₂ := x) (le_of_not_gt h)
    by_cases hj : j.val-pre.length < I
    · simp [prependExpr,h,hj,padded,he,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    · have hz : x[j.val-pre.length]? = none := List.getElem?_eq_none (by omega)
      simp [prependExpr,h,hj,padded,he,hz,
        BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

/-- The fixed prefix adds at most one gate per Boolean output wire. -/
theorem prependFrame_size (I O : ℕ) (pre : List Bool) :
    (prependFrame I O pre).size ≤ 3*O := by
  have h := Frame.step_size_le (Frame.initial id) (prependExpr I O pre) 1
    (by intro i; unfold prependExpr; split_ifs <;> rfl)
  simpa [prependFrame,Slots,mul_comm] using h

/-- Simulating any fixed polynomial-time procedure on a polynomial width
uses a polynomial number of shared gates, uniformly in the depth. -/
theorem procedureFrames {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}
    (p : Procedure ca cb f) (widthBound : TimeBound) :
    ∃ C e : ℕ, ∀ d : ℕ,
      let W := widthBound.eval (d+1)
      (programFrame p.program p.input p.output W (p.bound.eval W)).size ≤ C*(d+1)^e := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let bound : TimeBound := .const c * (widthBound + p.bound.comp widthBound + 3)^2
  obtain ⟨C,e,_,_,hb⟩ := bound.growth
  refine ⟨C,e,fun d => (hc _ _).trans ?_⟩
  simpa only [bound,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_add,
    TimeBound.eval_comp,TimeBound.eval_const,TimeBound.eval_numeral] using hb (d+1) (by omega)

/-- Every depth has a single polynomial-size frame for modular multiplication
of the two serialized input addresses. Its output captures the complete product. -/
theorem binaryProduct_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (80*(l+1))) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Address l,
      f.eval (padded _ (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
        : ProductInput))) = wires l (x*y) := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  obtain ⟨C,e,hce⟩ := procedureFrames p (80*TimeBound.variable)
  refine ⟨C,e,?_⟩
  intro l
  let W := 80*(l+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  have hwidth : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hwidth,j.2)
  refine ⟨f.select pick, ?_, ?_⟩
  · exact hce l
  · intro x y
    obtain ⟨t,ht,he⟩ := hp l x y
    have hw := binaryProduct_input_length l x y
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega) ht
    funext i
    exact (Frame.select_eval ..).trans (congrFun hv (pick i))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckFrameOperations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- One polynomial-size circuit multiplies any two independently supplied
deck elements at the specified depth. -/
theorem deckMul_frames :
    ∃ C e : ℕ, ∀ l : ℕ, ∃ f : Frame (Slots (width l) ⊕ Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x y : Deck l,
      f.eval (Sum.elim (deckWires l x) (deckWires l y)) = deckWires l (x*y) := by
  obtain ⟨C,e,hce⟩ := binaryProduct_frames
  let w : TimeBound := 30*TimeBound.variable
  let v : TimeBound := 80*TimeBound.variable
  let budget : TimeBound := 30*v*(w+1) + 3*v + .const C * TimeBound.variable^e
  obtain ⟨D,k,_,_,hbudget⟩ := budget.growth
  refine ⟨D,k,?_⟩
  intro l
  let W := 80*(l+1)
  let header := codeWord (7^l).bits
  obtain ⟨mul,hs,hm⟩ := hce l
  let pair := pairCodeFrame (width l) (width l) W
  let pre := prependFrame W W header
  refine ⟨mul.subst (pre.subst pair), ?_, ?_⟩
  · have h := hbudget (l+1) (by omega)
    simp only [budget,w,v,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at h
    exact (show (mul.subst (pre.subst pair)).size ≤ 30*W*(width l+1) + 3*W + C*(l+1)^e by
      simp only [Frame.subst_size]
      exact Nat.add_le_add (Nat.add_le_add (pairCodeFrame_size ..) (prependFrame_size ..)) hs).trans h
  · intro x y
    let X := (deckAddress l x).val
    let Y := (deckAddress l y).val
    let fields := pairCode id id (word l X,word l Y)
    have hf : fields.length ≤ W := by
      have hx := binaryProduct_input_length l X Y
      change (header ++ fields).length+1 ≤ W at hx
      rw [List.length_append] at hx
      omega
    have hp := pairCodeFrame_correct (Wout := W) (word l X) (word l Y) (word_length ..) (word_length ..)
    have hpre := prependFrame_correct W W header fields hf
    funext i
    change (mul.subst (pre.subst pair)).eval (Sum.elim (padded _ (word l X)) (padded _ (word l Y))) i = _
    rw [Frame.subst_eval]
    have both := funext (Frame.subst_eval pre pair (Sum.elim (padded _ (word l X)) (padded _ (word l Y))))
    rw [both,hp,hpre]
    have hout := congrFun (hm X Y) i
    change mul.eval (padded W (header ++ fields)) i = wires l (X*Y) i at hout
    change _ = wires l (deckAddress l (x*y)).val i
    rw [map_mul]
    exact hout

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckTranslationKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- All translated histogram read addresses at one level. Each row is
obtained by left multiplication by its candidate's dynamic translation. -/
theorem translationKeys_frames :
    ∃ C e : ℕ, ∀ q d m : ℕ, ∃ f :
      Frame (Fin m × Fin (keyWidth q d)) (Fin m × (Fin q → Deck d) × Fin (keyWidth q d)),
      f.size ≤ 1 + (m * (Fintype.card (Fin q → Deck d) * q)) * (3 * width d + C * (d+1)^e) ∧
      ∀ (c : Fin m → Fin q → Deck d) j v b,
        f.eval (fun p => keyWord q d (c p.1) p.2) (j,v,b) = keyWord q d (c j * v) b := by
  obtain ⟨C,e,hce⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q d m
  obtain ⟨mul,hsize,heval⟩ := hce d
  let J := Fin m × (Fin q → Deck d) × Fin q
  let S := Fin m × Fin (keyWidth q d)
  let left (p : J) : Frame S (Slots (width d)) := Frame.initial (fun b => (p.1,keySlots q d (p.2.2,b)))
  let right (p : J) : Frame S (Slots (width d)) :=
    (Frame.initial (Empty.elim : Empty → S)).step fun b => .const (deckWires d (p.2.1 p.2.2) b)
  let single (p : J) := mul.subst (Crossing.parallelFrame (left p) (right p))
  have hs (p : J) : (single p).size ≤ 3*width d + C*(d+1)^e := by
    have hr := Frame.step_size_le (Frame.initial (Empty.elim : Empty → S))
      (fun b : Slots (width d) => .const (deckWires d (p.2.1 p.2.2) b)) 1 (fun _ => le_rfl)
    have hr' : (right p).size ≤ 3*width d := by simpa [right,Slots,mul_comm] using hr
    simpa [single,left] using Nat.add_le_add hr' hsize
  have hev (p : J) (c : Fin m → Fin q → Deck d) :
      (single p).eval (fun z => keyWord q d (c z.1) z.2) =
      deckWires d ((c p.1 * p.2.1) p.2.2) := by
    let x : S → Bool := fun z => keyWord q d (c z.1) z.2
    have hpair : (Crossing.parallelFrame (left p) (right p)).eval x =
        Sum.elim (deckWires d (c p.1 p.2.2)) (deckWires d (p.2.1 p.2.2)) := by
      funext a
      cases a <;> simp [left,right,x,StatementCircuit.Expr.eval]
    funext b
    simpa [single,← show x = (fun z => keyWord q d (c z.1) z.2) from rfl,hpair] using
      congrFun (heval (c p.1 p.2.2) (p.2.1 p.2.2)) b
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : J => Slots (width d)) single
  let lookup (p : Fin m × (Fin q → Deck d) × Fin (keyWidth q d)) : Σ _ : J, Slots (width d) :=
    let i := (keySlots q d).symm p.2.2
    ⟨(p.1,p.2.1,i.1),i.2⟩
  refine ⟨all.select lookup,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hs p)
    simpa [J] using ha.trans (Nat.add_le_add_left h 1)
  · intro c j v b
    simp only [Frame.select_eval,lookup,hal]
    exact congrFun (hev (j,v,((keySlots q d).symm b).1) c) ((keySlots q d).symm b).2

/-- The gate cost of all lookup requests and child outputs, after identifying
the parent once in its table. -/
theorem childRequests_frames :
    ∃ C e : ℕ, ∀ q d : ℕ, ∃ f :
      Frame (Fin (keyWidth q d))
        ((Fin (childCount q d) × Fin (keyWidth q (d+1))) ⊕
        (Fin (childCount q d) × (Fin q → Deck (d+1)) × Fin (keyWidth q (d+1)))),
      f.size ≤ (childrenFrame q d).size + 1 +
        (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
          (3 * width (d+1) + C * (d+1+1)^e) ∧
      (∀ u j b, f.eval (keyWord q d u) (.inl (j,b)) = keyWord q (d+1) (childAt q d u j) b) ∧
      ∀ u j v b, f.eval (keyWord q d u) (.inr (j,v,b)) =
        keyWord q (d+1) (childAt q d u j * v) b := by
  obtain ⟨C,e,hce⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro q d
  obtain ⟨f,hs,h⟩ := hce q (d+1) (childCount q d)
  refine ⟨f.withInput.subst (childrenFrame q d),?_,?_,?_⟩
  · simpa [Nat.add_assoc] using Nat.add_le_add_left hs (childrenFrame q d).size
  · intro u j b
    simp [childrenFrame_eval]
  · intro u j v b
    have hu : (childrenFrame q d).eval (keyWord q d u) =
        (fun p => keyWord q (d+1) (childAt q d u p.1) p.2) :=
      funext fun p => childrenFrame_eval q d u p.1 p.2
    simpa [hu] using h (childAt q d u) j v b

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverRelativeChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set MeasureTheory Filter Hecke
open scoped Topology

/-- A representative already over the chosen base tile is fixed by normalization. -/
theorem relativeFrame_fixed {x : SL} (hx : x • I ∈ planeTile 0) : relativeFrame x = x := by
  have h1 : toBaseTile (x • I) = 1 := (existsUnique_mem_planeTile 0 _).unique
    (toBaseTile_mem _) (by simpa using hx)
  simp [relativeFrame,h1]

/-- The representative is Borel on the whole quotient, including the tie choices. -/
theorem quotientRepresentative_measurable : Measurable quotientRepresentative := by
  apply measurable_from_quotient.mpr
  change Measurable relativeFrame
  apply Measurable.mul _ measurable_id
  let A (b : gamma 1) := {x : SL | gammaSL 1 b • (x • I) ∈ planeTile 0}
  have hA (b : gamma 1) : MeasurableSet (A b) := (planeTile_measurable 0).preimage
    (show Continuous (fun x : SL => gammaSL 1 b • (x • I)) by fun_prop).measurable
  intro S hS
  have h : (fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S =
      ⋃ b : {b : gamma 1 // gammaSL 1 b ∈ S}, A b := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨toBaseTile (x • I),hx⟩,toBaseTile_mem _⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      have he := (existsUnique_mem_planeTile 0 _).unique (toBaseTile_mem _) hb
      change gammaSL 1 (toBaseTile (x • I)) ∈ S
      rw [he]
      exact b.property
  change MeasurableSet ((fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S)
  rw [h]
  exact MeasurableSet.iUnion fun b => hA b

/-- Representative coordinates vary continuously at every frame over the tile interior. -/
theorem quotientRepresentative_continuousAt {x : SL} (hx : x • I ∈ interior (planeTile 0)) :
    ContinuousAt quotientRepresentative (coset (lattice 1) x) := by
  apply (coset_openQuotient (lattice 1)).continuousAt_comp_iff.mp
  apply continuousAt_id.congr
  filter_upwards [(show Continuous (fun x : SL => x • I) by fun_prop).continuousAt
    (isOpen_interior.mem_nhds hx)] with y hy
  exact (relativeFrame_fixed (interior_subset hy)).symm

private theorem positionLaw_ae_interior : ∀ᵐ p ∂positionLaw 0, p ∈ interior (planeTile 0) := by
  have hmem : ∀ᵐ p ∂positionLaw 0, p ∈ planeTile 0 :=
    Measure.ae_smul_measure (ae_restrict_mem (planeTile_measurable 0)) _
  have hnull : positionLaw 0 (frontier (planeTile 0)) = 0 := by
    apply le_antisymm _ bot_le
    apply (positionLaw_le 0 _).trans
    simp [Measure.smul_apply,Epoch.planeTile_frontier_null]
  filter_upwards [hmem,measure_eq_zero_iff_ae_notMem.mp hnull] with p hp hn
  exact (mem_interior_iff_notMem_frontier hp).mpr hn

/-- Normalization is continuous almost everywhere for the actual invariant quotient measure. -/
theorem quotientRepresentative_ae_continuous : ∀ᵐ x ∂baseHaar, ContinuousAt quotientRepresentative x := by
  let U := coset (lattice 1) '' (fun x : SL => x • I) ⁻¹' interior (planeTile 0)
  have hu : IsOpen U := (coset_openQuotient (lattice 1)).isOpenMap _
    (isOpen_interior.preimage (by fun_prop))
  have h : ∀ᵐ x ∂baseHaar, x ∈ U := by
    rw [baseHaar,quotient_frame_disintegration]
    apply (ae_map_iff ((coset_openQuotient (lattice 1)).continuous.comp frameCoordinates.symm.continuous).measurable.aemeasurable (p := fun q => q ∈ U) hu.measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    refine ⟨frameCoordinates.symm p,?_,rfl⟩
    change (p.1.toSL2R * spin p.2) • I ∈ interior (planeTile 0)
    simpa [mul_smul,spin_fixes_I] using hp
  filter_upwards [h] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact quotientRepresentative_continuousAt hx

/-- Recovering position and rotation from a random quotient frame gives exactly
the independent normalized position and angular Haar laws. -/
theorem quotient_coordinates_preserving :
    MeasurePreserving (frameCoordinates ∘ quotientRepresentative) baseHaar
      ((positionLaw 0).prod Epoch.angularHaar) := by
  refine ⟨frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable,?_⟩
  rw [baseHaar,quotient_frame_disintegration,Measure.map_map
    (frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable)
    ((coset_openQuotient _).continuous.comp frameCoordinates.symm.continuous).measurable]
  have he : (frameCoordinates ∘ quotientRepresentative) ∘ (coset (lattice 1) ∘ frameCoordinates.symm)
      =ᵐ[(positionLaw 0).prod Epoch.angularHaar] id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    change frameCoordinates (relativeFrame (frameCoordinates.symm p)) = p
    rw [relativeFrame_fixed, frameCoordinates.apply_symm_apply]
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile 0
    simpa [mul_smul,spin_fixes_I] using interior_subset hp
  rw [Measure.map_congr he, Measure.map_id]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverConfigurationLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Filter Hecke Epoch
open scoped Topology ENNReal Classical

variable {I : Type*} [Fintype I]

/-- The spin-to-angle map retains the product Haar law. -/
theorem positionAngle_preserving :
    MeasurePreserving positionAngle baseHaar ((positionLaw 0).prod angularHaar) :=
  (physicalAngle_preserving 0).comp quotient_coordinates_preserving

omit [Fintype I] in
private theorem fromAngles_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    Continuous (fromAngles speed p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (continuous_const_smul (speed (p i))).comp (continuous_subtype_val.comp (continuous_apply i))

/-- Recovery of the whole configuration from independent quotient Haar frames. -/
theorem segmentChart_preserving (speed : I → ℝ) (p : Equiv.Perm I) :
    MeasurePreserving (segmentChart speed p) (Measure.pi (fun _ : I => baseHaar)) (classLaw speed p) := by
  have each := measurePreserving_pi (fun _ : I => baseHaar)
    (fun _ => (positionLaw 0).prod angularHaar) (fun _ => positionAngle_preserving)
  have split := measurePreserving_arrowProdEquivProdArrow UpperHalfPlane Circle I
    (fun _ => positionLaw 0) (fun _ => angularHaar)
  have base : MeasurePreserving (WithLp.toLp 2 : (I → UpperHalfPlane) → HyperbolicHost I)
      (Measure.pi (fun _ : I => positionLaw 0)) (productPositions I) :=
    ⟨WithLp.measurable_toLp _ _,rfl⟩
  have dir : MeasurePreserving (fromAngles speed p) (Measure.pi (fun _ : I => angularHaar))
      ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)) :=
    ⟨(fromAngles_continuous speed p).measurable,rfl⟩
  exact (base.prod dir).comp (split.comp each)

/-- The segment chart is continuous away from the finite union of factor seams. -/
theorem segmentChart_ae_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt (segmentChart speed p) q := by
  have h (i : I) : ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt quotientRepresentative (q i) :=
    (Measure.quasiMeasurePreserving_eval _ i).ae quotientRepresentative_ae_continuous
  filter_upwards [Filter.eventually_all.mpr h] with q hq
  have each (i : I) : ContinuousAt (fun r : I → Cosets (lattice 1) => positionAngle (r i)) q := by
    have hc : ContinuousAt (fun r : I → Cosets (lattice 1) => frameCoordinates (quotientRepresentative (r i))) q :=
      frameCoordinates.continuous.continuousAt.comp
        ((hq i).comp (f := fun r : I → Cosets (lattice 1) => r i) (continuous_apply i).continuousAt)
    exact hc.fst.prodMk (hc.snd.pow 2)
  exact ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).fst)).prodMk
    ((fromAngles_continuous speed p).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).snd))

private theorem mixed_product {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype J] (loc : Measure X) (m : J → Measure Y) [∀ j, SFinite (m j)] (c : ℝ≥0∞) :
    loc.prod (c • ∑ j, m j) = c • ∑ j, loc.prod (m j) := by
  rw [← Measure.sum_fintype m, ← Measure.sum_fintype (fun j => loc.prod (m j))]
  rw [Measure.prod_smul_right, Measure.prod_sum_right]

/-- Averaging the ordered speed tuple produces exactly the ideal joint law. -/
theorem jointLaw_eq_mixture (speed : I → ℝ) :
    (productPositions I).prod (idealDirectionLaw speed) =
      (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ • ∑ p, classLaw speed p := by
  let m (p : Equiv.Perm I) := (Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)
  have (p : Equiv.Perm I) : IsFiniteMeasure (m p) := by unfold m; infer_instance
  exact mixed_product (productPositions I) m _

/-- Null boundaries of canonical bins are null in every permutation component. -/
theorem class_frontier_null (speed : I → ℝ) (p : Equiv.Perm I)
    {B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))}
    (hn : ((productPositions I).prod (idealDirectionLaw speed)) (frontier B) = 0) :
    classLaw speed p (frontier B) = 0 := by
  rw [jointLaw_eq_mixture, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hn
  have hsum := hn.resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at hsum
  exact hsum p (Finset.mem_univ _)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteMotionNeighbors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped Classical

/-- Every endpoint is within a fixed distance of its own site, uniformly in the depth. -/
theorem uniform_site_distance : ∃ R ≥ (0:ℝ), ∀ d (x : Surface (d+1)), dist x (roundedSite d x) ≤ R := by
  obtain ⟨R,hR,hb⟩ := dirichlet_bounded 1
  refine ⟨R,hR,?_⟩
  rintro d ⟨x⟩
  let u := Frame.toBaseTile x
  change dist (projectPoint _ x) (projectPoint _ (gammaSL 1 u⁻¹ • I)) ≤ R
  apply (dist_projectPoint_le _ _ _).trans
  rw [← dist_smul (gammaSL 1 u),map_inv,smul_inv_smul]
  exact hb (toBaseTile_mem x).1

private theorem site_distance_all : ∃ R ≥ (0:ℝ), ∀ l (hl : 0 < l) (x : Surface l),
    dist x (siteAt l hl (addressAt l hl x)) ≤ R := by
  obtain ⟨R,hR,h⟩ := uniform_site_distance
  refine ⟨R,hR,?_⟩
  rintro (_|l) hl x
  · omega
  · exact h l x

private theorem rounding_moves_all (r : ℝ) : ∃ M : Finset (gamma 1), ∀ l (hl : 0 < l)
    (x y : Surface l), dist x y ≤ r → ∃ m ∈ M,
      addressAt l hl y = addressAt l hl x * (m : Deck l) := by
  obtain ⟨_,M,_,_,h⟩ := finite_rounding_moves r
  refine ⟨M,?_⟩
  rintro (_|l) hl x y hxy
  · omega
  · exact h l x y hxy

/-- Uniform forward and inverse tile neighborhoods for moving all points within `ρ`
of a source point. The choices cover every possible source and endpoint at once. -/
theorem single_motion_neighbors (ρ : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ d {g : SL} (hg : Clears g a),
    ∃ (forward : Deck (d+2+2*a) → Finset (Deck (d+2)))
      (backward : Deck (d+2) → Finset (Deck (d+2+2*a))),
      (∀ s, (forward s).card ≤ N) ∧ (∀ t, (backward t).card ≤ N) ∧
      ∀ x y : Surface (d+2+2*a), dist x y ≤ ρ →
        let s := addressAt (d+2+2*a) (by omega) x
        let t := addressAt (d+2) (by omega) (surfaceMotion hg (d+2) y)
        t ∈ forward s ∧ s ∈ backward t := by
  classical
  obtain ⟨R,_,hR⟩ := site_distance_all
  obtain ⟨M,hM⟩ := rounding_moves_all (R+ρ)
  let D : ℕ := (7^3)^(2*a)
  refine ⟨D*M.card,?_⟩
  intro d g hg
  let inLevel := d+2+2*a
  let outLevel := d+2
  let f := surfaceMotion hg (d+2)
  let X (t : Deck (d+2)) := {z : Surface (d+2+2*a) // f z = siteAt outLevel (by dsimp [outLevel]; omega) t}
  have hx (t : Deck (d+2)) : Nat.card (X t) = D := surfaceMotion_card hg d _
  let finX (t : Deck (d+2)) : Fintype (X t) := by
    have : Finite (X t) := Nat.finite_of_card_ne_zero ((hx t).trans_ne (by dsimp [D]; positivity))
    exact Fintype.ofFinite _
  let forward (s : Deck (d+2+2*a)) := M.image (fun m : gamma 1 =>
    addressAt outLevel (by dsimp [outLevel]; omega) (f (siteAt inLevel (by dsimp [inLevel]; omega) s)) * (m : Deck (d+2)))
  let backward (t : Deck (d+2)) := (Finset.univ : Finset (X t × ↥M)).image
    (fun p => addressAt inLevel (by dsimp [inLevel]; omega) p.1.val * (p.2.val : Deck (d+2+2*a)))
  refine ⟨forward,backward,?_,?_,?_⟩
  · intro s
    exact card_image_le.trans (Nat.le_mul_of_pos_left _ (by dsimp [D]; positivity))
  · intro t
    have hc : Fintype.card (X t) = D := (Nat.card_eq_fintype_card.symm).trans (hx t)
    exact card_image_le.trans (by simp [hc])
  · intro x y hxy
    dsimp only
    let z := f y
    let S := addressAt inLevel (by dsimp [inLevel]; omega) x
    let T := addressAt outLevel (by dsimp [outLevel]; omega) z
    have hforward : dist (f (siteAt inLevel (by dsimp [inLevel]; omega) S)) z ≤ R+ρ := by
      apply (surfaceMotion_dist_le hg _ _ _).trans
      have hxR := hR inLevel (by dsimp [inLevel]; omega) x
      rw [dist_comm] at hxR
      exact (dist_triangle _ x y).trans (add_le_add hxR hxy)
    obtain ⟨m,hm,e⟩ := hM outLevel (by dsimp [outLevel]; omega) _ _ hforward
    have hback : siteAt outLevel (by dsimp [outLevel]; omega) T ∈ Metric.closedBall (f x) (R+ρ) := by
      have hzR := hR outLevel (by dsimp [outLevel]; omega) z
      rw [dist_comm] at hzR
      have hzX : dist z (f x) ≤ ρ := by
        rw [dist_comm]; exact (surfaceMotion_dist_le hg _ _ _).trans hxy
      exact (dist_triangle _ z _).trans (add_le_add hzR hzX)
    rw [← surfaceMotion_closedBall hg (d+2) x] at hback
    obtain ⟨w,hw,hwf⟩ := hback
    obtain ⟨v,hv,ev⟩ := hM inLevel (by dsimp [inLevel]; omega) w x hw
    exact ⟨mem_image.mpr ⟨m,hm,e.symm⟩,
      mem_image.mpr ⟨(⟨w,hwf⟩,⟨v,hv⟩),mem_univ _,ev.symm⟩⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
private theorem product_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) := by
  classical
  obtain ⟨B,hB⟩ := single_motion_neighbors ρ a
  refine ⟨B^(Fintype.card I),?_⟩
  intro d g hg
  choose f b hf hb hr using fun k => hB d (hg k)
  let src (t : I → Deck (d+2)) := (Fintype.piFinset (fun k => b k (t k))).filter
    fun s => ∀ k, t k ∈ f k (s k)
  refine ⟨src,?_,?_,?_⟩
  · intro t
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun k _ => hb k _
  · intro s
    apply (card_le_card (t := Fintype.piFinset (fun k => f k (s k))) ?_).trans
    · rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun k _ => hf k _
    · intro t ht
      exact Fintype.mem_piFinset.mpr (mem_filter.mp (mem_filter.mp ht).2).2
  · intro x y hxy
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hr k _ _ (hxy k)).2),
      fun k => (hr k _ _ (hxy k)).1⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem finite_product_motion_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a I

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem product_motion_neighbors (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (Fin q → Deck (d+2)) → Finset (Fin q → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : Fin q → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a (Fin q)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochNeighbors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

omit [Fintype T] in
/-- The number of eligible donor addresses is uniform in the output tile. -/
theorem donorNeighbors_card (moves : Finset T) (o : T) :
    (donorNeighbors (B := B) moves o).card ≤ moves.card * Fintype.card B := by
  rw [donorNeighbors, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

omit [Fintype T] in
/-- A local move puts the donor in the destination's bounded list. -/
theorem mem_donorNeighbors (moves : Finset T) {m : T} (hm : m ∈ moves) {a : T × B} {o : T}
    (ho : o = a.1*m) : a ∈ donorNeighbors moves o :=
  mem_product.mpr ⟨mem_image.mpr ⟨m,hm,by rw [ho,mul_inv_cancel_right]⟩,mem_univ _⟩

/-- Each donor can enter at most one output tile per move. -/
theorem donorNeighbors_fanOut (moves : Finset T) (a : T × B) :
    (univ.filter fun o => a ∈ donorNeighbors moves o).card ≤ moves.card := by
  apply (card_le_card (t := moves.image (fun m => a.1*m)) ?_).trans card_image_le
  intro o ho
  obtain ⟨m,hm,ha⟩ := mem_image.mp (mem_product.mp (mem_filter.mp ho).2).1
  exact mem_image.mpr ⟨m,hm,by rw [← ha,inv_mul_cancel_right]⟩

variable {d : ℕ}

/-- A single multiplicity bound works for the tile names of all nearby point
pairs in every cover, including product directions with zero components. -/
theorem exists_local_deck_moves (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ moves : Finset (I → Deck (d+1)), moves.card ≤ M ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
        ∃ m ∈ moves, productTileName d y = productTileName d x * m := by
  classical
  obtain ⟨_,base,_,_,h⟩ := finite_rounding_moves ρ
  refine ⟨base.card ^ Fintype.card I, ?_⟩
  intro d
  let project (f : I → ↥base) (i : I) : Deck (d+1) := ((f i).val : Deck (d+1))
  let moves := univ.image project
  refine ⟨moves,?_,?_⟩
  · exact card_image_le.trans (by simp)
  · intro x y hxy
    choose m hm he using fun i => h d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy)
    let f (i : I) : ↥base := ⟨m i,hm i⟩
    exact ⟨project f,mem_image_of_mem _ (mem_univ f),funext he⟩

variable {D : ℕ}

/-- Every inserted site, including local selector boxes, lies within one
radius of the representative crossing center in the lifted hyperbolic host. -/
theorem SeedChart.dist_atSite_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) : dist (c.atSite z) c.center ≤ c.radius := by
  rw [show c.center = shiftTo c.center (productChart 0) from (shiftTo_chart_zero _).symm]
  change dist (shiftTo c.center (productChart (c.radius • c.axes z)))
    (shiftTo c.center (productChart 0)) ≤ _
  rw [(shiftTo_isometry _).dist_eq]
  apply (productChart_dist_le _ _).trans
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,c.axes.norm_map]
  exact mul_le_of_le_one_right hr hz

/-- The intended geodesic terminal is exactly one radius from the seed center. -/
theorem SeedChart.dist_atTerminal_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (p : Fin D × Bool) : dist (c.atTerminal p) c.center = c.radius := by
  have h0 (u : PiLp 2 (fun _ : I => ℂ)) : productLine u 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (u i)) (0 * ‖u i‖) = tangentChart 0
    simp [tangentLine]
  let v := c.axes (antipodalPosition p)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖antipodalPosition p‖ from c.axes.norm_map _]
    rcases p with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
  calc
    _ = dist (shiftTo c.center (productLine v c.radius)) (shiftTo c.center (productLine v 0)) := by
      rw [h0,shiftTo_chart_zero]; rfl
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,sub_zero,abs_of_nonneg hr,hv,mul_one]

/-- A midpoint of a new quotient cable stays within a bounded neighborhood
when both endpoints are near the representative. This needs only the two
actual endpoint distances; the network may have cycles winding in the quotient. -/
theorem midpoint_near_center {Q : Type*} [PseudoMetricSpace Q] {a b o mid : Q}
    {r err : ℝ} (ha : dist a o ≤ r) (hb : dist b o ≤ r+err)
    (hm : dist mid a ≤ dist a b / 2) :
    dist mid o ≤ 2*r + err/2 := by
  have htriangle := dist_triangle a o b
  rw [dist_comm o b] at htriangle
  linarith only [dist_triangle mid a o, htriangle,ha,hb,hm]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckDigitRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

theorem readFlagged_size (m k : ℕ) : (readFlagged m k).size ≤ k*(4*m+1) := by
  unfold readFlagged
  exact (Frame.step_size_le _ _ (4*m+1) (fun _ => PackedChoiceMux.read_size _ _)).trans (by simp)

/-- A one-hot first-minimum flag selects precisely that row's wire value. -/
theorem readFlagged_eval (m k : ℕ) (x : (Fin m × Fin k) ⊕ Fin m → Bool) (j : Fin m)
    (h : ∀ i, x (.inr i) = true ↔ i = j) (b : Fin k) :
    (readFlagged m k).eval x b = x (.inl (j,b)) := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa [readFlagged,hid] using PackedChoiceMux.read_eval Sum.inr (fun i => Sum.inl (i,b)) x j h

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckDigitFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- The complete deterministic digit circuit and its explicit gate bound,
uniform in the number of factors, full depth, digit position and word width. -/
theorem digit_frames :
    ∃ U t C e : ℕ, ∀ (B : Type) [Fintype B] (q d l w : ℕ) (hle : d+1 ≤ l),
      ∃ f : Frame (CountBits B q l w ⊕ Fin (keyWidth q d)) (Fin (keyWidth q (d+1))),
        f.size ≤ digitCost B q d l w U t C e ∧
        ∀ (z : CountBits B q l w → Bool) (u : Fin q → Deck d) (base mean : B → ℚ),
          (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
          ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hle)
            (fun b g => (physicalCount z false b g : ℚ) - base b)
            (fun b g => (physicalCount z true b g : ℚ)) mean) (digitChildren q d u) = some v ∧
            f.eval (Sum.elim z (keyWord q d u)) = keyWord q (d+1) v := by
  obtain ⟨U,t,makeRequest⟩ := childRequests_frames
  obtain ⟨C,e,makeChoice⟩ := PackedDeckChoice.exists_choices
  refine ⟨U,t,C,e,?_⟩
  intro B instB q d l w hle
  let m := childCount q d
  let k := keyWidth q (d+1)
  let Raw := CountBits B q l w
  let Parent := Fin (keyWidth q d)
  let Children := Fin m × Fin k
  let Reads := Fin m × (Fin q → Deck (d+1)) × Fin k
  let Src := Raw ⊕ Parent
  let Mid := Src ⊕ (Children ⊕ Reads)
  let π := productReduction q hle
  obtain ⟨req,hr,child,translate⟩ := makeRequest q d
  obtain ⟨decide,hs,choice⟩ := makeChoice B (Fin q → Deck l) (Fin q → Deck (d+1))
    m k w π (productReduction_surjective q hle) (productKey q (d+1))
  let moved : Frame Src (Children ⊕ Reads) := req.subst (Frame.initial Sum.inr)
  let before : Frame Src Mid := moved.withInput
  let inputs : Frame Mid (Raw ⊕ Reads) :=
    Frame.initial (Sum.elim (fun b => .inl (.inl b)) (fun r => .inr (.inr r)))
  let view : Frame Mid (Children ⊕ Fin m) := (decide.subst inputs).withInput.select
    (Sum.elim (fun c => .inl (.inr (.inl c))) Sum.inr)
  let f := (readFlagged m k).subst (view.subst before)
  refine ⟨f,?_,?_⟩
  · have h := Nat.add_le_add (Nat.add_le_add hr hs) (readFlagged_size m k)
    have hb : before.size = req.size := (Frame.withInput_size moved).trans (by simp [moved])
    simpa [f,view,inputs,hb,digitCost,m,k] using h
  · intro z u base mean fits
    let kids := childAt q d u
    let a : Src → Bool := Sum.elim z (keyWord q d u)
    let ch : Children → Bool := fun p => keyWord q (d+1) (kids p.1) p.2
    let read : Reads → Bool := fun p => keyWord q (d+1) (kids p.1 * p.2.1) p.2.2
    let mid : Mid → Bool := Sum.elim a (Sum.elim ch read)
    let x : Raw ⊕ Reads → Bool := Sum.elim z read
    have hparent : (Frame.initial (Sum.inr : Parent → Src)).eval a = keyWord q d u := by
      funext b
      simp [a]
    have hmoved : moved.eval a = req.eval (keyWord q d u) := by
      funext p; simp only [moved,Frame.subst_eval,hparent]
    have hbefore : before.eval a = mid := by
      funext j
      rcases j with j | (j | j)
      · exact Frame.withInput_eval_inl moved a j
      · exact (Frame.withInput_eval_inr moved a (.inl j)).trans
          ((congrFun hmoved (.inl j)).trans (child u j.1 j.2))
      · exact (Frame.withInput_eval_inr moved a (.inr j)).trans
          ((congrFun hmoved (.inr j)).trans (translate u j.1 j.2.1 j.2.2))
    have hx : inputs.eval mid = x := by funext j; cases j <;> simp [inputs,mid,a,x]
    let score := CoverDeck.conditionalScore π
      (fun b g => (physicalCount z false b g : ℚ) - base b)
      (fun b g => (physicalCount z true b g : ℚ)) mean
    have haddr (i : Fin m) (v : Fin q → Deck (d+1)) :
        PackedDeckScore.translated x i v = (productKey q (d+1) (kids i * v)).val := rfl
    have hfit s b v : CoverDeck.histogram π (PackedDeckScore.counts x s b) v < 2^w :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (fits s b)
    have hflags (i : Fin m) : decide.eval x i = true ↔
        (List.finRange m).argmin (score ∘ kids) = some i :=
      choice x kids base mean haddr hfit i
    obtain ⟨j,hj⟩ : ∃ j, (List.finRange m).argmin (score ∘ kids) = some j := by
      cases h : (List.finRange m).argmin (score ∘ kids) with
      | some i => exact ⟨i,rfl⟩
      | none =>
        have hl := congrArg List.length (List.argmin_eq_none.mp h)
        have hp := childCount_pos q d
        simp [m] at hl
        omega
    refine ⟨kids j,?_,?_⟩
    · simpa only [kids,childAt_list] using PackedDeckChoice.chosen_child kids score hj
    · have winner (i : Fin m) : view.eval mid (.inr i) = true ↔ i = j := by
        simp only [view,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval,hx]
        rw [hflags i,hj,Option.some.injEq]
        exact eq_comm
      have selected (b : Fin k) : view.eval mid (.inl (j,b)) = keyWord q (d+1) (kids j) b := by
        simp [view,mid,ch]
      funext b
      simp only [f,Frame.subst_eval]
      change (readFlagged m k).eval ((view.subst before).eval a) b = _
      have hv : (view.subst before).eval a = view.eval mid := by
        funext i; simp [hbefore]
      rw [hv]
      exact (readFlagged_eval m k (view.eval mid) j winner b).trans (selected b)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckDigitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckScore

private theorem card_mono (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Fintype.card (Tiles_C208 q d) ≤ Fintype.card (Tiles_C208 q l) :=
  Fintype.card_le_of_surjective _ (productReduction_surjective q h)

private theorem key_width (q : ℕ) {d l w : ℕ} (h : d ≤ l) :
    keyWidth q d ≤ (90*q)*(l+w+1) := by
  change q*(30*(d+1)*3) ≤ _
  calc
    _ = (90*q)*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem digitWidths (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l) (w : ℕ) :
    workBits B (Tiles_C208 q l) (Tiles_C208 q d) (keyWidth q d) w ≤
      widthFactor (Fintype.card B) q * (l+w+1) ∧
    scoreBits B (Tiles_C208 q d) w ≤ widthFactor (Fintype.card B) q * (l+w+1) := by
  let b := Fintype.card B
  let K := keyWidth q l
  let S := l+w+1
  have hG : Fintype.card (Tiles_C208 q l) ≤ 2^K := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hH := (card_mono q h).trans hG
  have a : batchBits (Tiles_C208 q l) (Tiles_C208 q d) ≤ K+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have b' : batchBits (B × Tiles_C208 q d) Unit ≤ b+K := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_prod,Fintype.card_unit,pow_add]
    change b * _ + 1 ≤ _
    calc
      _ ≤ b * 2^K + 2^K := Nat.add_le_add (Nat.mul_le_mul_left _ hH) Nat.one_le_two_pow
      _ = (b+1)*2^K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b.lt_two_pow_self
  have hl : K ≤ 90*q*S := key_width q (le_refl l)
  have hd : keyWidth q d ≤ 90*q*S := key_width q h
  have h270 : 270*q*S = 3*(90*q*S) := by ring
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hb : b ≤ b*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ widthFactor b q * S ∧ _ ≤ widthFactor b q * S
  constructor
  · unfold workBits widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · have hs : scoreBits B (Tiles_C208 q d) w = 2*w+batchBits (B × Tiles_C208 q d) Unit := by
      simp [sumBits,batchBits]
    rw [hs]
    unfold widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega

private theorem child_cost_bound (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (w C e p : ℕ) (he : e ≤ p) (hp : 3 ≤ p) :
    childCost B (Tiles_C208 q l) (Tiles_C208 q d) (keyWidth q d) w C e ≤
      Fintype.card (Tiles_C208 q l) * childFactor (Fintype.card B) (widthFactor (Fintype.card B) q) C *
        (l+w+1)^p := by
  let V := Fintype.card (Tiles_C208 q l)
  let b := Fintype.card B
  let A := widthFactor b q
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hP : 1 ≤ P := Nat.pow_pos (Nat.succ_pos _)
  have hH : Fintype.card (Tiles_C208 q d) ≤ V := card_mono q h
  have hc : Fintype.card (Tiles_C208 q l)+Fintype.card (Tiles_C208 q d)+1 ≤ 3*V := by
    change V+_+1 ≤ _; omega
  have hb : b*Fintype.card (Tiles_C208 q d)+2 ≤ (b+2)*V := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hH) (by omega)
  have hx : workBits B (Tiles_C208 q l) (Tiles_C208 q d) (keyWidth q d) w ^3 ≤ A^3*P := by
    apply (Nat.pow_le_pow_left (digitWidths B q h w).1 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
  have hw : (w+1)^e ≤ P :=
    (Nat.pow_le_pow_left (show w+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  have hvp : 1 ≤ V*P := Nat.mul_pos hV hP
  apply (childCost_le B (Tiles_C208 q l) (Tiles_C208 q d) _ w C e).trans
  calc
    _ ≤ 2*(V*P) + 600*b*(3*V)*(A^3*P) + b*V*C*P + 2400*((b+2)*V)*(A^3*P) := by
      change 2 + 600*b*_ * _ + b*_ * C * _ + 2400*(b*_+2)*_ ≤ _
      gcongr
      · omega
    _ = V * childFactor b A C * P := by unfold childFactor; ring

/-- All levels of the tower use a common gate bound linear in the full
product-cover volume and polynomial in the depth and numerical bit width. -/
theorem digitCost_uniform (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w d : ℕ, 1 ≤ d → d+1 ≤ l →
      digitCost B q d l w U t C e ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  let b := Fintype.card B
  let K := 90*q
  let M := 7^(3*q)
  let A := widthFactor b q
  let E := childFactor b A C
  let p := t+e+3
  let D := 3*K+1+5*M*K+1+M*q*(90+U)+(1+M*E+M*((15*A+3)*M+1))+K*(4*M+1)
  refine ⟨D,p,?_⟩
  intro l w d hd hl
  let V := Fintype.card (Tiles_C208 q l)
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP : S ≤ P := by
    simpa only [pow_one] using Nat.pow_le_pow_right hS (show 1 ≤ p by dsimp [p]; omega)
  have h1 : 1 ≤ P := hS.trans hP
  have hVP : 1 ≤ V*P := Nat.mul_pos hV h1
  have hPV : P ≤ V*P := Nat.le_mul_of_pos_left _ hV
  have hH : Fintype.card (Tiles_C208 q (d+1)) ≤ V := card_mono q hl
  have hF : Fintype.card (Tiles_C208 q d) ≤ V := card_mono q (by omega)
  have hM : childCount q d ≤ M := childCount_le q d hd
  have hkd : keyWidth q d ≤ K*P :=
    (key_width q (show d ≤ l by omega)).trans (Nat.mul_le_mul_left _ hP)
  have hk : keyWidth q (d+1) ≤ K*P :=
    (key_width q hl).trans (Nat.mul_le_mul_left _ hP)
  have hku : keyWidth q (d+1) ≤ K*(V*P) := hk.trans (Nat.mul_le_mul_left _ hPV)
  have hW : width (d+1) ≤ 30*P :=
    Nat.mul_le_mul_left _ ((show d+1+1 ≤ S by dsimp [S]; omega).trans hP)
  have ht : (d+1+1)^t ≤ P :=
    (Nat.pow_le_pow_left (show d+1+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right hS (show t ≤ p by dsimp [p]; omega))
  have hscore : scoreBits B (Tiles_C208 q (d+1)) w ≤ A*(V*P) :=
    (digitWidths B q hl w).2.trans (Nat.mul_le_mul_left _ (hP.trans hPV))
  have hchild : childCost B (Tiles_C208 q l) (Tiles_C208 q (d+1)) (keyWidth q (d+1)) w C e ≤ V*E*P :=
    child_cost_bound B q hl w C e p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hf : (childrenFrame q d).size ≤ V*(3*(K*P)+P)+(M*(K*P))*(V*4+V) := by
    apply (childrenFrame_size q d).trans
    gcongr
  unfold digitCost
  calc
    _ ≤ (V*(3*(K*P)+P)+(M*(K*P))*(V*4+V)) + (V*P) +
        (M*(V*q))*(3*(30*P)+U*P) +
        (V*P+M*(V*E*P)+M*((15*(A*(V*P))+3*(V*P))*M+(V*P))) +
        (K*(V*P))*(4*M+1) := by
      gcongr
      · omega
    _ = V*D*P := by unfold D; ring

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckRefinementFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- All the refinement steps share a single physical input. The chosen output
is exactly the canonical first-minimizing translation of the full tower. -/
theorem refinement_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ k w : ℕ,
      ∃ f : Frame (CountBits B q (1+k) w) (Fin (keyWidth q (1+k))),
      f.size ≤ Fintype.card (Fin q → Deck (1+k))*D*(1+k+w+1)^p ∧
      ∀ (z : CountBits B q (1+k) w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 (1+k) (centeredPrior z base) (candidateCounts z) mean 1 k le_rfl =
          some v ∧ f.eval z = keyWord q (1+k) v := by
  obtain ⟨U,t,C,e,hdigit⟩ := digit_frames
  obtain ⟨D,p,hcost⟩ := digitCost_uniform B q U t C e
  refine ⟨D+keyWidth q 1,p+1,?_⟩
  intro k w
  let l := 1+k
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let stepCost := V*D*S^p
  have build (j : ℕ) (hj : 1+j ≤ l) :
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q (1+j))),
      f.size ≤ keyWidth q 1+j*stepCost ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v, refineDigits q 1 l (centeredPrior z base) (candidateCounts z) mean 1 j hj = some v ∧
          f.eval z = keyWord q (1+j) v := by
    induction j with
    | zero =>
      let src := Frame.initial (Empty.elim : Empty → CountBits B q l w)
      let literal (b : Fin (keyWidth q 1)) :
          BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr Empty :=
        .const (keyWord q 1 1 b)
      refine ⟨src.step literal, ?_, ?_⟩
      · simpa [src] using Frame.step_size_le src literal 1 (fun _ => le_rfl)
      · intro z base mean _
        exact ⟨1,rfl,funext fun b => (Frame.step_eval src literal z b).trans rfl⟩
    | succ j ih =>
      obtain ⟨prev,hp,he⟩ := ih (by omega)
      obtain ⟨next,hn,he'⟩ := hdigit B q (1+j) l w hj
      refine ⟨next.subst prev.withInput, ?_, ?_⟩
      · have hnext : next.size ≤ stepCost := hn.trans (hcost l w (1+j) (by omega) hj)
        simpa only [Frame.subst_size,Frame.withInput_size,Nat.succ_mul,Nat.add_assoc] using
          Nat.add_le_add hp hnext
      · intro z base mean fits
        obtain ⟨u,hu,hu'⟩ := he z base mean fits
        obtain ⟨v,hv,hv'⟩ := he' z u base mean fits
        have hread : prev.withInput.eval z = Sum.elim z (keyWord q (1+j) u) := by
          funext i
          cases i <;> simp [hu']
        refine ⟨v, ?_, ?_⟩
        · rw [refineDigits,hu,Option.bind_some]
          exact hv
        · funext b
          rw [Frame.subst_eval,hread]
          exact congrFun hv' b
  obtain ⟨f,hf,he⟩ := build k le_rfl
  refine ⟨f, ?_, he⟩
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hk : k ≤ S := by dsimp [S,l]; omega
  have hroot : keyWidth q 1 ≤ V*(keyWidth q 1)*S^(p+1) :=
    (Nat.le_mul_of_pos_left _ hV).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS))
  calc
    f.size ≤ keyWidth q 1 + k*stepCost := hf
    _ ≤ V*(keyWidth q 1)*S^(p+1) + S*stepCost :=
      Nat.add_le_add hroot (Nat.mul_le_mul_right stepCost hk)
    _ = V*(D+keyWidth q 1)*S^(p+1) := by dsimp only [stepCost]; rw [pow_succ]; ring

/-- A circuit whose size is linear in the volume up to a polynomial in depth
and word length outputs a translation meeting the unconditional squared-
deviation bound for the actual input counts, including arbitrary rational
centering constants. -/
theorem translationChoice_frames (B : Type) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ (l w : ℕ), 1 ≤ l →
      ∃ f : Frame (CountBits B q l w) (Fin (keyWidth q l)),
      f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (base mean : B → ℚ),
        (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
        ∃ v : Fin q → Deck l, f.eval z = keyWord q l v ∧
          CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean v ≤
            (∑ h, CoverDeck.increment (centeredPrior z base) (candidateCounts z) mean h) /
              Fintype.card (Fin q → Deck l) := by
  obtain ⟨D,p,make⟩ := refinement_frames B q
  refine ⟨D,p,?_⟩
  intro l w hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨f,hs,he⟩ := make k w
  refine ⟨f,hs,?_⟩
  intro z base mean fits
  obtain ⟨v,hv,hev⟩ := he z base mean fits
  obtain ⟨u,hu,havg⟩ := refineDigits_uniform q k (centeredPrior z base) (candidateCounts z) mean
  rw [hv,Option.some.injEq] at hu
  exact ⟨v,hev,hu.symm ▸ havg⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting PackedDeckScore

private theorem log_lanes (m q l : ℕ) :
    Nat.clog 2 (m*Fintype.card (Fin q → Deck l)+2) ≤ m+2+keyWidth q l := by
  have h : Fintype.card (Fin q → Deck l) ≤ 2^(keyWidth q l) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  calc
    _ ≤ m*2^(keyWidth q l)+2*2^(keyWidth q l) := Nat.add_le_add (Nat.mul_le_mul_left m h)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    _ = (m+2)*2^(keyWidth q l) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (m+2).lt_two_pow_self.le

private theorem key_le (q l w : ℕ) : keyWidth q l ≤ (keyBound q).eval (l+w+1) := by
  change q*(30*(l+1)*3) ≤ 90*q*(l+w+1)
  calc
    _ = 90*q*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem channel_le (B : Type*) [Fintype B] (q l w C e M z : ℕ) :
    PackedDeckCandidate.channelCost B (Fin q → Deck l) w C e M z ≤
      Fintype.card (Fin q → Deck l) * (channelBound B q C e M z).eval (l+w+1) := by
  let G := Fin q → Deck l
  let V := Fintype.card G
  let b := Fintype.card B
  let S := l+w+1
  let L := batchBits B Unit + ((keyBound q).eval S+3) + S + 1
  have hv : 1 ≤ V := Fintype.card_pos
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hw' : w ≤ S := by omega
  have hkey := key_le q l w
  have hlog := log_lanes 1 q l
  have hg : batchBits G Unit ≤ (keyBound q).eval S+3 := by
    change Nat.clog 2 (V+1) ≤ _
    have hl : Nat.clog 2 (V+1) ≤ Nat.clog 2 (V+2) := Nat.clog_mono_right _ (by omega)
    simp only [one_mul] at hlog
    dsimp [S,V,G] at *; omega
  have hL : PackedDeckCandidate.workBits B G w ≤ L := by
    dsimp only [PackedDeckCandidate.workBits,L]; omega
  have hcount : V+2 ≤ 3*V := by omega
  have hscalar : 9*(M*(w+1)^z+w*(16*w+22)+1) ≤ V*(9*(M*S^z+S*(16*S+22)+1)) :=
    (show _ ≤ 9*(M*S^z+S*(16*S+22)+1) by gcongr).trans (Nat.le_mul_of_pos_left _ hv)
  have hsum : 2400*(b+2)*PackedDeckCandidate.workBits B G w^3 ≤ V*(2400*(b+2)*L^3) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3)).trans (Nat.le_mul_of_pos_left _ hv)
  apply (PackedDeckCandidate.channelCost_le B G w C e M z).trans
  calc
    _ ≤ V + b*(2*V+7200*(3*V)*L^3+V*(C*S^e)+V*(9*(M*S^z+S*(16*S+22)+1))) +
        V*(2400*(b+2)*L^3) := by
      change 1+b*(2+7200*(V+2)*_+V*(C*(w+1)^e)+9*(M*(w+1)^z+w*(16*w+22)+1))+
        2400*(b+2)*_ ≤ _
      gcongr
      omega
    _ = V*(channelBound B q C e M z).eval S := by
      simp only [channelBound,L,b,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_const,TimeBound.eval_numeral,TimeBound.eval_variable]; ring

private theorem mean_le (m q l w U t : ℕ) :
    PackedDeckMean.meanCost (Fin q → Deck l) m w U t ≤
      Fintype.card (Fin q → Deck l) * (meanBound m q U t).eval (l+w+1) := by
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let A := m+2 + (keyBound q).eval S + S + 1
  have hV : 1 ≤ V := Fintype.card_pos
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hw : w ≤ S := by omega
  have hn : m*V+1 ≤ (m+1)*V := by rw [add_mul,one_mul]; omega
  have hn' : m*V+1+1 ≤ (m+2)*V := by rw [add_mul]; omega
  have hb : Nat.clog 2 (m*V+1+1)+w+1 ≤ A := by
    change Nat.clog 2 (m*V+2)+w+1 ≤ A
    have h := log_lanes m q l
    have hk := key_le q l w
    dsimp only [A,S,V] at *; omega
  apply (PackedDeckMean.meanCost_le (Fin q → Deck l) m w U t).trans
  calc
    _ ≤ ((m+1)*V)*(2*S) + (V+((m+1)*V)*(U*S^t)+2400*((m+2)*V)*A^3) := by
      change (m*V+1)*(2*w)+(1+(m*V+1)*(U*(w+1)^t)+2400*(m*V+1+1)*_ ) ≤ _
      gcongr
    _ = V*(meanBound m q U t).eval S := by
      simp only [meanBound,A,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_variable]; ring

/-- The motion scoring, mean update, and two selected count banks together
cost one factor of actual product-tile volume times a polynomial in the sum
of the cover depth and count width. The polynomial is common to every pack. -/
theorem packCost_uniform (B : Type*) [Fintype B] (q m U t C e M z : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
        Fintype.card (CountBits B q l w)*(4*m+1) ≤
          Fintype.card (Fin q → Deck l)*D*(l+w+1)^p := by
  let b := Fintype.card B
  let X := TimeBound.variable
  let A : TimeBound := X + .const (Nat.clog 2 (b+1)) + 1
  let choice : TimeBound := .const (m*m)*A*(16*A+22) + .const m*((15*A+3)*.const m+1)
  let budget := (1 + .const b * meanBound m q U t) +
    (1 + .const (m*2)*channelBound B q C e M z + choice) + .const (2*b)*X*.const (4*m+1)
  obtain ⟨D,p,_,_,hg⟩ := budget.growth
  refine ⟨D,p,?_⟩
  intro l w
  let G := Fin q → Deck l
  let V := Fintype.card G
  let S := l+w+1
  have hV : 1 ≤ V := Fintype.card_pos
  have hw : w ≤ S := by dsimp [S]; omega
  have ha : sumBits B w + 1 ≤ A.eval S := by
    change w + Nat.clog 2 (b+1) + 1 ≤ S + Nat.clog 2 (b+1) + 1; omega
  have hsel : m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) +
        m*((15*(sumBits B w+1)+3)*m+1) ≤ V*choice.eval S := by
    apply (Nat.le_mul_of_pos_left _ hV).trans'
    change _ ≤ m*m*A.eval S*(16*A.eval S+22)+m*((15*A.eval S+3)*m+1)
    gcongr
  have hcard : Fintype.card (CountBits B q l w) = 2*b*V*w := by
    simp only [CountBits,b,V,G,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring
  have hm := mean_le m q l w U t
  have hc := channel_le B q l w C e M z
  calc
    _ ≤ (V+b*(V*(meanBound m q U t).eval S)) +
        (V + m*2*(V*(channelBound B q C e M z).eval S) + V*choice.eval S) +
        2*b*V*S*(4*m+1) := by
      rw [hcard]
      unfold PackedDeckMean.candidateCost
      rw [Nat.add_assoc (1+m*2*_) (m*m*_ *_) (m*_)]
      gcongr
    _ = V*budget.eval S := by
      simp only [budget,X,TimeBound.eval_mul,TimeBound.eval_add,TimeBound.eval_const,
        TimeBound.eval_variable,TimeBound.eval_numeral]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left V (hg S (by dsimp [S]; omega))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckShiftBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedHistogram ParseBatchSort PackedDeckScore VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

private theorem reader_size {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    (reader q l w b).size ≤ queryCost (batchBits (Tiles_C209 q l) (Tiles_C209 q l)) (keyWidth q l) w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  simp [queryCost,batchBits]

private theorem add_mod {σ : Type*} {w : ℕ} (x : σ → Bool) (a b : Fin w → Expr σ) :
    wordValue x (addWord a b) = (wordValue x a + wordValue x b) % 2^w := by
  have h := sumWord_value_carry x false a b
  simp only [Bool.toNat_false,Nat.add_zero] at h
  rw [← h,Nat.mul_comm _ (2^w),Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

private theorem raw_frames :
    ∃ C e : ℕ, ∀ (B : Type*) [Fintype B] (q l w : ℕ),
      ∃ f : Frame (Raw B q l w) (B × Tiles_C209 q l × Fin w),
        f.size ≤ rawCost B q l w C e ∧
        ∀ (z : CountBits B q l w → Bool) (h : Tiles_C209 q l) (b : B) (g : Tiles_C209 q l),
          value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
            (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,translate⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro B inst q l w
  obtain ⟨keys,hkeys,evalKeys⟩ := translate q l 1
  let lift : Frame (Raw B q l w) (Fin 1 × Fin (keyWidth q l)) := Frame.initial (fun p => .inr p.2)
  let shifted := (keys.subst lift).select (fun p : Tiles_C209 q l × Fin (keyWidth q l) => (0,p))
  let start : Frame (Raw B q l w) (Mid B q l w) := Crossing.parallelFrame (Frame.initial Sum.inl) shifted
  obtain ⟨reads,hs,he⟩ := Crossing.exists_parallelFrames
    (out := fun _ : B => Tiles_C209 q l × Fin w) (reader q l w)
  let bank := reads.withInput.subst start
  let old (b : B) (g : Tiles_C209 q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles_C209 q l × Fin w)) :=
    .input (.inl (.inl (false,b,g,j)))
  let moved (b : B) (g : Tiles_C209 q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles_C209 q l × Fin w)) :=
    .input (.inr ⟨b,(g,j)⟩)
  let sums (p : B × Tiles_C209 q l × Fin w) := addWord (old p.1 p.2.1) (moved p.1 p.2.1) p.2.2
  refine ⟨bank.step sums,?_,?_⟩
  · have hstart : start.size ≤ 1+(Fintype.card (Tiles_C209 q l)*q)*(3*width l+C*(l+1)^e) := by
      simpa [start,shifted,lift] using hkeys
    have hr := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => reader_size q l w b)
    have hreads : reads.size ≤ 1+Fintype.card B * queryCost (batchBits (Tiles_C209 q l) (Tiles_C209 q l)) (keyWidth q l) w := by
      simpa using hs.trans (Nat.add_le_add_left hr 1)
    have hb := Nat.add_le_add hstart hreads
    rw [show start.size+reads.size = bank.size by simp [bank]] at hb
    have hadd := Frame.step_size_le bank sums (16*w+22) (fun p =>
      sumWord_size_le false (old p.1 p.2.1) (moved p.1 p.2.1) 1 (fun _ => le_rfl) (fun _ => le_rfl) p.2.2)
    simpa [rawCost,Fintype.card_prod] using hadd.trans (Nat.add_le_add_right hb _)
  · intro z h b g
    let x : Raw B q l w → Bool := Sum.elim z (keyWord q l h)
    let y : Mid B q l w → Bool := Sum.elim z (fun p => keyWord q l (h*p.1) p.2)
    have hl : lift.eval x = fun p => keyWord q l h p.2 := by
      funext i; exact Frame.initial_eval _ _ _
    have hstart : start.eval x = y := by
      funext p
      rcases p with a | ⟨v,j⟩
      · simp [start,x,y]
      · simpa only [start,Crossing.parallelFrame_eval_inr,shifted,Frame.select_eval,Frame.subst_eval,hl,y,
          Sum.elim_inr] using evalKeys (fun _ => h) 0 v j
    have hread (v : Tiles_C209 q l) (j : Fin w) : (reader q l w b).eval y (v,j) = z (true,b,h*v,j) :=
      PackedLookup.lookup_bits (layout (Tiles_C209 q l) (Tiles_C209 q l)) (productKey q l) (candidate b)
        request y v (h*v) rfl j
    have ha : wordValue (bank.eval x) (old b g) = physicalCount z false b g := by
      apply congrArg value
      funext j
      simp [bank,old,hstart,y,StatementCircuit.Expr.eval]
    have hb : wordValue (bank.eval x) (moved b g) = physicalCount z true b (h*g) := by
      apply congrArg value
      funext j
      simp only [bank,moved,StatementCircuit.Expr.eval,Frame.subst_eval,hstart,Frame.withInput_eval_inr,
        he,hread]
    change value (fun j => (bank.step sums).eval x (b,g,j)) = _
    simp only [Frame.step_eval]
    exact (add_mod (bank.eval x) (old b g) (moved b g)).trans (by rw [ha,hb])

private theorem rawCost_uniform (B : Type*) [Fintype B] (q C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, rawCost B q l w C e ≤ Fintype.card (Tiles_C209 q l)*D*(l+w+1)^p := by
  let A := 180*q+2
  let b := Fintype.card B
  let p := e+3
  let D := 2 + q*(90+C) + b*600*A^3 + b*38
  refine ⟨D,p,?_⟩
  intro l w
  let V := Fintype.card (Tiles_C209 q l)
  let S := l+w+1
  let k := keyWidth q l
  let T := batchBits (Tiles_C209 q l) (Tiles_C209 q l)
  let P := S^p
  have hv : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP (i : ℕ) (hi : i ≤ p) : S^i ≤ P := Nat.pow_le_pow_right hS hi
  have hSP : S ≤ P := by simpa only [pow_one] using hP 1 (by dsimp [p]; omega)
  have hVP : 1 ≤ V*P := Nat.mul_pos hv (hS.trans hSP)
  have hk : k ≤ (90*q)*S := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = (90*q)*(l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [S]; omega)
  have hV : V ≤ 2^k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hT : T ≤ k+1 := by
    apply Nat.clog_le_of_le_pow
    change V+V ≤ _
    rw [pow_succ]; omega
  have hpad : 2^T ≤ 4*V := by
    have h := (layout_size (Tiles_C209 q l) (Tiles_C209 q l) (Nat.add_pos_left hv _)).le
    change 2^T ≤ 2*(V+V) at h
    omega
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hwidth : T+k+w+1 ≤ A*S := by
    have he : A*S = 2*((90*q)*S)+2*S := by unfold A; ring
    omega
  have hq : queryCost T k w ≤ (4*V)*(150*(A^3*P)) := by
    apply (queryCost_le ..).trans
    gcongr
    exact (Nat.pow_le_pow_left hwidth 3).trans ((mul_pow ..).trans_le
      (Nat.mul_le_mul_left _ (hP 3 (by dsimp [p]; omega))))
  have hw : width l ≤ 30*P := Nat.mul_le_mul_left _ ((show l+1 ≤ S by dsimp [S]; omega).trans hSP)
  have hc : (l+1)^e ≤ P := (Nat.pow_le_pow_left (show l+1 ≤ S by dsimp [S]; omega) e).trans
    (hP e (by dsimp [p]; omega))
  have ha : w*(16*w+22) ≤ 38*P := by
    calc
      _ ≤ S*(16*S+22*S) := by gcongr <;> omega
      _ = 38*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hP 2 (by dsimp [p]; omega))
  unfold rawCost
  change 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*(V*w))*(16*w+22) ≤ _
  calc
    _ = 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*V)*(w*(16*w+22)) := by ring
    _ ≤ V*P+(V*q)*(3*(30*P)+C*P)+(V*P+b*((4*V)*(150*(A^3*P))))+(b*V)*(38*P) := by gcongr
    _ = V*D*P := by unfold D; ring

/-- Apply the selected left translation to all candidate bins and add the
previous bin counts at the original tiles. The bit-level update computes the
sum modulo its width for arbitrary inputs, and its gates cost one full-cover
volume times a polynomial in depth and bit width. -/
theorem shiftBank_frames (B : Type*) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, ∃ f :
      Frame (CountBits B q l w ⊕ Fin (keyWidth q l)) (B × (Fin q → Deck l) × Fin w),
      f.size ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (h : Fin q → Deck l) (b : B) (g : Fin q → Deck l),
        value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
          (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,make⟩ := raw_frames
  obtain ⟨D,p,bound⟩ := rawCost_uniform B q C e
  refine ⟨D,p,?_⟩
  intro l w
  obtain ⟨f,hf,he⟩ := make B q l w
  exact ⟨f,hf.trans (bound l w),he⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSewnLocality
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Cover Crossing Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {D : ℕ} {d : ℕ}

/-- Any internal profile cable, including selector and feeder cables,
has its quotient midpoint within twice the radius of the projected center. -/
theorem SeedChart.internal_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v w : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π (c.atSite w)) / 2) :
    dist mid (π c.center) ≤ 2*c.radius := by
  have h1 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)
  have h2 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr w hw)
  simpa using midpoint_near_center (err := 0) h1 (by simpa using h2) hm

/-- A hook joins an inserted site to the projection of a separately lifted
old endpoint. Its midpoint is in the same bounded deck neighborhood. -/
theorem SeedChart.hook_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (terminal : Fin D × Bool)
    (lift : HyperbolicHost I) {err : ℝ} (hclose : dist lift (c.atTerminal terminal) ≤ err)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π lift) / 2) :
    dist mid (π c.center) ≤ 2*c.radius + err/2 := by
  apply midpoint_near_center ((hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)) _ hm
  apply (hπ _ _).trans
  have h := dist_triangle lift (c.atTerminal terminal) c.center
  rw [Epoch.SeedChart.dist_atTerminal_center c hr] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- For a fixed locality radius, both the degree of the tile-address relation
and its reverse degree have uniform bounds at all quotient levels. Any chosen
pair of points in this radius automatically meets the membership requirement
of the sewn-profile concentration theorem. -/
theorem quotient_seed_neighbors (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1)) × B),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ → ∀ b : B,
        (productTileName d x,b) ∈ near (productTileName d y) := by
  obtain ⟨M,hM⟩ := exists_local_deck_moves (I := I) ρ
  refine ⟨M,?_⟩
  intro d
  obtain ⟨moves,hcard,h⟩ := hM d
  refine ⟨donorNeighbors moves,fun o => (donorNeighbors_card moves o).trans
    (Nat.mul_le_mul_right _ hcard),?_,?_⟩
  · intro a
    convert! (donorNeighbors_fanOut moves a).trans hcard using 2
    ext o
    simp
  · intro x y hxy b
    obtain ⟨m,hm,he⟩ := h x y hxy
    exact mem_donorNeighbors moves hm he

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochPhysicalMidpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m d : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type*} {bits : P → ℕ} {I B : Type} [Fintype I] [Fintype B]

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B)))
    (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B))) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)

/-- The actual midpoints of new hooks and internal profile cables are at
bounded distance from the common seed center. -/
theorem Placement.new_midpoints_near_center {h ν : ℝ} (hν : 0 ≤ ν) (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    (∀ a (k : (layout p.layout bin perm m).CutPorts (t.part a)),
      dist (g.outputMidpoint p bin perm e positive q (.inl (t.includePort a k)))
        (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) ∧
    ∀ a (x : (G a).Edge), dist (g.outputMidpoint p bin perm e positive q (.inr (.inr ⟨a,x⟩)))
      (g.project a (g.chart a).center) ≤ 2*h := by
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  let N := physical p bin perm e positive q
  let pos := g.postSites p bin perm e positive q
  let mid := g.outputMidpoint p bin perm e positive q
  let site (a : ((I → Deck (d+1)) × B)) (v : (G a).Site) := g.project a ((g.chart a).atSite ((G a).position v))
  have halves (x : N.Edge) : dist (mid x) (pos (N.src x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 ∧
      dist (mid x) (pos (N.dst x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 := surfaceMidpoint_dist _ _
  constructor
  · intro a k
    let x : N.Edge := .inl (t.includePort a k)
    have hs : pos (N.src x) = g.project a (g.lift a k) := by rw [g.projects]; cases k <;> rfl
    have hd : pos (N.dst x) = site a ((G a).attach k) := by
      change t.parallelSites G site ((t.parallel G).attach (t.includePort a k)) = _
      exact congrArg (t.parallelSites G site) (t.attach_include G a k)
    have hm := (halves x).2
    rw [hs,hd,dist_comm (g.project a (g.lift a k))] at hm
    have hd0 := (g.chart a).hook_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a) _
      ((G a).in_ball ((G a).attach k)) _ _ (fits.2 a k) hm.le
    have hν8 : 0 ≤ ν/8 := by positivity
    have hh := mul_le_mul_of_nonneg_left (fits.1 a).2 hν8
    linarith only [hd0,(fits.1 a).2,hh]
  · intro a x
    let y : N.Edge := .inr (.inr ⟨a,x⟩)
    have hd0 := (g.chart a).internal_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a)
      _ _ ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x)) (halves y).1.le
    linarith only [hd0,(fits.1 a).2]

/-- All three midpoint support implications required by the second row of
(6.3) follow from the chart fit and the actual tile addresses of input
midpoints and seed centers. The neighborhood sizes are uniform in the depth. -/
theorem physical_midpoint_support (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset (((I → Deck (d+1)) × B)),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B))) (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B)))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ q : Counts e p bin perm,
      let t := partition p.layout bin perm m
      let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
      (∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ t.selected}),
        g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o) ∧
      (∀ o a k, g.inTile p bin perm e positive q tile o (.inl (t.includePort a k)) → perm 0 a ∈ near o) ∧
      ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o := by
  obtain ⟨M,hM⟩ := quotient_seed_neighbors (I := I) (B := B) (2*h + ν/8*h)
  refine ⟨M,?_⟩
  intro d
  obtain ⟨near,hin,hout,hmem⟩ := hM d
  refine ⟨near,hin,hout,?_⟩
  intro P bits p bin perm positive g fits oldMid addr hbin hctr q t tile
  have hr : 0 ≤ ν/8*h := by positivity
  let mid := g.outputMidpoint p bin perm e positive q
  have seed (a : ((I → Deck (d+1)) × B)) (x : (physical p bin perm e positive q).Edge)
      (hd : dist (mid x) (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) :
      perm 0 a ∈ near (tile x) := by
    have H := hmem _ _ ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr a] at H
    exact H
  have hdist := g.new_midpoints_near_center p bin perm e positive q hν fits
  constructor
  · intro o c hc
    obtain ⟨hc,_,rfl⟩ := hc
    have hact : (bin c.val.1).isSome = true := hc
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨he,ht,hd⟩ := hbin _ _ ha
    let x : (physical p bin perm e positive q).Edge := .inr (.inl c)
    have hm : dist (mid x) (g.old (p.layout.src c.val.1)) =
        dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1))/2 := (surfaceMidpoint_dist _ _).1
    have htri := dist_triangle (oldMid c.val.1) (g.old (p.layout.src c.val.1)) (mid x)
    rw [dist_comm (g.old (p.layout.src c.val.1)) (mid x),hm] at htri
    have hclose : dist (oldMid c.val.1) (mid x) ≤ 2*h + ν/8*h := by
      linarith only [htri,hd,g.bin_length _ _ ha,(fits.1 a).2,hr]
    have H := hmem _ _ hclose a.2
    rw [← ht] at H
    simpa only [he] using H
  · constructor
    · intro o a k hc
      rw [←hc.2.2]; exact seed _ _ (hdist.1 a k)
    · intro o a x hc
      rw [←hc.2.2]; exact seed _ _ ((hdist.2 a x).trans (by linarith only [hr]))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPhysicalRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- Dividing each population by the positive input multiplicity divides
the actual concentration by the same multiplicity. -/
theorem tileNorm_div {T : Type*} [Fintype T] (f : T → ℝ) {k : ℝ} (hk : 0 < k) :
    tileNorm (fun t => f t / k) = tileNorm f / k := by
  have hE : binEnergy (fun t => f t / k) = binEnergy f / k^2 := by
    simp only [binEnergy, div_pow, sum_div]
  rw [tileNorm, tileNorm, hE, Real.sqrt_div (show 0 ≤ binEnergy f from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hk.le,
    mul_div_assoc]

variable {B : Type} [Fintype B] {d : ℕ} {P : Type*} {bits : P → ℕ}

set_option maxHeartbeats 1500000 in
/-- A uniform coefficient for both lines of (6.3) at one prepared round.
The mean factor may be the inverse of its minimum positive segment
length, and the motion factor comes from its bounded tile predecessors.
The same estimates hold on every realized branch in every sufficiently
deep quotient satisfying the displayed input midpoint and bin identities. -/
theorem physical_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {B : Type} [Fintype B]
      (meanFactor motionFactor : ℝ), 0 ≤ meanFactor → 0 ≤ motionFactor →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d k : ℕ), 0 < k → ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
      (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (positive : p.layout.Edge → Bool)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))), g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (mean : ((I → Deck (d+1)) × B) → ℝ) (Xmax V : ℝ), 0 ≤ Xmax →
        (Fintype.card (I → Deck (d+1)) : ℝ) ≤ V →
        let W := g.input p bin perm / k
        W / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
        Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (binEnergy mean) ≤ meanFactor * W →
        Real.sqrt (Fintype.card (I → Deck (d+1))) *
          Real.sqrt (binEnergy fun a => count p.layout bin a / k - mean a) ≤ motionFactor * Xmax / Real.sqrt k →
        ∀ q : Counts e p bin perm,
        g.result e p bin perm positive q / k ≤ max 0 (1-(ν/2)/2) * W +
          C * (Real.sqrt k)⁻¹ * Xmax + C * V ∧
        g.outputConcentration p bin perm e positive q / k ≤ C * (W + (Real.sqrt k)⁻¹ * Xmax) := by
  obtain ⟨ν,hν,h,hh,length⟩ := normalized_length (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨M,locality⟩ := physical_midpoint_support (I := I) (B := B) e h ν hh.le hν.le
  let G : ℝ := ((1 + profileWidthBound e : ℕ) : ℝ) *
    Real.sqrt (((M * Fintype.card B : ℕ) : ℝ) * M)
  let E := (ν/2) * ((D : ℝ) * (2*h * Real.sqrt (Fintype.card B)))
  let R := (ν/2) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))
  let C := max (max (E*v) R) (max (G*u) (G*v))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ C := (mul_nonneg hE hv).trans ((le_max_left ..).trans (le_max_left ..))
  have hEv : E*v ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hR : R ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hGu : G*u ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hGv : G*v ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro d k hk P bits p bin perm positive g fits oldMid addr hbin hctr mean X V hX hV W half hmean dev q
  let T := I → Deck (d+1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw : 0 ≤ W := by
    apply div_nonneg _ hk'.le
    unfold Placement.input chargedLength
    apply sum_nonneg
    intro x _; split_ifs <;> positivity
  obtain ⟨near,hin,hout,hs⟩ := locality d
  obtain ⟨hret,hhook,hnew⟩ := hs p bin perm positive g fits oldMid addr hbin hctr q
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  have hlen := length p bin perm positive g fits k hk' mean _ half dev q
  have hconc := normalized_concentration p bin perm e hm positive g q tile addr
    (fun c a hc => (hbin c a hc).1) near hret hhook hnew (M*Fintype.card B) M hin (fun a => by
      apply le_trans _ (hout a)
      apply Nat.le_of_eq
      apply congrArg Finset.card
      ext o
      simp) mean hk' hmean dev
  let n := fun o => (testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) : ℝ)
  change tileNorm (fun o => n o / k) ≤ G * (u*W + v*X/Real.sqrt k) at hconc
  rw [tileNorm_div n hk'] at hconc
  have hsum : (∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) ≤
      (Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ))) := by
    calc
      _ ≤ ∑ _ : T × B, 2*h * (D*m : ℕ) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by simp [Fintype.card_prod]; ring
  have hsum0 : 0 ≤ ∑ a, (2*(g.chart a).radius) * (D*m : ℕ) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg (by norm_num) (fits.1 a).1) (Nat.cast_nonneg _)
  have hround : (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / k) ≤ C*V := by
    have hr0 : 0 ≤ R := by dsimp [R]; positivity
    calc
      _ ≤ (ν/2) * ((Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))) :=
        mul_le_mul_of_nonneg_left ((div_le_self hsum0 hk1).trans hsum) (by positivity)
      _ = R * Fintype.card T := by dsimp [R]; ring
      _ ≤ R * V := mul_le_mul_of_nonneg_left hV hr0
      _ ≤ C * V := mul_le_mul_of_nonneg_right hR ((Nat.cast_nonneg _).trans hV)
  constructor
  · refine hlen.trans (add_le_add (add_le_add ?_ ?_) hround)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) hw
    · calc
        _ = E*v * t * X := by dsimp [E,t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEv ht) hX
  · change tileNorm n / k ≤ _
    refine hconc.trans ?_
    calc
      _ = G*u * W + (G*v)*(t*X) := by dsimp [t]; ring
      _ ≤ C * W + C*(t*X) :=
        add_le_add (mul_le_mul_of_nonneg_right hGu hw) (mul_le_mul_of_nonneg_right hGv (mul_nonneg ht hX))
      _ = _ := by ring

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochQuotientRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Cover Epoch Finset SeedIntervals
open scoped Classical

variable {D m d : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B]
    {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm)

/-- Each old-side hook end and its new-side attachment lie within a uniform
distance. This estimate applies also to hooks of zero width. -/
theorem Placement.hook_attachment_distance {h ν : ℝ} (hν : 0 ≤ ν)
    (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    ∀ k, dist (g.old (oldHookSite (layout p.layout bin perm m) t.selected k))
      (g.postSites p bin perm e positive q (.inr ((t.parallel G).attach k))) ≤ 2*h + ν/4*h := by
  intro t G k
  obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
  let C := g.chart a
  let π := g.project a
  let v := (G a).attach u
  let x := (G a).position v
  let z := (bundle p.layout bin perm m positive a).terminal u
  have ho : g.old (oldHookSite (layout p.layout bin perm m) t.selected (t.includePort a u)) =
      π (g.lift a u) := by
    refine Eq.trans ?_ (g.projects a u).symm
    cases u <;> rfl
  have hn : g.postSites p bin perm e positive q (.inr ((t.parallel G).attach (t.includePort a u))) =
      π (C.atSite x) :=
    congrArg (fun s => g.postSites p bin perm e positive q (.inr s)) (t.attach_include G a u)
  rw [show t.portIndex ⟨a,u⟩ = t.includePort a u from rfl,ho,hn]
  apply (g.nonexpanding a _ _).trans
  have ht := dist_triangle (g.lift a u) (C.atTerminal z) C.center
  rw [Epoch.SeedChart.dist_atTerminal_center C (fits.1 a).1] at ht
  have hx := Epoch.SeedChart.dist_atSite_center C (fits.1 a).1 x ((G a).in_ball v)
  have hd := dist_triangle (g.lift a u) C.center (C.atSite x)
  rw [dist_comm C.center (C.atSite x)] at hd
  have hz := mul_le_mul_of_nonneg_left (fits.1 a).2 (show 0 ≤ ν/4 by positivity)
  linarith only [hd,ht,hx,fits.2 a u,(fits.1 a).2,hz]

private theorem nearby_tiles {ρ : ℝ} :
    ∃ V : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1))),
      (∀ t, (near t).card ≤ V) ∧ ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
      productTileName d x ∈ near (productTileName d y) := by
  obtain ⟨V,hV⟩ := quotient_seed_neighbors (I := I) (B := Unit) ρ
  refine ⟨V,?_⟩
  intro d
  obtain ⟨near,hin,_,hm⟩ := hV d
  refine ⟨fun t => (near t).image Prod.fst,fun t => card_image_le.trans (by simpa using hin t),?_⟩
  exact fun x y hd => mem_image_of_mem _ (hm x y hd ())

/-- One constant controls the physical descriptor and expanded-record counts
after the simultaneous replacements at every depth. Only the chart fit, the
actual input-midpoint addresses, and the donor seed center's tile are supplied.
All incidence and finite-neighborhood bounds are discharged geometrically. -/
theorem physical_quotient_record_cap (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d, ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B)) (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)),
      (∀ c a, bin c = some a → a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (q : Counts e p bin perm) (expanded : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords p.layout expanded prior payload (fun v => productTileName d (g.old v) = o) ≤ M) →
      let t := partition p.layout bin perm m
      let b := bundle p.layout bin perm m positive
      let j := blocks p.layout bin perm m
      ∀ o, 1 + localRecords (physical p bin perm e positive q) expanded
        (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior)
        (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload)
        (fun v => productTileName d (g.postSites p bin perm e positive q v) = o) ≤ C * (1+M) := by
  classical
  let ρ := 2*h + ν/4*h
  have hr : h ≤ ρ := by dsimp [ρ]; nlinarith only [hh,mul_nonneg hν hh]
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := ρ)
  obtain ⟨L,hL⟩ := quotient_seed_neighbors (I := I) (B := B) ρ
  let S := L * Fintype.card B
  let U := 1 + V + S*V
  refine ⟨1+(3*Fintype.card (Band D)+profilePayloadBound e)*U+S*profileDescriptorBound e,?_⟩
  intro d P _ bits p bin perm positive g fits oldMid hmid hctr q expanded prior payload M hcap t b j o
  obtain ⟨neighbor,hcard,hmem⟩ := hV d
  obtain ⟨seeds,hseeds,_,hseedmem⟩ := hL d
  let near := (seeds o).map (perm 0).symm.toEmbedding
  let tiles := insert o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
  have hnear (a : (I → Deck (d+1)) × B) : a ∈ near ↔ perm 0 a ∈ seeds o := by simp [near]
  have htiles : tiles.card ≤ U := by
    have hbi := card_biUnion_le (s := seeds o) (t := fun a => neighbor a.1)
    have hs : (∑ a ∈ seeds o, (neighbor a.1).card) ≤ S*V :=
      (sum_le_sum (s := seeds o) fun a _ => hcard a.1).trans (by simpa using Nat.mul_le_mul_right V (hseeds o))
    have hi := card_insert_le o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
    have hu := card_union_le (neighbor o) ((seeds o).biUnion (fun a => neighbor a.1))
    have hn := hcard o
    dsimp only [tiles,U]
    omega
  have hncard : near.card ≤ S := (card_map _).le.trans (hseeds o)
  let tile := fun v => productTileName d (g.old v)
  let post := fun v => productTileName d (g.postSites p bin perm e positive q v) = o
  apply physical_records_le p bin perm e hm positive q expanded prior payload tile tiles near post
    M U S hcap htiles hncard
  · intro v hv
    exact (show tile v = o from hv) ▸ mem_insert_self _ _
  · intro k hk
    have he := hmem _ _ (g.hook_attachment_distance p bin perm e positive q hν fits k)
    change productTileName d _ = o at hk
    rw [hk] at he
    exact mem_insert_of_mem (mem_union_left _ he)
  · intro a v hv
    let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
    let x := g.project a ((g.chart a).atSite ((G a).position v))
    have hd : dist x (g.project a (g.chart a).center) ≤ ρ :=
      (g.nonexpanding a _ _).trans ((Epoch.SeedChart.dist_atSite_center _ (fits.1 a).1 _ ((G a).in_ball v)).trans
        ((fits.1 a).2.trans hr))
    have he := hseedmem _ x ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr,show productTileName d x = o from hv] at he
    exact (hnear a).mpr he
  · intro c a ha hc
    obtain ⟨ht,hd⟩ := hmid c (perm 0 a) hc
    have hlen := g.bin_length c (perm 0 a) hc
    have hb : dist (g.old (p.layout.src c)) (oldMid c) ≤ ρ := by
      rw [dist_comm]; linarith only [hd,hlen,(fits.1 (perm 0 a)).2,hr]
    have he := hmem _ _ hb
    rw [←ht] at he
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨_,(hnear a).mp ha,he⟩))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The first hop starts at the distinguished site. -/
theorem hopPosition_first {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val = 0) : hopPosition (s,i) 0 = productOrigin I := by
  simp only [hopPosition,hi,Nat.cast_zero,zero_add,zero_mul,(moveLine s).start]

/-- The last hop ends at the site of the prescribed move. -/
theorem hopPosition_last {L h : ℝ} (s : allowedMoves I L) (i : Fin (hopCount L h))
    (hi : i.val+1 = hopCount L h) : hopPosition (s,i) 1 = translatePoint s.val (productOrigin I) := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have he : (i.val:ℝ)+1 = hopCount L h := by exact_mod_cast hi
  simp only [hopPosition,he,hopLength,mul_div_cancel₀ _ hn,(moveLine s).stop]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Squared midpoint loads are bounded using Cauchy–Schwarz and the fact that every
fixed carry acts as a permutation of the tile names. -/
theorem slotMass_energy [Fintype G] (rows : G → S → ℝ) (offset : S × J → G)
    (hpos : ∀ g s, 0 ≤ rows g s) :
    ∑ b, (slotMass rows offset b)^2 ≤
      (Fintype.card (S × J) : ℝ)^2 * ∑ a, (sourceMass rows a)^2 := by
  let T := Fintype.card (S × J)
  have term (b : G) (t : S × J) : rows (b*(offset t)⁻¹) t.1 ^ 2 ≤ sourceMass rows (b*(offset t)⁻¹)^2 :=
    pow_le_pow_left₀ (hpos _ _) (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)) 2
  calc
    _ ≤ ∑ b, (T:ℝ) * ∑ t : S × J, sourceMass rows (b*(offset t)⁻¹)^2 := by
      apply sum_le_sum
      intro b _
      calc
        _ ≤ (T:ℝ) * ∑ t : S × J, rows (b*(offset t)⁻¹) t.1 ^ 2 := by
          simpa only [T,slotMass,card_univ] using (sq_sum_le_card_mul_sum_sq
            (s := (univ : Finset (S × J))) (f := fun t => rows (b*(offset t)⁻¹) t.1))
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => term b t)) (Nat.cast_nonneg _)
    _ = (T:ℝ) * ∑ t : S × J, ∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2 := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      have he (t : S × J) : (∑ b : G, sourceMass rows (b*(offset t)⁻¹)^2) =
          ∑ b : G, sourceMass rows b^2 :=
        Equiv.sum_comp (Equiv.mulRight ((offset t)⁻¹)) (fun b => sourceMass rows b ^ 2)
      simp_rw [he]
      simp [T,pow_two,mul_assoc]

variable {E : Type*} [Fintype E]

omit [Group G] [Fintype S] [Fintype J] in
/-- Nonnegative wire charges give nonnegative public rows. -/
theorem sourceRows_nonneg (atTile : E → G) (move : E → S) {charge : E → ℝ} (hc : ∀ e, 0 ≤ charge e) :
    ∀ a s, 0 ≤ sourceRows atTile move charge a s := by
  classical
  exact fun _ _ => sum_nonneg fun e _ => by split_ifs <;> simp_all

omit [Group G] [Fintype J] in
/-- Grouping by move preserves the source count. -/
theorem sourceMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) :
    sourceMass (sourceRows atTile move charge) a = ∑ e, if atTile e = a then charge e else 0 := by
  classical
  simp only [sourceMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : atTile e = a <;> simp [h]

/-- The histogram with carries counts exactly the wires whose actual slot lands at the
specified tile. -/
theorem slotMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ)
    (offset : S × J → G) (b : G) :
    slotMass (sourceRows atTile move charge) offset b =
      ∑ e, ∑ j : J, if atTile e * offset (move e,j) = b then charge e else 0 := by
  classical
  simp only [slotMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (move e)]
  · simp [eq_mul_inv_iff_mul_eq]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSitePack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Subdivision preserves the complete tensor on all external port assignments. -/
theorem tensor_subdivided [CommSemiring R] (h : ℝ) : (r.subdivided h).tensor = p.tensor := by
  funext x
  exact p.layout.value_subdivide (r.routes h) p.table x

private theorem site_of_move {e : p.layout.Edge} (he : r.active e) :
    productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
      (translatePoint (r.step e he).val (productOrigin I))) = r.site (p.layout.dst e) := by
  apply PiLp.ext
  intro i
  have hr := congrFun (r.aligned e he) i
  change ((r.origin (p.layout.dst e) i : gamma 1) : Deck (d+1)) =
    ↑(r.origin (p.layout.src e) i) * ↑((r.step e he).val i) at hr
  rw [← QuotientGroup.mk_mul] at hr
  have hs := congrArg (deckSite d) hr.symm
  change projectPoint (d+1) (gammaSL 1 (r.origin (p.layout.src e) i) •
    (gammaSL 1 ((r.step e he).val i) • UpperHalfPlane.I)) = _
  rw [← mul_smul,← map_mul]
  exact hs

/-- The source slot of every charged hop is the translated initial endpoint in the catalog. -/
theorem physical_source {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 0)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change r.site (p.layout.src e) = _
    rw [hopPosition_first _ _ rfl]
    rfl
  · simp only [Network.subdivide,Fin.cases_succ,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_zero]

/-- The target slot of every charged hop is the translated final endpoint in the catalog. -/
theorem physical_target {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e + 1)) :
    r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he, ⟨j.val,r.hop_index he j⟩) 1)) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Network.subdivide,Fin.lastCases_last,physical,Sum.elim_inl]
    rw [hopPosition_last _ _ (by simp [routes,he,hopCount])]
    exact (r.site_of_move he).symm
  · simp only [Network.subdivide,Fin.lastCases_castSucc,physical,Sum.elim_inr,he,reduceDIte,
      hopPosition,Fin.val_castSucc]

/-- Every physically placed charged hop has length at most the chosen subdivision scale. -/
theorem physical_hop_le {e : p.layout.Edge} (he : r.active e) (hh : 0 < h)
    (j : Fin ((r.routes h).interior e + 1)) :
    dist (r.physical h ((p.layout.subdivide (r.routes h)).src ⟨e,j⟩))
      (r.physical h ((p.layout.subdivide (r.routes h)).dst ⟨e,j⟩)) ≤ hopLength h (r.step e he) := by
  rw [r.physical_source he,r.physical_target he]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans
    (dist_hopPosition hh _))

/-- The true network length of the subdivided pack is bounded by the initial total charged
width times the site-move budget. -/
theorem chargedLength_subdivided (hh : 0 < h) :
    chargedLength (p.layout.subdivide (r.routes h)) (r.physical h) (fun j => r.active j.1) ≤
      L * ∑ e, if r.active e then (p.layout.width e : ℝ) else 0 := by
  classical
  unfold chargedLength
  erw [Fintype.sum_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : r.active e
  · simp only [he,ite_true]
    calc
      _ ≤ ∑ _j : Fin ((r.routes h).interior e + 1), (p.layout.width e : ℝ) * hopLength h (r.step e he) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (r.physical_hop_le he hh j) (Nat.cast_nonneg _)
      _ = (p.layout.width e:ℝ)*moveLength (r.step e he).val := by
        have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
        have hc : (r.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc,hopLength]
        field_simp
      _ ≤ _ := by
        rw [mul_comm L]
        exact mul_le_mul_of_nonneg_left (mem_allowedMoves.mp (r.step e he).2).2 (Nat.cast_nonneg _)
  · simp [he]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenRelativeEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Cover Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Pointwise

variable {I : Type*}

private theorem translate_mul (a b : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint (a*b) x = translatePoint a (translatePoint b x) := by
  ext1 i
  change gammaSL 1 (a i*b i) • x i = gammaSL 1 (a i) • (gammaSL 1 (b i) • x i)
  rw [map_mul,mul_smul]

private theorem translate_inv (a : I → gamma 1) (x : HyperbolicHost I) :
    translatePoint a⁻¹ (translatePoint a x) = x := by
  ext1 i
  change gammaSL 1 (a i)⁻¹ • (gammaSL 1 (a i) • x i) = x i
  rw [map_inv, inv_smul_smul]

variable [Fintype I]

/-- Bounded quotient wires with endpoints in a finite relative site catalog
have a finite set of ordered, jointly lifted endpoint pairs, uniform in the level. -/
theorem finite_pairs {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ T : Set (HyperbolicHost I × HyperbolicHost I), T.Finite ∧
      ∀ d (x y : SurfaceHost I (d+1)), relative d x ∈ S → relative d y ∈ S →
        dist x y ≤ L → ∃ t ∈ T, Realizes x y t := by
  classical
  obtain ⟨r,hr⟩ := (hS.image (fun z => dist (productOrigin I) z)).bddAbove
  let moves := {k : I → gamma 1 | moveLength k ≤ r+L+r}
  have hm : moves.Finite := finite_bounded_moves _
  let := hS.fintype
  let := hm.fintype
  let f := fun t : S × moves × S => (t.1.val, translatePoint t.2.1.val t.2.2.val)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hlen
  obtain ⟨u,hu,_⟩ := productProjection_closest_lift (productOrigin I) x
  obtain ⟨v,hv,hd⟩ := productProjection_closest_lift u y
  rw [hu] at hd
  have hux : normalize u ∈ S := by rw [← relative_projection d u,hu]; exact hx
  have hvy : normalize v ∈ S := by rw [← relative_projection d v,hv]; exact hy
  let k := toTile u * (toTile v)⁻¹
  have hk : translatePoint k (normalize v) = translatePoint (toTile u) v := by
    dsimp only [k,normalize]
    rw [translate_mul,translate_inv]
  have hdist : dist (normalize u) (translatePoint k (normalize v)) = dist x y := by
    rw [hk,normalize,(translatePoint_isometry _).dist_eq,hd]
  have hkm : k ∈ moves := by
    change dist (productOrigin I) (translatePoint k (productOrigin I)) ≤ r+L+r
    have hb := hr (show dist (productOrigin I) (normalize u) ∈ _ from ⟨_,hux,rfl⟩)
    have he := hr (show dist (productOrigin I) (normalize v) ∈ _ from ⟨_,hvy,rfl⟩)
    have hlast : dist (translatePoint k (normalize v)) (translatePoint k (productOrigin I)) ≤ r := by
      rw [(translatePoint_isometry k).dist_eq,dist_comm]; exact he
    linarith only [hb,hlast,hdist,hlen,
      dist_triangle (productOrigin I) (normalize u) (translatePoint k (normalize v)),
      dist_triangle (productOrigin I) (translatePoint k (normalize v)) (translatePoint k (productOrigin I))]
  refine ⟨(normalize u,translatePoint k (normalize v)), ⟨(⟨_,hux⟩,⟨_,hkm⟩,⟨_,hvy⟩),rfl⟩,
    (toTile u)⁻¹, ?_, ?_,hdist⟩
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint (toTile u) u)) = x
    rw [translate_inv,hu]
  · change productProjection (d+1) (translatePoint (toTile u)⁻¹ (translatePoint k (normalize v))) = y
    rw [hk,translate_inv,hv]

/-- Positive charged wires admit a finite level-independent catalog including
their lengths, midpoint positions and oriented tangent data. -/
theorem finite_segments {S : Set (HyperbolicHost I)} (hS : S.Finite) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ d (x y : SurfaceHost I (d+1)),
      relative d x ∈ S → relative d y ∈ S → x ≠ y → dist x y ≤ L →
        ∃ v ∈ V, Realizes x y v.ends := by
  classical
  obtain ⟨T,hT,h⟩ := finite_pairs hS L
  let U := {t ∈ T | t.1 ≠ t.2}
  have hU : U.Finite := hT.subset fun _ ht => ht.1
  let := hU.fintype
  have line (t : U) := exists_product_midpoint_line t.val.1 t.val.2 t.property.2
  choose c v hv hl hr using line
  let f := fun t : U => (⟨c t,v t,dist t.val.1 t.val.2 / 2,hv t,half_pos (dist_pos.mpr t.property.2)⟩ : SegmentType I)
  refine ⟨range f,finite_range f,?_⟩
  intro d x y hx hy hne hb
  obtain ⟨t,ht,realizes⟩ := h d x y hx hy hb
  have hn : t.1 ≠ t.2 := by
    obtain ⟨_,_,_,hd⟩ := realizes
    exact dist_pos.mp (hd.symm ▸ dist_pos.mpr hne)
  let u : U := ⟨t,ht,hn⟩
  refine ⟨f u,⟨u,rfl⟩,?_⟩
  have eq : (f u).ends = t := Prod.ext (hl u) (hr u)
  rw [eq]; exact realizes

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenProfileCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Every physical profile site occupies its fixed bank position for every count tuple. -/
theorem profile_position (e : PaidIdentity K D m) (j : ℕ) (hist : Fin e.count → ℕ)
    (v : (e.profile j hist).Site) :
    (e.profile j hist).position v = bankPosition e (show BankSite e from v) := by
  change BankSite e at v
  rcases v with _ | _ | ⟨_,_⟩ <;> rfl

/-- The low-window table covers every retained site after every possible deck translation. -/
theorem Pattern.mem_movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (n : Fin p.moves) (x : HyperbolicHost I) (hx : normalize x ∈ S) (deck : I → gamma 1) :
    normalize (translatePoint deck (motion (p.perm n) (p.matrix n) x)) ∈ p.movedSites S := by
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  exact h.choose_spec.1.mem_toFinset.mpr (h.choose_spec.2 n x hx deck)

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

/-- The catalog applies to the concrete post-step quotient sites. Retained
old records are moved in their own copy; every joint histogram bank is
installed at the canonical representative of its seed's relative bin. -/
theorem actual_sites (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)
    (copyMotion : p.layout.Site → Fin pat.moves) (oldLift : p.layout.Site → HyperbolicHost I)
    (oldDeck : p.layout.Site → I → gamma 1) (ho : ∀ v, normalize (oldLift v) ∈ initial)
    (hm : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
      (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v))))
    (code : A → Fin pat.bins) (chartEq : ∀ a, g.chart a = pat.chart (code a))
    (deck : A → I → gamma 1)
    (hp : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)) :
    ∀ v : (physical p bin perm e positive q).Site,
      relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial := by
  rintro (v | ⟨a,v⟩)
  · change relative d (g.old v) ∈ _
    erw [hm v,relative_projection]
    exact Finset.mem_union_left _ (pat.mem_movedSites initial _ _ (ho v) _)
  · change relative d (g.project a ((g.chart a).atSite
      ((e.profile (SeedIntervals.blocks p.layout bin perm m a) (q a).val).position v))) ∈ _
    erw [hp,relative_projection,normalize_translate,chartEq,profile_position e _ _ v]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(code a,(v : BankSite e)),Finset.mem_univ _,rfl⟩)

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverPackBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Hecke Epoch Set Finset Filter
open scoped Classical Topology ENNReal BoundedContinuousFunction

private theorem baseHaar_stationary (f : Cosets (lattice 1) →ᵇ ℝ) :
    ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := @Fintype.ofFinite _ finite_elliptic_indices.2
  have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1
    (exact_position_frame_tile 0).2 (positionFrameTile_mass 0) _ f.continuous.measurable hi

variable {I : Type*} [Fintype I]

private theorem real_jointLaw (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) :
    ((productPositions I).prod (idealDirectionLaw speed)).real B =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ p, (classLaw speed p).real B := by
  have hfin (p : Equiv.Perm I) : IsFiniteMeasure (classLaw speed p) := by
    dsimp [classLaw]; infer_instance
  simp only [Measure.real_def,jointLaw_eq_mixture,Measure.smul_apply,smul_eq_mul,
    Measure.finsetSum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun p _ => measure_ne_top (classLaw speed p) B)]

/-- Uniform per-address estimate for all source segment types and all levels. An arbitrary
dependence of the carry on the source address, relative frame, and motion words is allowed. -/
theorem pack_address_error {T J : Type*} [Finite T] [Finite J] (speed : T → I → ℝ)
    (B : T → J → Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) (hB : ∀ t j, MeasurableSet (B t j))
    (hn : ∀ t j, ((productPositions I).prod (idealDirectionLaw (speed t))) (frontier (B t j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d) (h : I → Deck d),
      |actualBinMass (speed t) (B t j) x carry h -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (B t j) / Fintype.card (I → Deck d)| <
        ε / Fintype.card (I → Deck d) := by
  have hd : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  have he := product_chart_bin_estimate (lattice 1) elliptic baseHaar baseHaar_stationary hd
    (T := T × Equiv.Perm I) (fun a => segmentChart (speed a.1) a.2) (fun a => classLaw (speed a.1) a.2)
    (fun a => segmentChart_preserving _ _) (fun a => segmentChart_ae_continuous _ _)
    (fun a j => B a.1 j) (fun a j => hB a.1 j) (fun a j => class_frontier_null _ _ (hn a.1 j)) hε
  filter_upwards [he] with n hnear t j d x carry h
  let P (p : Equiv.Perm I) := (productLaw (lattice 1) elliptic n (x p)).toMeasure.real
    (segmentChart (speed t) p ⁻¹' B t j)
  let Q (p : Equiv.Perm I) := (classLaw (speed t) p).real (B t j)
  let k : ℝ := Fintype.card (Equiv.Perm I)
  let v : ℝ := Fintype.card (I → Deck d)
  have hk : 0 < k := by dsimp [k]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hsum : |∑ p, (P p-Q p)| < k*ε := by
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have hall : ∀ p : Equiv.Perm I, |P p-Q p| < ε := fun p => hnear (t,p) j (x p)
    simpa [k, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hall p)
  have hmass : actualBinMass (speed t) (B t j) x carry h = (k*v)⁻¹ * ∑ p, P p :=
    pack_single_address_mean (lattice 1) elliptic x carry h _ (fun p => (hB t j).preimage
      (segmentChart_preserving (speed t) p).measurable)
  rw [hmass,real_jointLaw]
  change |(k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v| < ε/v
  rw [show (k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v =
    (∑ p, (P p-Q p))/(k*v) from by rw [Finset.sum_sub_distrib]; field_simp,
    abs_div, abs_of_pos (mul_pos hk hv), div_lt_div_iff₀ (mul_pos hk hv) hv]
  nlinarith only [mul_lt_mul_of_pos_right hsum hv]

/-- Summing the per-address errors over the entire growing cover gives a variation
bound that depends only on the fixed number of crossing directions. -/
theorem pack_bin_variation {T B : Type*} [Finite T] [Fintype B] (D : ℕ) (hD : 0 < D)
    (speed : T → I → ℝ) (code : T → (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) → B)
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0) :
    ∀ᶠ n in atTop, ∀ t d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d),
      (∑ a : (I → Deck d) × B, |actualBinMass (speed t) (code t ⁻¹' {a.2}) x carry a.1 -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (code t ⁻¹' {a.2}) /
          Fintype.card (I → Deck d)|) ≤ 1 / (2*(D:ℝ)) := by
  let b : ℝ := Fintype.card B
  let δ := 1 / ((2*(D:ℝ))*(b+1))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have err := pack_address_error speed (fun t b => code t ⁻¹' {b}) hB hn hδ
  filter_upwards [err] with n he t d x carry
  let v : ℝ := Fintype.card (I → Deck d)
  have hv : 0 < v := by dsimp [v]; positivity
  calc
    _ ≤ ∑ _a : (I → Deck d) × B, δ/v := Finset.sum_le_sum fun a _ => (he t a.2 d x carry a.1).le
    _ = b * δ := by simp [v,b,Fintype.card_prod, nsmul_eq_mul]; field_simp
    _ ≤ _ := by dsimp [δ]; field_simp; linarith

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackHeckeLaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

/-- The finite weights used on each pack are positive and normalized. -/
theorem sampleProb_probability (depth n : ℕ) (i : Fin copies) :
    (∀ s, 0 < sampleProb (I := I) depth n i s) ∧ ∑ s, sampleProb (I := I) depth n i s = 1 := by
  unfold sampleProb
  constructor
  · intro s
    exact_mod_cast packWeight_pos (lattice 1) elliptic s
  · exact_mod_cast sum_packWeight (lattice 1) elliptic (I := I) depth n

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

omit [Fintype I] in
/-- Sampling preserves the old charge mask, including frozen cables. -/
theorem sampledBin_mask (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : (sampledBin input charged speed code frame carry i s e).isSome = charged i e := by
  cases hc : charged i e <;> simp [sampledBin, hc]

/-- A charged cable's exact sample law is the geometric address mass from the Hecke estimate. -/
theorem finiteWireLaw_eq_actualBinMass (w : Active input charged) (a : (I → Deck depth) × B) :
    finiteWireLaw input charged (sampledBin input charged speed code frame carry) (sampleProb depth n) w a =
      actualBinMass (speed w) ((code w) ⁻¹' {a.2}) (frame w) (carry w) a.1 := by
  unfold finiteWireLaw actualBinMass
  apply Finset.sum_congr rfl
  intro s _
  let tag := shiftedAddress s.2.2 (carry w s.1 s.2.1)
  let x := segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)
  have htag : sampledBin input charged speed code frame carry w.1 s w.2.val =
      some (tag,code w x) := by simp [sampledBin,w.2.property]; rfl
  rw [htag]
  simp only [Option.some.injEq, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  change (if (tag, code w x) = a then _ else 0) =
    if tag = a.1 then if code w x = a.2 then _ else 0 else 0
  rcases a with ⟨t,b⟩
  by_cases ht : tag = t <;> by_cases hx : code w x = b <;> simp [ht,hx,sampleProb]

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPackCatalogMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Cover Cover.Frame Hecke MeasureTheory Set Filter Packing
open scoped Classical BigOperators Topology

universe u v

variable {D : ℕ} [NeZero D] {I T : Type} [Fintype I] [Fintype T]
variable {B : T → Type} [∀ t, Fintype (B t)]
variable (speed : T → I → ℝ) (radiusLength : T → ℝ)
variable (code : ∀ t, HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B t)
variable (perm : ∀ t, Fin D → Equiv.Perm (B t))

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_preimage (t : T) (b : B t) :
    catalogCode code t ⁻¹' {⟨t,b⟩} = code t ⁻¹' {b} := by
  ext x
  simp [catalogCode]

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_empty {t t' : T} (h : t ≠ t') (b : B t') :
    catalogCode code t ⁻¹' {⟨t',b⟩} = ∅ := by
  ext x
  simp [catalogCode, Sigma.ext_iff, h]

/-- For every sufficiently long common Hecke averaging table, at every output depth and for
every finite collection of physically placed packs, the actual bin mean matches at least half
the normalized charged length. This uses the geometric finite-motion estimate itself, with
no aggregate mean or single-wire variation assumption on the input packs. -/
theorem eventually_catalog_half
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0)
    (hperm : ∀ t j b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (code t ⁻¹' {perm t j b}) = ((productPositions I).prod (idealDirectionLaw (speed t))) (code t ⁻¹' {b}))
    (hpos : ∀ t, 0 ≤ radiusLength t) :
    ∀ᶠ n in atTop, ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type u}
      (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input charged → T) (depth : ℕ)
      (frame : Active input charged → Equiv.Perm I → I → SL)
      (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
      {Q : Type v} [PseudoMetricSpace Q]
      (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
      (ω : Fin copies → PackSample (lattice 1) elliptic I depth n),
      (∀ (w : Active input charged) s,
        dist (place w.1 s ((input w.1).layout.src w.2.val)) (place w.1 s ((input w.1).layout.dst w.2.val)) =
          radiusLength (kind w)) →
      let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
      (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input mb ω c).isSome) / copies) / 2 ≤
        matchedLength (catalogPerm (I := I) perm depth) (catalogLength radiusLength depth)
          (binMean input mb (sampleProb depth n)) := by
  let μ (t : T) := (productPositions I).prod (idealDirectionLaw (speed t))
  have hmeas (t : T) (b : Σ t, B t) : MeasurableSet (catalogCode code t ⁻¹' {b}) := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hB t b
    · rw [tagged_empty code h b]; exact MeasurableSet.empty
  have hnull (t : T) (b : Σ t, B t) : μ t (frontier (catalogCode code t ⁻¹' {b})) = 0 := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hn t b
    · rw [tagged_empty code h b, frontier_empty, measure_empty]
  have h := pack_bin_variation D (NeZero.pos D) speed (catalogCode code) hmeas hnull
  filter_upwards [h] with n hmix copies P bits K input charged kind depth frame carry Q inst place ω hmove
  let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
  let : ∀ w : Active input charged, IsProbabilityMeasure ((μ ∘ kind) w) := fun _ => by
    dsimp [μ]; infer_instance
  apply half_binMean_of_measure input charged mb (sampleProb depth n) place ω (catalogPerm perm depth)
    (catalogLength radiusLength depth) (radiusLength ∘ kind) (μ ∘ kind) (catalogCode code ∘ kind)
    (sampledBin_mask _ _ _ _ _ _) hmove (fun a => hpos a.2.1) (fun _ _ => rfl) _
    (fun w b => hmeas (kind w) b) (fun _ _ _ => rfl) _ _
  · intro w s a ha
    have he : sampleAddress input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry w s = a := by
      simpa [mb,sampledBin,w.2.property] using ha
    subst a
    rfl
  · rintro w j ⟨tile, u, b⟩
    change μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,perm u j b⟩}) =
      μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,b⟩})
    by_cases he : kind w = u
    · subst u; rw [tagged_preimage, tagged_preimage]; exact hperm _ j b
    · rw [tagged_empty code he, tagged_empty code he]
  · intro w
    dsimp only [mb]
    simp_rw [finiteWireLaw_eq_actualBinMass]
    exact hmix (kind w) depth (frame w) (carry w)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSampleMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W B : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)]
    [Fintype I] [Fintype B] {d n : ℕ}

/-- Sum the exact finite-motion bin means over the fibers of a measurable relative
bin classifier. Every wire record contributes one bit divided by the number of tiles. -/
theorem sum_packBinCount_mean_bins (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (code : W → Equiv.Perm I → (I → Cosets Γ) → B)
    (hc : ∀ e π b, MeasurableSet (code e π ⁻¹' {b})) :
    (∑ b, ∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (packBinCount Γ z wire x a tile (fun e π => code e π ⁻¹' {b}) s : ℝ)) =
      wire.card / Fintype.card (I → Deck d) := by
  have hb (b : B) := packBinCount_mean Γ z wire x a tile
    (fun e π => code e π ⁻¹' {b}) (fun e π => hc e π b)
  push_cast at hb
  simp_rw [hb, ← mul_sum]
  rw [sum_comm]
  have hwire (e : W) :
      (∑ b, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) =
        Fintype.card (Equiv.Perm I) := by
    rw [sum_comm]
    have hπ (π : Equiv.Perm I) :
        (∑ b, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) = 1 := by
      simpa using sum_measureReal_preimage_singleton (μ := (productLaw Γ z n (x e π)).toMeasure)
        univ (f := code e π) (fun b _ => hc e π b)
    simp_rw [hπ]
    simp
  simp_rw [hwire]
  simp only [sum_const, nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by positivity
  have ht : (Fintype.card (I → Deck d) : ℝ) ≠ 0 := by positivity
  field_simp

end Hecke

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing Packing MeasureTheory Set Finset
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I] [Fintype B]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
section Candidates

variable {M T : Type} [Fintype M] [Group T] [Fintype T]
variable (tag : ∀ i, M × T → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ) (carry : Active input charged → M → T)
variable (relative : Active input charged → M → B)

end Candidates

variable {depth n : ℕ} (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
variable (hc : ∀ w b, MeasurableSet (code w ⁻¹' {b}))
include hc

set_option maxHeartbeats 800000 in
/-- The actual finite sample's relative-bin masses sum to one tile's share of the
single-wire distribution. This applies `packBinCount_mean` to the one-wire record. -/
theorem sampledWire_tile_mass (w : Active input charged) (t : I → Deck depth) :
    (∑ b : B, finiteWireLaw input charged (sampledBin input charged speed code frame carry)
      (sampleProb depth n) w (t,b)) = 1 / Fintype.card (I → Deck depth) := by
  let f := fun (_ : Unit) π y => code w (segmentChart (speed w) π y)
  have hm (e : Unit) π b : MeasurableSet (f e π ⁻¹' {b}) :=
    (hc w b).preimage (segmentChart_preserving (speed w) π).measurable
  have h := sum_packBinCount_mean_bins (lattice 1) elliptic ({()} : Finset Unit)
    (fun _ => frame w) (fun _ => carry w) t f hm
  simp only [Finset.card_singleton, Nat.cast_one] at h
  rw [← h]
  apply sum_congr rfl
  intro b _
  rw [finiteWireLaw_eq_actualBinMass, actualBinMass]
  apply sum_congr rfl
  intro s _
  congr 1
  simp only [packBinCount, natCast_card_filter, sum_singleton, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, f]
  split_ifs <;> simp_all

/-- The exact tile marginal of the mean in (6.2), including the widths of every
active cable in each input and the normalization by the number of inputs. -/
theorem sampledBinMean_tile_mass (t : I → Deck depth) :
    (∑ b, binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card (I → Deck depth) := by
  rw [binMean_eq_binCounts input charged _ _ (sampledBin_mask input charged speed code frame carry)]
  simp only [binCounts]
  rw [sum_comm]
  simp_rw [← mul_sum, sampledWire_tile_mass input charged speed code frame carry hc]
  rw [← sum_mul]
  ring

/-- The true `binMean` satisfies the tile-normalized Euclidean bound used in (6.3). -/
theorem sampledBinMean_norm_le_width :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      ((sampleProb_probability (I := I) depth n i).1 s).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (sampledBinMean_tile_mass input charged speed code frame carry hc t).le

/-- A positive minimum segment length turns the total width bound into the
normalized charged-length estimate on p. 20. -/
theorem sampledBinMean_norm_le_length (wireLength : Active input charged → ℝ)
    {ellMin : ℝ} (hmin : 0 < ellMin) (hl : ∀ w, ellMin ≤ wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      (∑ w : Active input charged, normalizedWidth input charged w * wireLength w) / ellMin := by
  apply (sampledBinMean_norm_le_width input charged speed code frame carry hc).trans
  rw [le_div_iff₀ hmin, sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hl w) (by unfold normalizedWidth; positivity)

/-- The actual mean estimate with the charged length of the moved disjoint union
itself on the right, for every simultaneous choice of the pack motions. -/
theorem sampledBinMean_norm_le_chargedLength {Q : Type*} [PseudoMetricSpace Q]
    (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
    (ω : Fin copies → PackSample (lattice 1) elliptic I depth n)
    (wireLength : Active input charged → ℝ) {ellMin : ℝ} (hmin : 0 < ellMin)
    (hl : ∀ w, ellMin ≤ wireLength w)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun e => (jointBin input (sampledBin input charged speed code frame carry) ω e).isSome) /
          copies / ellMin := by
  rw [normalized_joint_length input charged _ place ω wireLength
    (sampledBin_mask input charged speed code frame carry) hmove]
  exact sampledBinMean_norm_le_length input charged speed code frame carry hc wireLength hmin hl

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckMeanSamples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open BorderVNP.Cover BorderVNP.Hecke
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
variable [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Every actual permutation and word tuple has positive rational probability. -/
theorem motionProbability_pos {n : ℕ} (c : MotionCandidate Γ z I n) : 0 < motionProbability Γ z c :=
  div_pos (productWeight_pos Γ z n _) (by positivity)

/-- The nondeck candidate weights alone sum to one. -/
theorem sum_motionProbability (n : ℕ) :
    ∑ c : MotionCandidate Γ z I n, motionProbability Γ z c = 1 := by
  simp only [motionProbability,Fintype.sum_prod_type,← Finset.sum_div,sum_productWeight,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  field_simp

/-- The pack law is the product of the finite nondeck probability and the
uniform probability of the specified product deck translation. -/
theorem packWeight_factor {d n : ℕ} (s : PackSample Γ z I d n) :
    packWeight Γ z s = motionProbability Γ z (s.1,s.2.1) / Fintype.card (I → Deck d) := by
  simp only [packWeight,motionProbability,div_eq_mul_inv,mul_inv_rev]
  ring

/-- The actual uniform posttranslation moves old tile `h⁻¹*x` into tile `x`.
Averaging all pack samples gives the exact rational mean used by the scan. -/
theorem pack_mean_eq {B : Type*} {d n : ℕ}
    (counts : MotionCandidate Γ z I n → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (s.1,s.2.1) b (s.2.2⁻¹*x) : ℚ)) =
      mean (motionProbability Γ z) counts b x := by
  simp only [packWeight_factor,mean,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro w _
  let c : MotionCandidate Γ z I n := (π,w)
  have hi : (∑ h : I → Deck d, (counts c b (h⁻¹*x) : ℚ)) =
      ∑ h : I → Deck d, (counts c b (h*x) : ℚ) :=
    Equiv.sum_comp (Equiv.inv _) (fun h => (counts c b (h*x) : ℚ))
  change (∑ h : I → Deck d, (motionProbability Γ z c / _) * (counts c b (h⁻¹*x) : ℚ)) = _
  rw [← Finset.mul_sum,hi]
  ring

/-- The actual pack expectation after enumerating the finite nondeck catalog
by physical row indices. -/
theorem indexed_pack_mean_eq {B : Type*} {d n m : ℕ}
    (index : Fin m ≃ MotionCandidate Γ z I n)
    (counts : Fin m → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (index.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability Γ z (index j)) counts b x := by
  rw [pack_mean_eq Γ z (fun c => counts (index.symm c))]
  unfold mean
  simpa only [index.symm_apply_apply] using (Equiv.sum_comp index (fun c =>
    motionProbability Γ z c * ((∑ h, (counts (index.symm c) b (h*x) : ℚ)) / Fintype.card (I → Deck d)))).symm

/-- Reindex the quaternion pack candidates by the finite array used by the
Boolean circuit. The same natural numerators and denominator work at every
depth, including in the full pack probability. -/
theorem quaternion_candidate_numerators {n m : ℕ}
    (index : Fin m ≃ MotionCandidate (Cover.Frame.lattice 1) Cover.Frame.elliptic I n) :
    ∃ (P : ℕ) (pnum : Fin m → ℕ), 0 < P ∧ ∑ j, pnum j = P ∧
      (∀ j, pnum j ≤ P) ∧
      (∀ j, motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j) = (pnum j : ℚ)/P) ∧
      ∀ (d : ℕ) (j : Fin m) (h : I → Deck d),
        packWeight (Cover.Frame.lattice 1) Cover.Frame.elliptic ((index j).1,(index j).2,h) =
          (pnum j : ℚ) / (P * Fintype.card (I → Deck d) : ℕ) := by
  let prob (j : Fin m) := motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j)
  have hs : ∑ j, prob j = 1 :=
    (Equiv.sum_comp index _).trans (sum_motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic n)
  obtain ⟨P,pnum,hP,hS,he,hbound⟩ := common_probability_denominator prob
    (fun j => (motionProbability_pos _ _ (index j)).le) hs
  refine ⟨P,pnum,hP,hS,hbound,he,?_⟩
  intro d j h
  rw [packWeight_factor]
  change prob j / _ = _
  rw [he,Nat.cast_mul,div_div]

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingLoads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

private theorem tileMass_nonneg {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) {m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (t : T) : 0 ≤ tileMass loc m t := by
  apply sum_nonneg
  intro e _
  split_ifs <;> simp [hm]

private theorem tileMass_local {E S T : Type*} [Fintype E] [DecidableEq S] [DecidableEq T]
    (src : E → S) (dest : E → T) (m n : E → ℝ) (hm : ∀ e, 0 ≤ m e)
    (hn : ∀ e, n e ≤ m e) (near : T → Finset S) (h : ∀ e, src e ∈ near (dest e)) (t : T) :
    tileMass dest n t ≤ ∑ s ∈ near t, tileMass src m s := by
  simp only [tileMass]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases he : dest e = t
  · have hs := he ▸ h e
    simpa [he,hs] using hn e
  · simp [he]
    split_ifs <;> simp [hm]

private theorem duplicateMass {W J T : Type*} [Fintype W] [Fintype J] [DecidableEq T]
    (src : W → T) (width : W → ℝ) (s : T) :
    tileMass (fun p : W × J => src p.1) (fun p => width p.1) s =
      (Fintype.card J : ℝ) * tileMass src width s := by
  simp [tileMass, Fintype.sum_prod_type, mul_sum]

/-- Uniform estimates for moving a bounded number of copies of each record. The choice
`J = Bool` gives both ends of every wire. The choice `J = Unit` gives the per-tile
descriptor and expanded-weight bounds for all retained data. -/
theorem rounding_load_bounds (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a)
      {W J : Type*} [Fintype W] [Fintype J] (width : W → ℝ) (charge : W × J → ℝ),
      (∀ w, 0 ≤ width w) → (∀ p, 0 ≤ charge p ∧ charge p ≤ width p.1) →
      ∀ (center : W → Fin q → Surface (d+2+2*a))
        (point : W × J → Fin q → Surface (d+2+2*a)),
        (∀ p k, dist (center p.1 k) (point p k) ≤ ρ) →
        let src (w : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (center w k)
        let dest (p : W × J) (k : Fin q) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (point p k))
        (∀ M ≥ (0:ℝ), (∀ s, tileMass src width s ≤ M) →
          ∀ t, tileMass dest charge t ≤ (N:ℝ)*Fintype.card J*M) ∧
        tileConcentration (tileMass dest charge) ≤
          (N:ℝ)*Fintype.card J * tileConcentration (tileMass src width) := by
  classical
  obtain ⟨N,hN⟩ := product_motion_neighbors ρ a q
  refine ⟨N,?_⟩
  intro d g hg W J _ _ width charge hw hp center point hdist src dest
  obtain ⟨near,hin,hout,hrel⟩ := hN d g hg
  let old := tileMass src width
  let new := tileMass dest charge
  let c : ℝ := Fintype.card J
  have hl (t) : new t ≤ ∑ s ∈ near t, c * old s := by
    have h := tileMass_local (fun p : W × J => src p.1) dest (fun p => width p.1) charge
      (fun p => hw p.1) (fun p => (hp p).2) near
      (fun p => hrel (center p.1) (point p) (hdist p)) t
    simpa only [duplicateMass,old,c] using h
  have hc : 0 ≤ c := by positivity
  constructor
  · intro M hM hcap t
    calc
      _ ≤ ∑ s ∈ near t, c*old s := hl t
      _ ≤ ∑ _s ∈ near t, c*M := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcap s) hc
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin t) (mul_nonneg hc hM)
  · have e := Epoch.sum_sq_locality near (fun s => c*old s) new N N
      (tileMass_nonneg dest (fun p => (hp p).1)) hl hin hout
    have he : Epoch.binEnergy new ≤ ((N:ℝ)*c)^2 * Epoch.binEnergy old := by
      simp only [mul_pow, ← mul_sum] at e
      simpa [Epoch.binEnergy, pow_two, mul_assoc, mul_left_comm, mul_comm] using e
    have hs := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)] at hs
    have hcard : Fintype.card (Fin q → Deck (d+2)) ≤ Fintype.card (Fin q → Deck (d+2+2*a)) :=
      Fintype.card_le_of_surjective _ (productReduction_surjective q (by omega))
    have hroot := Real.sqrt_le_sqrt (show (Fintype.card (Fin q → Deck (d+2)) : ℝ) ≤
      Fintype.card (Fin q → Deck (d+2+2*a)) by exact_mod_cast hcard)
    change Real.sqrt _ * Real.sqrt (Epoch.binEnergy new) ≤ (N:ℝ)*c * (Real.sqrt _ * Real.sqrt (Epoch.binEnergy old))
    calc
      _ ≤ Real.sqrt (Fintype.card (Fin q → Deck (d+2+2*a))) * ((N:ℝ)*c * Real.sqrt (Epoch.binEnergy old)) :=
        mul_le_mul hroot hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteFiniteMotions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Cover.Frame Hecke MeasureTheory Finset Filter Set UpperHalfPlane
open scoped Topology ENNReal BoundedContinuousFunction

private theorem chartPosition_preserving :
    MeasurePreserving chartPosition baseHaar (positionLaw 0) :=
  (measurePreserving_fst (μ := positionLaw 0) (ν := Epoch.angularHaar)).comp quotient_coordinates_preserving

private theorem chartPosition_continuous : ∀ᵐ q ∂baseHaar, ContinuousAt chartPosition q := by
  filter_upwards [quotientRepresentative_ae_continuous] with q hq
  exact (frameCoordinates.continuous.continuousAt.comp hq).fst

private theorem chartPosition_site (d : ℕ) (g : SL) (x : ℍ) :
    chartPosition (coset (lattice 1) (g*x.toSL2R)) =
      relativePosition d (projectPoint (d+1) (g • x)) := by
  change (gammaSL 1 (toBaseTile ((g*x.toSL2R) • I)) * (g*x.toSL2R)) • I =
    gammaSL 1 (toBaseTile (g • x)) • (g • x)
  simp [mul_smul]

private theorem positive_tolerance {J : Type*} [Fintype J] (r : J → ℝ) (h : ∀ j, 0 < r j) :
    ∃ δ > (0:ℝ), ∀ j, δ ≤ r j := by
  classical
  let s : Finset ℝ := insert (1 : ℝ) (Finset.univ.image r)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨s.min' hn,?_,fun j => min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
  obtain h₁ | h₂ := Finset.mem_insert.mp (s.min'_mem hn)
  · rw [h₁]; norm_num
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    exact hj ▸ h j

/-- One finite rational motion table for a list of segment lengths. In every deeper
cover and for every pair of endpoints at the listed distance or less, the weight of
motions yielding distinct sites is at most the same host constant times the length. -/
theorem finite_rounding_motions : ∃ C ≥ (0:ℝ), ∀ {J : Type} [Fintype J] (r : J → ℝ),
    (∀ j, 0 < r j) → (∀ j, 4*r j ≤ 1) →
    ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j d (x y : Surface (d+1+2*a)), dist x y ≤ r j →
        ∑ i, (w i : ℝ) * roundingFailure d (surfaceMotion (hclear i) (d+1) x)
          (surfaceMotion (hclear i) (d+1) y) ≤ C*r j := by
  classical
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let A := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hA : A ≠ ∞ := ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0)
  let C := A.toReal*K
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hK
  refine ⟨C+1,by positivity,?_⟩
  intro J _ r hr hsmall
  choose S hopen hnull hmass hcover using fun j => hT (r j) (hr j) (hsmall j)
  let B (j : J) := chartPosition ⁻¹' S j
  have hb (j : J) : MeasurableSet (B j) := chartPosition_preserving.measurable (hopen j).measurableSet
  have hfront (j : J) : baseHaar (frontier (B j)) = 0 := by
    apply CoverFrameMixing.chart_frontier_null chartPosition_preserving chartPosition_continuous
    apply le_zero_iff.mp
    exact (positionLaw_le 0 _).trans (by simp [hnull])
  have hm (j : J) : baseHaar.real (B j) ≤ C*r j := by
    have hx := chartPosition_preserving.measure_preimage (hopen j).measurableSet.nullMeasurableSet
    have hm' : baseHaar (B j) ≤ ENNReal.ofReal (C*r j) := by
      calc
        _ = positionLaw 0 (S j) := hx
        _ ≤ A * volume (S j) := positionLaw_le 0 _
        _ ≤ A * ENNReal.ofReal (K*r j) := by gcongr; exact hmass j
        _ = _ := by rw [show C*r j = A.toReal*(K*r j) by dsimp [C]; ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans (by rw [ENNReal.toReal_ofReal (mul_nonneg hC (hr j).le)])
  obtain ⟨δ,hδ,hle⟩ := positive_tolerance r hr
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) :
      ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
    have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2
      (positionFrameTile_mass 0) _ f.continuous.measurable hi
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa [Set.union_comm, Set.singleton_union] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic baseHaar hstat hden B hb hfront hδ).exists
  let e := Fintype.equivFin (Samples I n)
  let v (s : Samples I n) := motion (step (lattice 1) elliptic) s.1.val s.2
  have hv (s : Samples I n) : Clears (v s) n := (clears_motion _ _).mono (Nat.le_of_lt_succ s.1.isLt)
  refine ⟨n,_,weight I n ∘ e.symm,v ∘ e.symm,fun i => hv _,fun i => weight_pos _ _,?_,?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight _)
  · intro j d x y hxy
    rcases x with ⟨x⟩
    have hs (s : Samples I n) : roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x))
        (surfaceMotion (hv s) (d+1) y) ≤ (B j).indicator (fun _ => (1:ℝ)) (coset _ (v s*x.toSL2R)) := by
      by_cases he : roundedSite d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) =
          roundedSite d (surfaceMotion (hv s) (d+1) y)
      · simp [roundingFailure,he,Set.indicator]; split <;> norm_num
      · have hb' : coset (lattice 1) (v s*x.toSL2R) ∈ B j := by
          change chartPosition (coset (lattice 1) (v s*x.toSL2R)) ∈ S j
          rw [chartPosition_site d]
          apply hcover j d _ (surfaceMotion (hv s) (d+1) y)
          · exact (surfaceMotion_dist_le (hv s) (d+1) (projectPoint _ x) y).trans hxy
          · exact he
        simp [roundingFailure,he,Set.indicator_of_mem hb']
    have hmean := (abs_lt.mp (hn j x.toSL2R)).2
    have hsum : (∑ s : Samples I n, (weight I n s : ℝ) *
        roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
        ≤ wordMean (lattice 1) elliptic n x.toSL2R ((B j).indicator (fun _ => (1:ℝ))) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (by exact_mod_cast (weight_pos n s).le)
    have reindex := e.symm.sum_comp (fun s => (weight I n s : ℝ) *
      roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
    apply reindex.trans_le
    linarith [hle j,hm j]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

private theorem product_failure_le {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    productRoundingFailure d x y ≤ ∑ i, roundingFailure d (x i) (y i) := by
  classical
  have hnon (i : Fin q) : 0 ≤ roundingFailure d (x i) (y i) := by
    unfold roundingFailure; split <;> norm_num
  unfold productRoundingFailure
  split_ifs with h
  · exact sum_nonneg fun i _ => hnon i
  · obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! hall
      exact h (funext hall)
    have hb := single_le_sum (fun k _ => hnon k) (mem_univ i)
    simpa [roundingFailure,hi] using hb

/-- A table chosen before the input network bounds the nonlocal charged width after
rounding. One selected product motion is applied to every endpoint of every wire. -/
theorem exists_rounding_choice : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      ∀ {W : Type*} [Fintype W] (q d : ℕ) (lengthClass : W → L) (width : W → ℝ),
        (∀ j, 0 ≤ width j) →
        ∀ x y : W → Fin q → Surface (d+1+2*a),
        (∀ j k, dist (x j k) (y j k) ≤ r (lengthClass j)) →
        ∃ σ : Fin q → Fin m,
          (∑ j, width j * productRoundingFailure d
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (x j k))
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (y j k))) ≤
          q*C * ∑ j, width j * r (lengthClass j) := by
  classical
  obtain ⟨C,hC,table⟩ := finite_rounding_motions
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  let Pos := {l : L // 0 < r l}
  obtain ⟨a,m,w,u,hclear,hw,hw1,law⟩ := table (fun l : Pos => r l.val)
    (fun l => l.property) (fun l => hsmall l.val)
  refine ⟨a,m,u,hclear,?_⟩
  intro W _ q d lengthClass width hwid x y hdist
  let p (i : Fin m) : ℝ := w i
  have hp (i : Fin m) : 0 ≤ p i := by unfold p; exact_mod_cast (hw i).le
  have hp1 : ∑ i, p i = 1 := by unfold p; exact_mod_cast hw1
  let prob (σ : Fin q → Fin m) : ℝ := ∏ k, p (σ k)
  have hpσ (σ : Fin q → Fin m) : 0 ≤ prob σ := prod_nonneg fun k _ => hp _
  have htotal : ∑ σ, prob σ = 1 := by
    simp [prob, ← Fintype.prod_sum, hp1]
  let X (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (x j k)
  let Y (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (y j k)
  let F (j : W) (k : Fin q) (i : Fin m) := roundingFailure d (X j k i) (Y j k i)
  let U (j : W) (σ : Fin q → Fin m) :=
    productRoundingFailure d (fun k => X j k (σ k)) (fun k => Y j k (σ k))
  have hfactor (j : W) (k : Fin q) : ∑ i, p i * F j k i ≤ C*r (lengthClass j) := by
    by_cases h : r (lengthClass j) = 0
    · have he : x j k = y j k := dist_le_zero.mp (h ▸ hdist j k)
      simp [F,X,Y,roundingFailure,he,h]
    · exact law ⟨_,(hr _).lt_of_ne' h⟩ d (x j k) (y j k) (hdist j k)
  have hwire (j : W) : ∑ σ, prob σ * U j σ ≤ (q:ℝ)*C*r (lengthClass j) := by
    calc
      _ ≤ ∑ σ, prob σ * ∑ k, F j k (σ k) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (product_failure_le _ _ _) (hpσ σ)
      _ = ∑ k, ∑ i, p i * F j k i := by
        simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl
        intro k _
        exact Epoch.single_moment (fun (_ : Fin q) => p) (fun _ => hp1) k (F j k)
      _ ≤ ∑ _ : Fin q, C*r (lengthClass j) := sum_le_sum fun k _ => hfactor j k
      _ = _ := by simp [mul_assoc]
  let cost (σ : Fin q → Fin m) := ∑ j, width j * U j σ
  obtain ⟨σ,_,hσ⟩ := Epoch.exists_le_weighted prob cost hpσ htotal
  refine ⟨σ,hσ.trans ?_⟩
  calc
    _ = ∑ j, width j * ∑ τ, prob τ * U j τ := by
      simp_rw [cost,mul_sum]; rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro τ _
      ring
    _ ≤ ∑ j, width j * ((q:ℝ)*C*r (lengthClass j)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwire j) (hwid j)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro j _; ring

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingResult
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset UpperHalfPlane BorderVNP.Cover.Frame

private theorem center_return : toBaseTile I = 1 := by
  let u := toBaseTile I
  have h := (toBaseTile_mem I).1 u
  have he : gammaSL 1 u • I = I := dist_le_zero.mp (by change dist (gammaSL 1 u • I) I ≤ dist (gammaSL 1 u • I) (gammaSL 1 u • I) at h; rwa [dist_self] at h)
  exact eq_one_of_fix u I he

/-- The site's own deck address is precisely the label used to define it. -/
theorem surfaceAddress_site (d : ℕ) (t : Deck (d+1)) : surfaceAddress d (deckSite d t) = t := by
  induction t using QuotientGroup.induction_on with
  | _ b =>
    change (((toBaseTile (gammaSL 1 b • I))⁻¹ : gamma 1) : Deck (d+1)) = _
    rw [toBaseTile_smul,center_return,one_mul,inv_inv]

/-- Rounding does not change the tile address. -/
theorem surfaceAddress_roundedSite (d : ℕ) (x : Surface (d+1)) :
    surfaceAddress d (roundedSite d x) = surfaceAddress d x := surfaceAddress_site d _

private theorem productRoundingFailure_mem {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    0 ≤ productRoundingFailure d x y ∧ productRoundingFailure d x y ≤ 1 := by
  classical
  unfold productRoundingFailure
  split_ifs <;> norm_num

/-- Joint site rounding bounds the nonlocal bits and the concentration of their two
endpoint incidences simultaneously. The first constant is independent of the length
list, the cover level, the motion denominator, and the network. -/
theorem site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (q : ℕ) (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → Fin q → Surface (d+2+2*a)) (p : W × Bool → Fin q → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : Fin q → Fin m,
      let out (b : W × Bool) (k : Fin q) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * productRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : Fin q) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ q*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  classical
  obtain ⟨C,hC,choice⟩ := exists_rounding_choice
  refine ⟨C,hC,?_⟩
  intro L _ r hnon hsmall
  obtain ⟨a,m,u,hu,hs⟩ := choice r hnon hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro q ρ
  obtain ⟨N,hload⟩ := rounding_load_bounds ρ a q
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hr
  obtain ⟨σ,hσ⟩ := hs q (d+1) ℓ w hw (fun j => p (j,false)) (fun j => p (j,true)) hd
  refine ⟨σ,?_⟩
  intro out keep centers ends
  have hkeep (b : W × Bool) : 0 ≤ keep b.1 ∧ keep b.1 ≤ w b.1 := by
    have h := productRoundingFailure_mem (d+1) (out (b.1,false)) (out (b.1,true))
    exact ⟨mul_nonneg (hw _) h.1, (mul_le_mul_of_nonneg_left h.2 (hw _)).trans_eq (mul_one _)⟩
  have hl := (hload d (fun k => u (σ k)) (fun k => hu (σ k)) w (fun b => keep b.1) hw hkeep c p hr).2
  have he : ends = fun b k => surfaceAddress (d+1) (out b k) :=
    funext fun b => funext fun k => surfaceAddress_roundedSite (d+1) (out b k)
  rw [he]
  exact ⟨hσ,by simpa [centers,out,mul_comm (2:ℝ)] using hl⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDescriptorInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- No bin width changes when a physical layout is reordered. -/
theorem dense_count (a : A) :
    count (Names.denseLayout N slot) (denseBin N slot bin) a = count N bin a := by
  classical
  rw [count_eq_sum,count_eq_sum,← (Names.denseSlot N slot).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  change (if bin ((Names.denseSlot N slot).symm (Names.denseSlot N slot e)) = some a
      then (Names.denseLayout N slot).width (Names.denseSlot N slot e) else 0) = _
  rw [Equiv.symm_apply_apply]
  split_ifs
  · exact Names.width_slot N _ _ e
  · rfl

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPlacedStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch Packing CombiningStep Finset
open scoped Classical

variable {D m d d' k : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {I : Type} [Fintype I]

namespace PlacedPack

variable (p : PlacedPack D P bits K I d)

/-- Both measured quantities are nonnegative on every actual branch. -/
theorem nonneg : 0 ≤ p.length ∧ 0 ≤ p.concentration := by
  refine ⟨sum_nonneg fun c _ => ?_,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

end PlacedPack

variable [NeZero D] [Field K] {B : Type} [Fintype B]

namespace PlacedStep

variable {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
variable (e : PaidIdentity K D m)

omit [Field K] in
/-- Cablewise preservation identifies the moved union's total W with
the sum of the lengths of the actual children. -/
theorem input_length (keeps : s.KeepsLength) :
    s.placed.input _ s.bin s.perm = ∑ i, (child i).length := by
  unfold Placement.input PlacedPack.length chargedLength
  let cost (c : Σ i, (child i).pack.layout.Edge) : ℝ :=
    if (s.bin c).isSome then ((child c.1).pack.layout.width c.2 : ℝ) *
      dist (s.placed.old ⟨c.1,(child c.1).pack.layout.src c.2⟩)
        (s.placed.old ⟨c.1,(child c.1).pack.layout.dst c.2⟩) else 0
  refine (Fintype.sum_sigma cost).trans ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro c _
  dsimp only [cost]
  simpa only [mul_ite, mul_zero] using congrArg (((child i).pack.layout.width c : ℝ) * ·) (keeps i c)

end PlacedStep
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCatalogBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Catalog Set
open scoped Classical

namespace AddressPartition

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {A : Type} [Fintype A]
variable {Q : Type*} [PseudoMetricSpace Q]

/-- Every charged wire in the sewn pack is a retained wire, a named hook,
or one of the profile's internal cables. Bounds on these three classes suffice. -/
theorem edge_bound (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (old : N.Site → Q) (sites : ∀ a, (G a).Site → Q) (charged : N.Edge → Bool) {L : ℝ}
    (hret : ∀ c, charged c = true → dist (old (N.src c)) (old (N.dst c)) ≤ L)
    (hhook : ∀ a k, dist (oldEndpoint N (t.part a) old k) (sites a ((G a).attach k)) ≤ L)
    (hint : ∀ a c, dist (sites a ((G a).src c)) (sites a ((G a).dst c)) ≤ L) :
    let out := (N.cut t.selected).sew (t.parallel G)
    let z : out.Site → Q := Sum.elim old (t.parallelSites G sites)
    ∀ c : out.Edge, profileCharges N t.selected (t.parallel G) charged c = true →
      dist (z (out.src c)) (z (out.dst c)) ≤ L := by
  intro out z c hc
  rcases c with k | c | ⟨a,c⟩
  · obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
    change dist (oldEndpoint N t.selected old (t.includePort a u))
      (t.parallelSites G sites ((t.parallel G).attach (t.includePort a u))) ≤ L
    rw [t.attach_include]
    cases u with
    | inl e => exact hhook a (.inl e)
    | inr e => exact hhook a (.inr e)
  · exact hret c.val hc
  · exact hint a c

end AddressPartition

namespace Catalog

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type*} [Fintype I]

end Catalog
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Classical Matrix

variable {I : Type*} [Fintype I] {n d : ℕ}

omit [Fintype I] in
/-- The Borel relative window lies in the common compact Dirichlet window. -/
theorem relativeWindow_subset : relativeWindow I ⊆ window I := fun _ hx i => (hx i).1

omit [Fintype I] in
/-- The common center window is compact. -/
theorem window_compact : IsCompact (window I) := by
  have hc := isCompact_univ_pi (fun _ : I => dirichlet_compact 1)
  convert hc.image (PiLp.continuous_toLp 2 (fun _ : I => ℍ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩
  · rintro ⟨v,hv,rfl⟩ i
    exact hv i (mem_univ i)

private theorem project_equal_reps (a b : gamma 1) (e : (a : Deck d) = b) (x : ℍ) :
    projectPoint d (gammaSL 1 a • x) = projectPoint d (gammaSL 1 b • x) := by
  have h := QuotientGroup.eq.mp e
  have h' : b.val * a.val⁻¹ ∈ gamma d := (gammaNormal d).mem_comm h
  apply Quotient.sound
  refine ⟨⟨b.val*a.val⁻¹,h'⟩,?_⟩
  change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • x) = _
  rw [map_mul,map_inv,mul_smul,inv_smul_smul]

/-- Both signs of the whole moved geodesic are reconstructed by the actual relative
chart and a *single* absolute tile shift. This equality also holds at intermediate times. -/
theorem projects_line (s : Catalog.SegmentType I) (b : I → gamma 1)
    (sample : PackSample (lattice 1) elliptic I d n) (t : ℝ) :
    let conf := configuration s b sample.1 sample.2.1
    let tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
    sampleMove sample (productProjection (d+2*n) (translatePoint b (shiftTo s.center (productLine s.direction t)))) =
      productProjection d (translatePoint (deckRep tile) (shiftTo conf.1 (productLine conf.2 t))) := by
  intro conf tile
  let p := sample.1
  let w := sample.2.1
  let f (i : I) := wordMatrix w i * sourceFrame s b p i
  let rel (i : I) := relativeFrame (f i)
  have hsrc := framePoint_ofTangent s.center s.direction t
  have hchart : framePoint (speed s ∘ p) rel t = shiftTo conf.1 (productLine conf.2 t) :=
    framePoint_chart _ (fun i => norm_nonneg _) rel t
  rw [← hsrc,← hchart]
  ext1 i
  let z := tangentLine 1 (t * speed s (p i))
  change projectPoint d ((gammaSL 1 (sample.2.2 i).out * wordMatrix w i) •
    (gammaSL 1 (b (p i)) • (frameOfTangent (s.center (p i)) (s.direction (p i)) • z))) =
    projectPoint d (gammaSL 1 (deckRep tile i) • (rel i • z))
  have eq : gammaSL 1 (frameCarry (f i)) * rel i = f i := carry_mul_relative _
  have he : (((sample.2.2 i).out * frameCarry (f i) : gamma 1) : Deck d) = deckRep tile i := by
    rw [QuotientGroup.mk_mul,QuotientGroup.out_eq']
    exact (QuotientGroup.out_eq' (tile i)).symm
  have rep := project_equal_reps _ _ he (rel i • z)
  calc
    _ = projectPoint d (gammaSL 1 (sample.2.2 i).out • (f i • z)) := by simp [f,sourceFrame,mul_smul]
    _ = projectPoint d (gammaSL 1 ((sample.2.2 i).out * frameCarry (f i)) • (rel i • z)) := by
      rw [map_mul,mul_smul (gammaSL 1 (sample.2.2 i).out) (gammaSL 1 (frameCarry (f i))) (rel i • z), ← mul_smul (gammaSL 1 (frameCarry (f i))) (rel i) z,eq]
    _ = _ := rep

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedBins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Set MeasureTheory Filter Packing
open scoped Topology Classical

variable {D : ℕ}

/-- One common short scale works for every possible input catalog, even catalogs
arising from a different fan-in or an earlier stage in a physical epoch. -/
theorem exists_preparedBins {η : ℝ} (hη : 0 < η) :
    ∃ hMax > 0, ∀ h ∈ Ioc (0:ℝ) hMax, ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (PreparedBins D S h η) := by
  obtain ⟨hMax,hm,hbins⟩ := exists_binChart_subset (D := D) hη
  refine ⟨hMax,hm,?_⟩
  intro h hh S
  obtain ⟨V,hV,hcatalog⟩ := Catalog.finite_segments S.finite_toSet (2*h)
  let reserved : Catalog.SegmentType (Cube D) :=
    ⟨WithLp.toLp 2 (fun _ => UpperHalfPlane.I),PiLp.single 2 (fun _ => false) (1:ℂ),h,
      by rw [PiLp.norm_single,norm_one],hh.1⟩
  let V' := hV.toFinset.filter (fun t => t.radius ≤ h)
  let T := insert reserved V'
  have hshort (t) (ht : t ∈ T) : t.radius ≤ h := by
    rcases Finset.mem_insert.mp ht with he | he
    · subst t; exact le_rfl
    · exact (Finset.mem_filter.mp he).2
  let c₀ : HyperbolicHost (Cube D) := WithLp.toLp 2
    (fun _ => gammaSL 1 (toBaseTile UpperHalfPlane.I) • UpperHalfPlane.I)
  have hc₀ : c₀ ∈ Framed.relativeWindow (Cube D) := fun _ => toBaseTile_mem UpperHalfPlane.I
  have test (t : T) := hbins t.val.radius ⟨t.val.positive,(hshort t.val t.property).trans hh.2⟩
    (productPositions (Cube D)) (Framed.speed t.val) (Framed.window (Cube D)) Framed.window_compact
    (Framed.relativeWindow (Cube D)) Framed.relativeWindow_subset c₀ t.val.direction t.val.unit
  choose charts spec using test
  refine ⟨⟨T,Finset.insert_nonempty _ _,hshort,?_,charts,?_,fun t => (spec t).2.1,fun t => (spec t).2.2⟩⟩
  swap
  · intro t b
    rcases (spec t).1 b with hm | he
    · exact hm
    · simpa only [he] using hc₀
  intro d x y hx hy hne hxy
  obtain ⟨t,ht,hr⟩ := hcatalog d x y hx hy hne hxy
  have he := hr.choose_spec.2.2
  rw [t.dist_ends] at he
  exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr ht,by linarith⟩),hr⟩

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The positive minimum length used to bound the midpoint bit concentration exists
also when the prepared catalog is empty. -/
theorem PreparedBins.exists_minLength : ∃ δ > 0, ∀ t : B.types, δ ≤ 2*t.val.radius := by
  by_cases hn : Nonempty B.types
  · let U := B.types.image (fun t => 2*t.radius)
    have hu : U.Nonempty := (show B.types.Nonempty from ⟨hn.some.val,hn.some.property⟩).image _
    refine ⟨U.min' hu,?_,fun t => Finset.min'_le _ _ (Finset.mem_image_of_mem _ t.property)⟩
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp (U.min'_mem hu)
    rw [←he]; linarith [t.positive]
  · exact ⟨1,zero_lt_one,fun t => (hn ⟨t⟩).elim⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Crossing Hecke Set
open scoped Classical

variable {D d n : ℕ} {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem productLine_neg (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    productLine (-v) t = productLine v (-t) := by
  ext1 i
  change tangentLine (unitDirection (-(v i))) (t * ‖-(v i)‖) =
    tangentLine (unitDirection (v i)) ((-t)*‖v i‖)
  by_cases h : v i = 0
  · simp [h,tangentLine]
  · simp [tangentLine,unitDirection,h,neg_mul,smul_neg,neg_smul]

/-- Installing a lifted pattern cannot increase distances in the quotient. -/
theorem tileProject_nonexpanding (t : I → Deck d) (x y : HyperbolicHost I) :
    dist (tileProject t x) (tileProject t y) ≤ dist x y :=
  (productProjection_dist_le _ _ _).trans_eq ((translatePoint_isometry _).dist_eq _ _)

/-- The point read from either signed slot of the sampled segment is exactly
the point obtained by moving its corresponding input endpoint. -/
theorem projects {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) (neg : Bool) :
    let y := record s kind b sample
    tileProject y.tile (endpoint y.center y.direction s.radius neg) =
      sampleMove sample (productProjection _ (translatePoint b (if neg then s.ends.1 else s.ends.2))) := by
  intro y
  cases neg with
  | false => exact (projects_line s b sample s.radius).symm
  | true =>
    change tileProject y.tile (shiftTo y.center (productLine (-y.direction) s.radius)) = _
    rw [productLine_neg]
    exact (projects_line s b sample (-s.radius)).symm

/-- On deep levels the actual distance between the moved quotient endpoints equals
the length measured in the lifted segment catalog, uniformly in every listed motion. -/
theorem eventually_length (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n (s : Catalog.SegmentType I) (b : I → gamma 1)
      (sample : PackSample (lattice 1) elliptic I d n), 2*s.radius ≤ R →
      dist (sampleMove sample (productProjection _ (translatePoint b s.ends.1)))
        (sampleMove sample (productProjection _ (translatePoint b s.ends.2))) = 2*s.radius := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) R
  refine ⟨l,?_⟩
  intro d hd n s b sample hr
  let c := configuration s b sample.1 sample.2.1
  let a := deckRep (shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1))
  let pos (t : ℝ) := translatePoint a (shiftTo c.1 (productLine c.2 t))
  have hdist : dist (pos (-s.radius)) (pos s.radius) = 2*s.radius := by
    rw [show dist (pos (-s.radius)) (pos s.radius) =
      dist (productLine c.2 (-s.radius)) (productLine c.2 s.radius) by
        unfold pos; rw [(translatePoint_isometry a).dist_eq,(shiftTo_isometry c.1).dist_eq]]
    rw [dist_productLine,configuration_unit,mul_one,show -s.radius-s.radius = -(2*s.radius) by ring,
      abs_neg,abs_of_nonneg (by linarith [s.positive])]
  have hnear : pos s.radius ∈ Metric.closedBall (pos (-s.radius)) R := by
    change dist (pos s.radius) (pos (-s.radius)) ≤ R
    rw [dist_comm,hdist]; exact hr
  have hs := (hl d hd (pos (-s.radius))).dist_eq
    ⟨pos (-s.radius),Metric.mem_closedBall_self hR⟩ ⟨pos s.radius,hnear⟩
  change dist (productProjection d (pos (-s.radius))) (productProjection d (pos s.radius)) =
    dist (pos (-s.radius)) (pos s.radius) at hs
  change dist (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction (-s.radius))))))
    (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction s.radius))))) = _
  rw [projects_line,projects_line]
  exact hs.trans hdist

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenWireCap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Catalog CombiningStep
open scoped Classical

variable {I : Type*} [Fintype I]

/-- At every nonnegative radius, the chart-to-geodesic discrepancy costs
at most the radius times the full product tangent norm. -/
theorem product_hook_le_radius {r : ℝ} (hr : 0 ≤ r) (v : PiLp 2 (fun _ : I => ℂ)) :
    dist (productChart (r • v)) (productLine v r) ≤ r * ‖v‖ := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hr (norm_nonneg _)), host_dist_sq, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  have hi : 0 ≤ r * ‖v i‖ := mul_nonneg hr (norm_nonneg _)
  have hpt : (r * ‖v i‖) • unitDirection (v i) = r • v i := by
    rw [mul_smul, norm_smul_unitDirection]
  change dist (tangentChart (r • v i)) (tangentLine (unitDirection (v i)) (r * ‖v i‖)) ≤ _
  rw [← hpt,tangentChart_hook _ (unitDirection_norm _) hi]
  exact sub_le_self _ (Real.arsinh_nonneg_iff.mpr hi)

variable {D : ℕ}

/-- Two sites in the Euclidean unit ball install at distance at most one
full original segment length. -/
theorem SeedChart.atSite_dist (c : SeedChart I D) (hr : 0 ≤ c.radius)
    {u v : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    dist (c.atSite u) (c.atSite v) ≤ 2*c.radius := by
  unfold atSite
  rw [(shiftTo_isometry c.center).dist_eq]
  refine (productChart_dist_le _ _).trans ?_
  rw [dist_smul₀,c.axes.isometry.dist_eq,Real.norm_eq_abs,abs_of_nonneg hr]
  have hlen : dist u v ≤ 2 := (dist_le_norm_add_norm _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hlen hr).trans_eq (mul_comm _ _)

/-- Bound the discrepancy at an actual physical terminal. -/
theorem SeedChart.atTerminal_dist (c : SeedChart I D) (hr : 0 ≤ c.radius) (u : Fin D × Bool) :
    dist (c.atTerminal u) (c.atSite (antipodalPosition u)) ≤ c.radius := by
  unfold atTerminal atSite
  rw [(shiftTo_isometry c.center).dist_eq,dist_comm]
  refine (product_hook_le_radius hr _).trans (mul_le_of_le_one_right hr ?_)
  rw [c.axes.norm_map]
  rcases u with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}
variable {A : Type} [Fintype A] {Q : Type*} [PseudoMetricSpace Q]

/-- A single cap `2h` is preserved by every actual joint histogram. The
endpoint tolerance can always be narrowed to `min ν 1`, in which case the
hypothesis `η ≤ 4` holds independently of the paid identity. -/
theorem preserved_wire_cap (e : PaidIdentity K D m) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {η h : ℝ} (hη : η ≤ 4)
    (fits : g.fits p bin perm positive h η)
    (hret : ∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h)
    (q : Counts e p bin perm) :
    ∀ c : (physical p bin perm e positive q).Edge, postMask p bin perm e positive q c = true →
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      dist (z (N.src c)) (z (N.dst c)) ≤ 2*h := by
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc; exact hret _ hc
  · intro a u
    rw [← g.projects a u]
    refine (g.nonexpanding a _ _).trans ?_
    let c := g.chart a
    have hterm : (G a).position ((G a).attach u) = antipodalPosition ((b a).terminal u) :=
      e.profile_placedAt (j a) (q a).val ((b a).terminal u)
    change dist (g.lift a u) (c.atSite ((G a).position ((G a).attach u))) ≤ 2*h
    rw [hterm]
    have hnear := fits.2 a u
    have hh := c.atTerminal_dist (fits.1 a).1 ((b a).terminal u)
    have hfrac : (η/4) * c.radius ≤ c.radius :=
      mul_le_of_le_one_left (fits.1 a).1 (by linarith)
    exact (dist_triangle _ (c.atTerminal ((b a).terminal u)) _).trans
      ((add_le_add (hnear.trans hfrac) hh).trans (by linarith only [(fits.1 a).2]))
  · intro a x
    refine (g.nonexpanding a _ _).trans ?_
    exact ((g.chart a).atSite_dist (fits.1 a).1 ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x))).trans
      (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num))

omit [Field K] [Fintype A] in
/-- Tightening the bin and hook tolerances preserves all conditions for the
original savings. -/
theorem CombiningStep.Placement.fits_mono (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {h h' ν ν' : ℝ}
    (hh : h ≤ h') (hν : ν ≤ ν') (fits : g.fits p bin perm positive h ν) :
    g.fits p bin perm positive h' ν' :=
  ⟨fun a => ⟨(fits.1 a).1, (fits.1 a).2.trans hh⟩, fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν (by norm_num))
      (fits.1 a).1)⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzHopCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Epoch BorderVNP.Shortening
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The tile in which an oriented midpoint is binned is a table offset of its start tile. -/
theorem centerAddress (hh : 0 < h) (t : Hop I L h) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (framedHop hh t).center)) =
      reduceMove d a * reduceMove d (centerCarry hh t) := productAddress_translate _ _ _

/-- Along the true fixed geodesic, all points of a catalog hop stay within the overall
site displacement budget. -/
theorem hop_in_ball (hh : 0 < h) (t : Hop I L h) {f : ℝ} (hf : f ∈ Icc 0 1) :
    hopPosition t f ∈ Metric.closedBall (productOrigin I) L := by
  have hn : (hopCount L h : ℝ) ≠ 0 := by simp [hopCount]; positivity
  have hle : (t.2.val : ℝ)+1 ≤ hopCount L h := by exact_mod_cast t.2.isLt
  have hp := (hopLength_bounds hh t.1).1
  rw [Metric.mem_closedBall,hopPosition,← (moveLine t.1).start,(moveLine t.1).isometry.dist_eq,Real.dist_eq,sub_zero]
  rw [abs_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hf.1) hp.le)]
  calc
    _ ≤ (hopCount L h : ℝ)*hopLength h t.1 := mul_le_mul_of_nonneg_right (by linarith [hf.2]) hp.le
    _ = moveLength t.1.val := by dsimp [hopLength]; field_simp
    _ ≤ L := (mem_allowedMoves.mp t.1.2).2

/-- Beyond a fixed level the actual projected, translated wire has precisely its catalogued
length at each subdivision hop. -/
theorem eventually_hop_length (hh : 0 < h) : ∃ l, ∀ d ≥ l, ∀ (a : I → gamma 1) (t : Hop I L h),
    dist (productProjection d (translatePoint a (hopPosition t 0)))
      (productProjection d (translatePoint a (hopPosition t 1))) = hopLength h t.1 := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a t
  let o := translatePoint a (productOrigin I)
  have hin (f : ℝ) (hf : f ∈ Icc 0 1) : translatePoint a (hopPosition t f) ∈ Metric.closedBall o L :=
    ((translatePoint_isometry a).dist_eq _ _).le.trans (hop_in_ball hh t hf)
  exact ((hl d hd o).dist_eq ⟨_,hin 0 (by simp)⟩ ⟨_,hin 1 (by simp)⟩).trans
    (((translatePoint_isometry a).dist_eq _ _).trans (dist_hopPosition hh t))

/-- All short endpoint pairs round to a pack with genuine allowed site moves, uniformly over
the tensor tables, the nonlocal subset, and the depth of the cover. -/
theorem rounded_site_routes (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {D d : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
      (atPoint : p.layout.Site → SurfaceHost I (d+1)) (charged : p.layout.Edge → Bool),
    (∀ e, charged e → dist (atPoint (p.layout.src e)) (atPoint (p.layout.dst e)) ≤ h) →
    ∃ routes : SiteRoutes p I d L, (∀ v, reduceMove d (routes.origin v) = productAddress d (atPoint v)) ∧
      (∀ e, routes.active e ↔ charged e ∧
        productAddress d (atPoint (p.layout.src e)) ≠ productAddress d (atPoint (p.layout.dst e))) ∧
      ∀ v i, routes.site v i = roundedSite d (atPoint v i) := by
  obtain ⟨L,hL,hgen,hpair⟩ := exists_move_budget (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro D d P R bits p pos charged hc
  let a (v : p.layout.Site) (i : I) : gamma 1 := (productAddress d (pos v) i).out
  have ha (v : p.layout.Site) : reduceMove d (a v) = productAddress d (pos v) :=
    funext (fun i => Quotient.out_eq _)
  let active (e : p.layout.Edge) := decide (charged e ∧
    productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e)))
  have hs (e : p.layout.Edge) (he : active e) : ∃ s ∈ allowedMoves I L,
      productAddress d (pos (p.layout.dst e)) = productAddress d (pos (p.layout.src e)) * reduceMove d s := by
    have he' := of_decide_eq_true he
    exact hpair d _ _ (hc e he'.1) he'.2
  let routes : SiteRoutes p I d L :=
    { origin := a, active := active, step := fun e he => ⟨(hs e he).choose,(hs e he).choose_spec.1⟩
      aligned := fun e he => by rw [ha,ha]; exact (hs e he).choose_spec.2 }
  refine ⟨routes,ha,fun e => by simp [routes,active],?_⟩
  intro v i
  exact congrArg (deckSite d) (congrFun (ha v) i)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

variable {I : Type*} [Fintype I] {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

namespace SiteRoutes

omit [Fintype P] in
/-- Each inserted equality site is the end of its preceding charged hop. -/
theorem physical_equality (r : SiteRoutes p I d L) {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e)) :
    r.physical h (.inr ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he,⟨j.val,r.hop_index he j.castSucc⟩) 1)) := by
  simp only [physical,Sum.elim_inr,he,reduceDIte,hopPosition]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame Expr)
open BinPackingGames.Foundations.Complexity.CookLevin
open PackedDeckCandidate

theorem packBanks_size (B : Type*) [Fintype B] (q l m w : ℕ) :
    (packBanks B q l m w).size ≤ Fintype.card (CountBits B q l w)*(4*m+1) := by
  apply (Frame.step_size_le _ _ (4*m+1) ?_).trans_eq (Nat.zero_add _)
  intro p
  unfold bankExpr
  split
  · exact PackedChoiceMux.read_size _ _
  · change 1 ≤ 4*m+1
    omega

theorem packBanks_eval {B : Type*} [Fintype B] {q l m w : ℕ} (y : ChoicePins B q l m w → Bool)
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m)
    (hraw : ∀ p, y (.inl (.inl p)) = x (.inl p)) (hflag : ∀ i, y (.inr i) = true ↔ i=j) :
    (packBanks B q l m w).eval y = bankWord x j := by
  have hid : (Frame.initial id).eval y = y := funext (Frame.initial_eval id y)
  funext p
  rcases p with ⟨s,tail⟩
  cases s <;> simp [packBanks,bankExpr,bankWord,hid,StatementCircuit.Expr.eval,
    PackedChoiceMux.read_eval _ _ y j hflag,hraw]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

private theorem first_minimum {m : ℕ} (prob score : Fin m → ℚ) (hn : ∀ i, 0 ≤ prob i)
    (hs : ∑ i, prob i = 1) :
    ∃ j, (List.finRange m).argmin score = some j ∧ score j ≤ ∑ i, prob i * score i := by
  have hm : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    subst m
    simp at hs
  cases he : (List.finRange m).argmin score with
  | none =>
    have hlen := congrArg List.length (List.argmin_eq_none.mp he)
    simp at hlen
    omega
  | some j =>
    refine ⟨j,rfl,?_⟩
    calc
      score j = ∑ i, prob i * score j := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (List.le_of_mem_argmin (List.mem_finRange i) he) (hn i)

/-- One shared circuit for the exact two-part choice. The finite probability
denominator is selected before the cover level. -/
theorem packSelection_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P U t C e M z D p : ℕ, 0 < P ∧ ∀ (l w : ℕ), 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (SelectionPins B q l m w),
        f.size ≤ PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
          Fintype.card (CountBits B q l w)*(4*m+1) + Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, PackSelected P prob x base (f.eval x) j h := by
  obtain ⟨U,t,C,e,M,z,hfinite⟩ := PackedDeckMean.weightedChoice_frames
  obtain ⟨P,hP,makeFinite⟩ := hfinite m prob hn hsum
  obtain ⟨D,p,makeDeck⟩ := translationChoice_frames B q
  refine ⟨P,U,t,C,e,M,z,D,p,hP,?_⟩
  intro l w hl hw
  obtain ⟨win,hsize,horig,hwin⟩ := makeFinite B (Fin q → Deck l) w hw
  obtain ⟨deck,hdeck,choose⟩ := makeDeck l w hl
  let staged := (packBanks B q l m w).withInput.subst win
  let next := (deck.subst (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _))).withInput
  let f := next.subst staged
  refine ⟨f,?_,?_⟩
  · simpa [f,next,staged] using Nat.add_le_add (Nat.add_le_add hsize (packBanks_size B q l m w)) hdeck
  · intro x base K A hx
    obtain ⟨hmean,hflag⟩ := hwin x base K A hx.mean hx.old hx.counts hx.width
    let score i := uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)
    obtain ⟨j,hj,havg⟩ := first_minimum prob score hn hsum
    have flags (i : Fin m) : win.eval x (.inr i) = true ↔ i=j := by
      rw [hflag]
      change (List.finRange m).argmin score = some i ↔ _
      rw [hj,Option.some.injEq]
      exact eq_comm
    have hb := packBanks_eval (win.eval x) x j (horig x) flags
    have hmid : staged.eval x = Sum.elim (win.eval x) (bankWord x j) := by
      funext a
      cases a <;> simp [staged,hb]
    let n := Fintype.card (Fin q → Deck l)
    let L := A+P*(n*K)
    have hL : L < 2^w := (fields_fit n (P*n) K L).2.trans_le (Nat.pow_le_pow_right (by decide) hx.width)
    have hcap : n*K < 2^w := lt_of_le_of_lt (by
      have hmult := Nat.mul_le_mul_right (n*K) (show 1 ≤ P from hP)
      dsimp [L]
      simpa only [one_mul] using hmult.trans (Nat.le_add_left _ A)) hL
    have hfits (s : Bool) (b : B) : (∑ g, physicalCount (bankWord x j) s b g) < 2^w := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hx.counts (if s then some j else none) b g)
      exact (by simpa [n] using h : (∑ g, physicalCount (bankWord x j) s b g) ≤ n*K).trans_lt hcap
    obtain ⟨h,hkey,hbound⟩ := choose (bankWord x j) base (packMean prob x) hfits
    have hroute : (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _)).eval
        (staged.eval x) = bankWord x j := by funext a; simp [hmid]
    have first (a : ChoicePins B q l m w) : f.eval x (.inl (.inl a)) = win.eval x a := by
      simp [f,next,hmid]
    refine ⟨j,h,⟨fun i => by rw [first]; exact flags i,
      fun p => by rw [first]; exact horig x p, fun a => by simp [f,next,hmid],
      fun b => by simp [f,next,hroute,hkey],?_,?_⟩⟩
    · intro b
      have hbank : (fun a => f.eval x (.inl (.inl (.inl a)))) = win.eval x ∘ Sum.inl :=
        funext fun a => first (.inl a)
      rw [hbank]
      exact hmean b
    · apply hbound.trans
      change score j ≤ ∑ i, prob i * score i
      exact havg

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- A sum of two output-linear gate bounds has the same single volume factor. -/
theorem addVolumeCost (v a b r s n : ℕ) (hn : 0 < n) :
    v*a*n^r + v*b*n^s ≤ v*(a+b)*n^(r+s) := by
  have hr := Nat.pow_le_pow_right hn (Nat.le_add_right r s)
  have hs := Nat.pow_le_pow_right hn (Nat.le_add_left s r)
  exact (Nat.add_le_add (Nat.mul_le_mul_left (v*a) hr) (Nat.mul_le_mul_left (v*b) hs)).trans_eq (by ring)

private theorem sum_fits {B : Type*} {q l m w P K A : ℕ}
    {x : Input B (Fin q → Deck l) m w → Bool} {base : B → ℚ} (hP : 0 < P)
    (hx : PackInputFits q l m w P K A x base) : K+K < 2^w := by
  let n := Fintype.card (Fin q → Deck l)
  let D := P*n
  let L := A+P*(n*K)
  have hn : 1 ≤ n := Fintype.card_pos
  have hmass : K ≤ L := calc
    K = 1*K := (one_mul K).symm
    _ ≤ n*K := Nat.mul_le_mul_right K hn
    _ = 1*(n*K) := (one_mul _).symm
    _ ≤ P*(n*K) := Nat.mul_le_mul_right _ hP
    _ ≤ L := Nat.le_add_left _ _
  have hbig : K+L+3*D*n^2*K^2+2*n^2*L*K < 2^choiceBits n D K L := Nat.lt_log2_self
  exact (lt_of_le_of_lt (by omega : K+K ≤ K+L+3*D*n^2*K^2+2*n^2*L*K) hbig).trans_le
    (Nat.pow_le_pow_right (by decide) hx.width)

/-- Complete physical bank update after selection, with one full-cover
volume factor in its gate count. The probability denominator is independent
of the depth and count width. -/
theorem bankState_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w),
        f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, BankState P prob x base (f.eval x) j h := by
  obtain ⟨P,U,t,C,e,M,z,D₁,p₁,hP,makeSelect⟩ := packSelection_frames B q m prob hn hsum
  obtain ⟨D₂,p₂,compact⟩ := packCost_uniform B q m U t C e M z
  obtain ⟨D₃,p₃,makeUpdate⟩ := shiftBank_frames B q
  refine ⟨P,D₂+D₁+D₃,p₂+p₁+p₃,hP,?_⟩
  intro l w hl hw
  let v := Fintype.card (Fin q → Deck l)
  let n := l+w+1
  have hn' : 0 < n := by dsimp [n]; omega
  obtain ⟨sel,hs,hsel⟩ := makeSelect l w hl hw
  obtain ⟨upd,hu,hupd⟩ := makeUpdate l w
  let get : Frame (SelectionPins B q l m w) (CountBits B q l w ⊕ Fin (keyWidth q l)) :=
    Frame.initial (Sum.elim (fun a => .inl (.inr a)) Sum.inr)
  let f := (upd.subst get).withInput.subst sel
  refine ⟨f,?_,?_⟩
  · have h₁ := hs.trans ((Nat.add_le_add_right (compact l w) _).trans (addVolumeCost v D₂ D₁ p₂ p₁ n hn'))
    simpa [f,get,v,n] using (Nat.add_le_add h₁ hu).trans (addVolumeCost v (D₂+D₁) D₃ (p₂+p₁) p₃ n hn')
  · intro x base K A hx
    obtain ⟨j,h,chosen⟩ := hsel x base K A hx
    have first : f.eval x ∘ Sum.inl = sel.eval x := by funext a; simp [f]
    have raw : get.eval (sel.eval x) = Sum.elim (bankWord x j) (keyWord q l h) := by
      funext a
      cases a <;> simp [get,chosen.banks,chosen.key]
    refine ⟨j,h,⟨first.symm ▸ chosen,?_⟩⟩
    intro b g
    have row : (fun i => f.eval x (.inr (b,g,i))) =
        fun i => upd.eval (Sum.elim (bankWord x j) (keyWord q l h)) (b,g,i) := by
      funext i; simp [f,raw]
    rw [row,hupd]
    have cap := (Nat.add_le_add (hx.counts none b g) (hx.counts (some j) b (h*g))).trans_lt (sum_fits hP hx)
    exact Nat.mod_eq_of_lt cap

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRoundingFinite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame
open scoped Classical

private theorem rounding_reindex {I : Type*} {q : ℕ} (e : I ≃ Fin q) (d : ℕ) (x y : I → Surface (d+1)) :
    productRoundingFailure d (x ∘ e.symm) (y ∘ e.symm) = coordinateRoundingFailure d x y := by
  have he : (fun i => roundedSite d (x (e.symm i))) = (fun i => roundedSite d (y (e.symm i))) ↔
      (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) := by
    constructor
    · intro h; exact funext fun i => by simpa using congrFun h (e i)
    · intro h; exact funext fun i => congrFun h (e.symm i)
  simp only [productRoundingFailure,coordinateRoundingFailure,Function.comp_apply,he]

private theorem tileConcentration_reindex {E T U : Type*} [Fintype E] [Fintype T] [Fintype U]
    [DecidableEq T] [DecidableEq U] (e : T ≃ U) (loc : E → T) (w : E → ℝ) :
    tileConcentration (tileMass (e ∘ loc) w) = tileConcentration (tileMass loc w) := by
  have h (t) : tileMass (e ∘ loc) w (e t) = tileMass loc w t := by simp [tileMass]
  unfold tileConcentration Epoch.binEnergy
  rw [Fintype.card_congr e,← e.sum_comp (fun u => (tileMass (e ∘ loc) w u)^2)]
  simp only [h]

/-- A single finite Hecke table controls total rounded width and both endpoint
loads on every finite product, with the same constants on every level. -/
theorem finite_site_rounding_bounds : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ (I : Type*) [Fintype I] (ρ : ℝ), ∃ N : ℕ, ∀ d {W : Type*} [Fintype W] (ℓ : W → L) (w : W → ℝ),
      (∀ j, 0 ≤ w j) →
      ∀ (c : W → I → Surface (d+2+2*a)) (p : W × Bool → I → Surface (d+2+2*a)),
      (∀ j k, dist (p (j,false) k) (p (j,true) k) ≤ r (ℓ j)) →
      (∀ b k, dist (c b.1 k) (p b k) ≤ ρ) →
      ∃ σ : I → Fin m,
      let out (b : W × Bool) (k : I) := surfaceMotion (hu (σ k)) (d+2) (p b k)
      let keep (j : W) := w j * coordinateRoundingFailure (d+1) (out (j,false)) (out (j,true))
      let centers (j : W) (k : I) := addressAt (d+2+2*a) (by omega) (c j k)
      let ends (b : W × Bool) (k : I) := surfaceAddress (d+1) (roundedSite (d+1) (out b k))
      (∑ j, keep j) ≤ Fintype.card I*C * ∑ j, w j * r (ℓ j) ∧
        tileConcentration (tileMass ends (fun b => keep b.1)) ≤
          2*N * tileConcentration (tileMass centers w) := by
  obtain ⟨C,hC,choose⟩ := site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  obtain ⟨a,m,u,hu,h⟩ := choose r hr hsmall
  refine ⟨a,m,u,hu,?_⟩
  intro I _ ρ
  let e := Fintype.equivFin I
  obtain ⟨N,hN⟩ := h (Fintype.card I) ρ
  refine ⟨N,?_⟩
  intro d W _ ℓ w hw c p hd hc
  obtain ⟨σ,hσ⟩ := hN d ℓ w hw (fun j => c j ∘ e.symm) (fun b => p b ∘ e.symm)
    (fun j k => hd j (e.symm k)) (fun b k => hc b (e.symm k))
  refine ⟨σ ∘ e,?_⟩
  intro out keep centers ends
  let key (l : ℕ) := e.arrowCongr (Equiv.refl (Deck l))
  have moved (b : W × Bool) (k : Fin (Fintype.card I)) :
      surfaceMotion (hu (σ k)) (d+2) (p b (e.symm k)) = out b (e.symm k) := by
    simp [out]
  have hk (j : W) : w j * productRoundingFailure (d+1)
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,false) (e.symm k)))
      (fun k => surfaceMotion (hu (σ k)) (d+2) (p (j,true) (e.symm k))) = keep j := by
    simp_rw [moved]; exact congrArg (w j * ·) (rounding_reindex e (d+1) (out (j,false)) (out (j,true)))
  dsimp only [Function.comp_apply] at hσ
  simp_rw [hk] at hσ
  refine ⟨hσ.1,?_⟩
  have hl := hσ.2
  simp_rw [moved] at hl
  change tileConcentration (tileMass (key (d+2) ∘ ends) (fun b => keep b.1)) ≤
    2*N * tileConcentration (tileMass (key (d+2+2*a) ∘ centers) w) at hl
  simpa only [tileConcentration_reindex] using hl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Cover BorderVNP.Cover.Frame Finset
open scoped Classical

private theorem width_test_mono {E : Type*} [Fintype E] (f : E → ℕ) {s t : E → Prop}
    (h : ∀ x, s x → t x) : testedWidth f s ≤ testedWidth f t := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases hs : s x
  · simp [hs,h x hs]
  · simp [hs]

private theorem localRecords_mono {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (ex : Bool) (prior payload : N.Site → ℕ) {s t : N.Site → Prop}
    (h : ∀ v, s v → t v) : localRecords N ex prior payload s ≤ localRecords N ex prior payload t := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (width_test_mono _ h)
    (width_test_mono _ (fun e => h (N.src e)))) (width_test_mono _ (fun e => h (N.dst e))))
      (width_test_mono _ (fun p => h (N.attach p)))

/-- One uniform per-tile record factor works for every candidate final motion, for both
public and expanded data, and includes all original boxes, ports, ends and histories. -/
theorem final_round_record_bounds (a : ℕ) (I : Type) [Fintype I] : ∃ C : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
    {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (x : N.Site → SurfaceHost I (d+2+2*a)) (prior payload : N.Site → ℕ) (ex : Bool)
    (M : ℕ), (∀ s, localRecords N ex prior payload (fun v =>
        (fun k => addressAt (d+2+2*a) (by omega) (x v k)) = s) ≤ M) →
    ∀ t, localRecords N ex prior payload (fun v =>
        (fun k => surfaceAddress (d+1) (roundedSite (d+1) (surfaceMotion (hg k) (d+2) (x v k)))) = t) ≤ C*M := by
  classical
  obtain ⟨C,hC⟩ := finite_product_motion_neighbors 0 a I
  refine ⟨C,?_⟩
  intro d g hg D P _ bits N x prior payload ex M hm t
  obtain ⟨sources,hin,_,hmem⟩ := hC d g hg
  let src (v : N.Site) (k : I) := addressAt (d+2+2*a) (by omega) (x v k)
  let dest (v : N.Site) (k : I) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (x v k))
  have he (v : N.Site) : src v ∈ sources (dest v) := hmem (fun k => x v k) (fun k => x v k) (by simp)
  simp only [surfaceAddress_roundedSite]
  change localRecords N ex prior payload (fun v => dest v = t) ≤ C*M
  calc
    _ ≤ localRecords N ex prior payload (fun v => src v ∈ sources t) :=
      localRecords_mono (s := fun v => dest v = t) (t := fun v => src v ∈ sources t)
        _ _ _ _ (fun v hv => hv ▸ he v)
    _ = _ := localRecords_near _ _ _ _ src (sources t)
    _ ≤ ∑ _s ∈ sources t, M := sum_le_sum (fun s _ => hm s)
    _ ≤ C*M := by simpa using Nat.mul_le_mul_right M (hin t)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenFramedPacks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions
open scoped Classical

variable {D copies d n : ℕ} {P S : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
    (b : Active input active → Cube D → gamma 1)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)

/-- The canonical bin of each cable in the parallel network is the exact sampled
bin counted by the arithmetic Hecke/deck mean. -/
theorem parallel_bin (r : S → ℝ) {η : ℝ} (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η) :
    CanonicalPlacement.bin r C (parallelPacks input) (parallelData input active kind shape b ω) =
      jointBin input (sampledBin input active (speed ∘ shape)
        (fun w x => (⟨kind w,(C (kind w)).code x⟩ : Σ k, Fin (C k).bins))
        (fun w => sourceFrame (shape w) (b w)) (fun w => movedCarry (shape w) (b w))) ω := by
  funext c
  by_cases hc : active c.1 c.2
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]
    rfl
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]

/-- On sufficiently deep covers the chart records of all copies realize the actual moved
sites and preserve true quotient lengths. The depth threshold is selected before the
motion words, deck labels, catalog, and network. -/
theorem parallel_realizes (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n copies {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
      (active : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
      (b : Active input active → Cube D → gamma 1) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
      (r : S → ℝ) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n)),
      (∀ w, (shape w).radius = r (kind w)) → (∀ w, 2*(shape w).radius ≤ R) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.1) =
        sites w.1 ((input w.1).layout.src w.2.val)) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.2) =
        sites w.1 ((input w.1).layout.dst w.2.val)) →
      CanonicalPlacement.Realizes r (parallelPacks input) (parallelData input active kind shape b ω)
        (movedOld input ω sites) (tileProject (d := d)) := by
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) R hR
  refine ⟨l,?_⟩
  intro d hd n copies P bits input active kind shape b ω r sites hk hr hs ht
  have get {c : (parallelPacks input).layout.Edge} {y}
      (hy : parallelData input active kind shape b ω c = some y) :
      ∃ h : active c.1 c.2, let w : Active input active := ⟨c.1,c.2,h⟩
        y = record (shape w) (kind w) (b w) (ω c.1) := by
    by_cases h : active c.1 c.2
    · exact ⟨h,(Option.some.inj (by simpa [parallelData,h] using hy)).symm⟩
    · simp [parallelData,h] at hy
  constructor
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) true
    simp only [ite_true] at he
    rw [hs w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) true) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) false
    simp only [Bool.false_eq_true,ite_false] at he
    rw [ht w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) false) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := hl d hd n (shape w) (b w) (ω c.1) (hr w)
    rw [hs w,ht w,hk w] at he
    exact he

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

/-- The absolute address of a charted relative midpoint is its selected tile even on a seam. -/
theorem tileProject_address (t : Cube D → Deck (d+1)) (c : HyperbolicHost (Cube D))
    (hc : c ∈ relativeWindow (Cube D)) : productTileName d (tileProject t c) = t := by
  funext i
  change ((toBaseTile (gammaSL 1 (deckRep t i) • c i))⁻¹ : Deck (d+1)) = t i
  have he : toBaseTile (c i) = 1 := (existsUnique_mem_planeTile 0 (c i)).unique (toBaseTile_mem _)
    (by simpa using hc i)
  rw [toBaseTile_smul,he,one_mul,QuotientGroup.mk_inv,inv_inv]
  exact QuotientGroup.out_eq' _

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedChildren
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Such reindexing preserves all actual distances. -/
theorem levelCast_dist {d l : ℕ} (hd : d = l) (x y : SurfaceHost I d) :
    dist (levelCast hd x) (levelCast hd y) = dist x y := by cases hd; rfl

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- Physical placement preserves length cablewise, including coincident and
inactive retained cables. The tag determines the correct listed radius. -/
theorem keeps_length
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart) :
    (B.placedStep child L ω g).KeepsLength := by
  intro i c
  let p := child i
  by_cases hc : p.active c = true
  · let w : Active (fun i => (child i).pack) (fun i => (child i).active) := ⟨i,c,hc⟩
    let a := sampleAddress (fun i => (child i).pack) (fun i => (child i).active) (fun w => speed (L.kind w).val)
      (fun w x => (⟨L.kind w,(B.chart (L.kind w)).code x⟩ : B.Bin))
      (fun w => sourceFrame (L.kind w).val (L.lift w)) (fun w => movedCarry (L.kind w).val (L.lift w))
      w (ω i)
    have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = some a := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_left hc]
    simp only [hb, Option.isSome_some, ite_true]
    rw [ite_eq_left ((p.active_iff c).mp hc).1]
    have he := g.bin_length ⟨i,c⟩ a hb
    rw [hchart] at he
    have hold := L.length w
    rw [show dist (childSites child w.1 ((child w.1).pack.layout.src w.2.val))
        (childSites child w.1 ((child w.1).pack.layout.dst w.2.val)) = _ from levelCast_dist _ _ _] at hold
    exact he.trans hold.symm
  · have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = none := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_right hc]
    simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases hcharged : p.charged c = true
    · have he : p.site (p.pack.layout.src c) = p.site (p.pack.layout.dst c) := by
        by_contra hne; exact hc ((p.active_iff c).mpr ⟨hcharged,hne⟩)
      rw [ite_eq_left hcharged,he,dist_self]
    · rw [ite_eq_right hcharged]

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochMotionEnergy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover Cover.Frame Epoch Hecke Finset
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E]

/-- Moving a distribution of records across a bijective renaming of tiles
preserves its concentration exactly. -/
theorem relabel_tile_concentration {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (a : E → S) (w : E → ℝ) :
    tileConcentration (tileMass (fun i => e (a i)) w) = tileConcentration (tileMass a w) := by
  classical
  have he (s : S) : tileMass (fun i => e (a i)) w (e s) = tileMass a w s := by simp [tileMass]
  unfold tileConcentration binEnergy
  rw [← Fintype.card_congr e, ← e.sum_comp (fun t => (tileMass (fun i => e (a i)) w t)^2)]
  simp_rw [he]

set_option maxHeartbeats 1200000 in
/-- Midpoint tile concentration of any single sampled motion, including its
component permutation and integral deck shifts. The multiplier depends on
the word depth and dimension, uniformly over all cover levels and inputs. -/
theorem sampleMove_nearby_tile_concentration (ρ : ℝ) (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (measured mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, dist (measured i) (mid i) ≤ ρ) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (measured i k)) w) := by
  classical
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ n (Fintype.card I)
  refine ⟨N,?_⟩
  intro d s E _ measured mid w hw hdist
  let ι := (Fintype.equivFin I).symm
  let j := ι.trans s.1
  let before (i : E) (k : I) := addressAt (d+2+2*n) (by omega) (measured i k)
  let after (i : E) := productTileName (d+1) (sampleMove s (mid i))
  let center (i : E) (k : Fin (Fintype.card I)) := measured i (j k)
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  let inp := j.symm.arrowCongr (Equiv.refl (Deck (d+2+2*n)))
  let g (k : Fin (Fintype.card I)) := gammaSL 1 (s.2.2 (ι k)).out * wordMatrix s.2.1 (ι k)
  have hg (k) : Clears (g k) n := sample_clears s (ι k)
  have H := (hN d g hg w (fun z : E × Unit => w z.1) hw (fun z => ⟨hw z.1,le_rfl⟩)
    center (fun z k => mid z.1 (j k)) (fun z k => (PiLp.dist_apply_le _ _ (j k)).trans (hdist z.1))).2
  have H' : tileConcentration (tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1)) ≤
      (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H
  have hunit : tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1) = tileMass (fun i => out (after i)) w := by
    funext t
    simp [tileMass,Fintype.sum_prod_type]
  rw [hunit] at H'
  calc
    _ = tileConcentration (tileMass (fun i => out (after i)) w) := (relabel_tile_concentration out after w).symm
    _ ≤ (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H'
    _ = (N:ℝ) * tileConcentration (tileMass before w) := by
      simp only [Fintype.card_unique,Nat.cast_one,mul_one]
      exact congrArg ((N:ℝ) * ·) (relabel_tile_concentration inp before w)

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochSampleVariance
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Cover Cover.Frame Epoch Framed Hecke Packing PackMotions SeedIntervals Finset
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

private theorem refined_tile_energy {T B : Type} [Fintype T] [DecidableEq T] [Fintype B]
    (N : Network D P bits) (mask : N.Edge → Bool) (tag : N.Edge → Option (T × B))
    (loc : {x : N.Edge // mask x = true} → T) (hm : ∀ x, (tag x).isSome = mask x)
    (ht : ∀ x : {x : N.Edge // mask x = true}, ∀ a, tag x.val = some a → loc x = a.1) :
    binEnergy (fun a => (count N tag a : ℝ)) ≤ binEnergy (tileMass loc (fun x => (N.width x.val : ℝ))) := by
  classical
  let f (t : T) (b : B) := (count N tag (t,b) : ℝ)
  have row (t : T) : (∑ b, f t b) = tileMass loc (fun x => (N.width x.val : ℝ)) t := by
    simp only [f,count_eq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    let g (x : N.Edge) := ∑ b : B, if tag x = some (t,b) then (N.width x : ℝ) else 0
    change ∑ x, g x = _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => mask x = true) g]
    have hz : (∑ x : {x : N.Edge // ¬mask x = true}, g x.val) = 0 := by
      apply sum_eq_zero
      intro x _
      have hn : tag x.val = none := by
        cases he : tag x.val with
        | none => rfl
        | some a => exact False.elim (x.property ((hm x.val).symm.trans (by simp [he])))
      simp [g,hn]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro x _
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((hm x.val).trans x.property)
    rcases a with ⟨t',b'⟩
    by_cases h : t' = t <;> simp [g,ha,ht x _ ha,h]
  have hrow (t : T) : (∑ b, f t b ^ 2) ≤ (tileMass loc (fun x => (N.width x.val : ℝ)) t)^2 := by
    rw [← row,pow_two,sum_mul]
    apply sum_le_sum
    intro b _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f t) (fun _ _ => Nat.cast_nonneg _) (mem_univ b))
      (Nat.cast_nonneg _)
  unfold binEnergy
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => hrow t

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n : ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

private theorem shift_line_zero {I : Type*} (x : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) :
    shiftTo x (productLine v 0) = x := by
  refine (congrArg (shiftTo x) ?_).trans (shiftTo_chart_zero x)
  ext1 i
  change tangentLine (unitDirection (v i)) (0 * ‖v i‖) = tangentChart 0
  simp [tangentLine]

/-- The absolute component of the actual finite sample bin is exactly the
tile name of the moved midpoint, including for a center on a seam. -/
theorem sample_midpoint_tile (w : Active input active)
    (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift w)) =
      shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1) := by
  let t := shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1)
  let conf := configuration (kind w).val (lift w) s.1 s.2.1
  have H := projects_line (kind w).val (lift w) s 0
  change sampleMove s (productProjection _ (translatePoint (lift w)
    (shiftTo (kind w).val.center (productLine (kind w).val.direction 0)))) =
    tileProject t (shiftTo conf.1 (productLine conf.2 0)) at H
  rw [shift_line_zero,shift_line_zero] at H
  exact (congrArg (productTileName (d+1)) H).trans
    (tileProject_address t conf.1 (configuration_center (kind w).val (lift w) s.1 s.2.1))

set_option maxHeartbeats 1200000 in
/-- Relative-bin counts refine the physical moved midpoint tile counts. -/
theorem tag_refines_midpoints (i : Fin copies) (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    binEnergy (fun a => (count (input i).layout (B.tag (d := d+2) (n := n) input active kind lift i s) a : ℝ)) ≤
    binEnergy (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
      productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩)))
      (fun x => ((input i).layout.width x.val : ℝ))) := by
  classical
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩
  let loc (x : E) := productTileName (d+1) (sampleMove s (mid x))
  let w (x : E) := ((input i).layout.width x.val : ℝ)
  let tag := B.tag (d := d+2) (n := n) input active kind lift i s
  have hm (x) : (tag x).isSome = active i x := by
    by_cases hx : active i x = true
    · simp [tag,PreparedBins.tag,sampledBin,hx]
    · simp [tag,PreparedBins.tag,sampledBin,Bool.eq_false_iff.mpr hx]
  have ht (x : E) (a) (ha : tag x.val = some a) : loc x = a.1 := by
    have hs := sample_midpoint_tile (d := d) (n := n) B input active kind lift ⟨i,x⟩ s
    have he := Option.some.inj (by simpa [tag,PreparedBins.tag,sampledBin,x.property] using ha)
    exact hs.trans (congrArg Prod.fst he)
  exact refined_tile_energy (input i).layout (active i) tag loc hm ht

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

variable [NeZero D]

set_option maxHeartbeats 900000 in
/-- A word cutoff is chosen for the prepared catalog and a depth cutoff for the short
scale. For every finite input at these levels, the exact sampled-bin partition gives
a fitted physical placement and half coverage by the true mean, simultaneously for
all whole-pack samples. -/
theorem eventually_fitted {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l, ∀ d ≥ l, ∀ {copies m : ℕ} {P : Type} {bits : P → ℕ}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
      (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
      let bin := jointBin input mb ω
      let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
      ∃ g : Placement (m := m) (parallelPacks input) bin perm (Cube D) (SurfaceHost (Cube D) (d+1)),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        g.fits (parallelPacks input) bin perm (fun _ => true) h ν ∧
        (g.input (parallelPacks input) bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius)
          (binMean input mb (sampleProb (d+1) n)) := by
  have mix := eventually_catalog_half (D := D) (I := Cube D) (fun t : B.types => speed t.val)
    B.length (fun t => (B.chart t).code) (fun t => (B.chart t).perm) (fun t b => (B.regular t b).1)
    (fun t b => (B.regular t b).2) B.invariant (fun t => mul_nonneg (by norm_num) t.val.positive.le)
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  obtain ⟨lR,hR⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  filter_upwards [mix] with n hn
  refine ⟨max l lR,?_⟩
  intro d hd copies m P bits input active sites L ω mb bin perm
  let r := fun t : B.types => t.val.radius
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let old := movedOld input ω sites
  let p := parallelPacks input
  have hs (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.1) =
      sites w.1 ((input w.1).layout.src w.2.val) := by
    exact L.src w
  have ht (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.2) =
      sites w.1 ((input w.1).layout.dst w.2.val) := by
    exact L.dst w
  have short (w : Active input active) : 2*(shape w).radius ≤ 2*h :=
    mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num)
  have lens (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [←hs w,←ht w]
    exact hl (d+1) (by omega) n _ _ _ (short w)
  have re := hR (d+1) (by omega) n copies input active L.kind shape L.lift ω r sites (fun _ => rfl) short hs ht
  have hbin : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart p data old tileProject
    tileProject_nonexpanding re (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  refine ⟨g,hg,hc,hp,hfit,?_⟩
  have he := hn input active L.kind (d+1) (fun w => sourceFrame (shape w) (L.lift w))
    (fun w => movedCarry (shape w) (L.lift w)) (fun i s v => sampleMove s (sites i v)) ω lens
  let mean := binMean input mb (sampleProb (d+1) n)
  let leng : (Cube D → Deck (d+1)) × B.Bin → ℝ := catalogLength B.length (d+1)
  change chargedLength p.layout old (fun c => (bin c).isSome) / copies / 2 ≤ matchedLength perm leng mean at he
  have leftEq : g.input p bin perm = chargedLength p.layout old (fun c => (bin c).isSome) :=
    congrArg (fun place => chargedLength p.layout place (fun c => (bin c).isSome)) hg
  have rightEq : (fun a => 2*(g.chart a).radius) = leng :=
    congrArg (fun chart : (Cube D → Deck (d+1)) × B.Bin → SeedChart (Cube D) D =>
      fun a => 2*(chart a).radius) hc
  exact (congrArg (fun x : ℝ => x / copies / 2) leftEq).le.trans
    (he.trans_eq (congrArg (fun f => matchedLength perm f mean) rightEq.symm))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedMean
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1)

/-- Each tagged relative classifier fiber is either a regular bin of its type
or the empty set when the two public type indices differ. -/
theorem measurable_catalogCode (t : B.types) (u : B.Bin) :
    MeasurableSet ((fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {u}) := by
  rcases u with ⟨u,b⟩
  by_cases he : t = u
  · subst u
    simpa only [Set.preimage,mem_singleton_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] using (B.regular t b).1
  · have hf : (fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {⟨u,b⟩} = ∅ := by
      ext x
      simp [Sigma.ext_iff,he]
    rw [hf]; exact MeasurableSet.empty

set_option maxHeartbeats 600000 in
/-- The true mean norm bound for the chosen whole-pack sample, directly in terms
of the charged length of the actual measured union of input sites. -/
theorem tag_mean_norm {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ t : B.types, δ ≤ B.length t)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
    (hl : ∀ w : Active input active, ∀ s : PackSample (lattice 1) elliptic (Cube D) d n,
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (kind w)) :
    let mb := B.tag (d := d) (n := n) input active kind b
    Real.sqrt (Fintype.card (Cube D → Deck d)) * Real.sqrt (binEnergy (binMean input mb (sampleProb d n))) ≤
      δ⁻¹ * (chargedLength (parallelPacks input).layout (movedOld input ω sites)
        (fun c => (jointBin input mb ω c).isSome) / copies) := by
  intro mb
  have H := sampledBinMean_norm_le_chargedLength (I := Cube D) (B := B.Bin) (depth := d) (n := n) (Q := SurfaceHost (Cube D) d) input active (fun w => speed (kind w).val)
    (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))
    (fun w => B.measurable_catalogCode (kind w))
    (fun i s v => sampleMove s (sites i v)) ω (fun w => B.length (kind w)) hδ (fun w => hmin (kind w)) hl
  dsimp only [mb,tag,movedOld]
  rw [inv_mul_eq_div]
  exact H

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedMidpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set
open scoped Classical

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
    (L : Labels B input active sites)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

omit [NeZero D] in
private theorem dist_center_src {c : HyperbolicHost (Cube D)} {v : Direction D ℂ} {r : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) : dist c (endpoint c v r true) = r := by
  have hz : productLine (-v) 0 = productChart 0 := by
    ext1 i
    change tangentLine _ (0 * _) = tangentChart 0
    simp [tangentLine]
  calc
    _ = dist (shiftTo c (productLine (-v) 0)) (shiftTo c (productLine (-v) r)) := by
      rw [hz,shiftTo_chart_zero]; rfl
    _ = r := by rw [(shiftTo_isometry c).dist_eq,dist_productLine,zero_sub,abs_neg,abs_of_nonneg hr,norm_neg,hv,mul_one]

/-- The midpoint and address hypotheses of the two physical epoch bounds hold for
every sampled placement, with the same midpoint for its record and concentration counts. -/
theorem physical_midpoints :
    let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
    let bin := jointBin input mb ω
    let p := parallelPacks input
    let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
    ∀ (g : Placement (m := m) p bin perm (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      ∃ (oldMid : p.layout.Edge → SurfaceHost (Cube D) (d+1))
        (addr : p.layout.Edge → (Cube D → Deck (d+1)) × B.Bin),
        (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
          dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) ∧
        ∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center) := by
  intro mb bin p perm g hold hchart hproject
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let r := fun t : B.types => t.val.radius
  have hbins : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  let mid := fun c : p.layout.Edge => match data c with
    | some y => tileProject y.tile y.center
    | none => surfaceMidpoint (g.old (p.layout.src c)) (g.old (p.layout.dst c))
  let reserve : B.types := ⟨B.nonempty.choose,B.nonempty.choose_spec⟩
  let fallback : B.Bin := ⟨reserve,(B.chart reserve).code (reserve.val.center,reserve.val.direction)⟩
  let addr := fun c : p.layout.Edge => (bin c).getD (productTileName d (mid c),fallback)
  refine ⟨mid,addr,?_,?_⟩
  · intro c a ha
    refine ⟨by simp [addr,ha],?_⟩
    have he := congrFun hbins c
    rw [ha] at he
    change (data c).map (CanonicalPlacement.address r B.chart) = some a at he
    cases hd : data c with
    | none => simp [hd] at he
    | some y =>
      have hy : CanonicalPlacement.address r B.chart y = a := Option.some.inj (by simpa [hd] using he)
      subst a
      have hm : mid c = tileProject y.tile y.center := by simp [mid,hd]
      rw [hm]
      refine ⟨(tileProject_address y.tile y.center y.mem).symm,?_⟩
      have hs : tileProject y.tile (endpoint y.center y.direction (r y.kind) true) = g.old (p.layout.src c) := by
        by_cases hc : active c.1 c.2
        · let w : Active input active := ⟨c.1,c.2,hc⟩
          have hey : record (shape w) (L.kind w) (L.lift w) (ω c.1) = y :=
            Option.some.inj (by simpa [data,parallelData,hc,w] using hd)
          subst y
          rw [hold]
          have hproj := projects (shape w) (L.kind w) (L.lift w) (ω c.1) true
          simp only [ite_true] at hproj
          rw [L.src w] at hproj
          exact hproj
        · simp [data,parallelData,hc] at hd
      rw [g.bin_length _ _ ha,hchart,← hs]
      calc
        _ ≤ dist y.center (endpoint y.center y.direction (r y.kind) true) := tileProject_nonexpanding _ _ _
        _ = r y.kind := dist_center_src y.norm y.kind.val.positive.le
        _ = _ := by change r y.kind = 2*r y.kind/2; ring
  · intro a
    rw [hproject,hchart]
    exact (tileProject_address a.1 _ (B.relative a.2.1 a.2.2)).symm

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPreparedDeckTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Crossing Epoch PackMotions Packing SeedIntervals PackedDeckMean PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D d n copies q m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- Count covariance under the left posttranslation in the actual sample tag. -/
theorem translated_count (i : Fin copies) (c : MotionCandidate (lattice 1) elliptic (Cube D) n)
    (t g : Cube D → Deck d) (b : B.Bin) :
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,t)) (g,b) =
    count (input i).layout (B.tag input active kind lift i (c.1,c.2,1)) (t⁻¹*g,b) := by
  simp only [count_eq_sum]
  apply Finset.sum_congr rfl
  intro edge _
  by_cases ha : active i edge = true
  · simp [tag,sampledBin,ha,sampleAddress,shiftedAddress,Prod.ext_iff,eq_inv_mul_iff_mul_eq]
  · simp [tag,sampledBin,ha]

variable (enum : Fin q ≃ Cube D) (index : Fin m ≃ MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Counts from the selected samples add up exactly to the updated circuit bank. -/
theorem joint_deck_count (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck d)
    (g : Fin q → Deck d) (b : B.Bin) :
    count (parallelPacks input).layout (jointBin input (B.tag input active kind lift)
      (fun i => deckSample enum index (choice i,deck i))) (g ∘ enum.symm,b) =
      ∑ i, B.deckCounts input active kind lift enum index i (choice i) b (deck i*g) := by
  rw [joint_count]
  apply Finset.sum_congr rfl
  intro i _
  have eq := B.translated_count input active kind lift i (index (choice i))
    ((deck i ∘ enum.symm)⁻¹) (g ∘ enum.symm) b
  rw [inv_inv] at eq
  exact eq

private theorem mean_reindex {J T G H : Type*} [Fintype J] [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃ H) (prob : J → ℚ) (C : J → T → H → ℕ) (b : T) (x : H) :
    mean prob C b x = mean prob (fun j t g => C j t (e g)) b 1 := by
  rw [mean_eq,mean_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [e.sum_comp (fun z => (C j b z : ℚ)),Fintype.card_congr e]

private theorem indexed_mean {I T : Type} [Fintype I] [inst : DecidableEq I]
    (label : Fin m ≃ MotionCandidate (lattice 1) elliptic I n)
    (C : Fin m → T → (I → Deck d) → ℕ) (b : T) (x : I → Deck d) :
    (∑ s : PackSample (lattice 1) elliptic I d n, packWeight (lattice 1) elliptic s *
      (C (label.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability (lattice 1) elliptic (label j)) C b x := by
  have he : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  subst inst
  exact indexed_pack_mean_eq (lattice 1) elliptic label C b x

/-- The actual geometric bin mean, after reindexing the coordinate and candidate
sets, is the average of the circuit's real motion means. -/
theorem deck_binMean (g : Fin q → Deck d) (b : B.Bin) :
    binMean input (B.tag (d := d) (n := n) input active kind lift) (sampleProb d n) (g ∘ enum.symm,b) =
      (∑ i, motionMean (motionWeight (fun _ => fun j => motionProbability (lattice 1) elliptic (index j)))
        (moved (B.deckCounts input active kind lift enum index)) i (g,b)) / copies := by
  let C (i : Fin copies) (j : Fin m) (b : B.Bin) (x : Cube D → Deck d) :=
    count (input i).layout (B.tag input active kind lift i ((index j).1,(index j).2,1)) (x,b)
  let prob (j : Fin m) := motionProbability (lattice 1) elliptic (index j)
  let key := enum.arrowCongr (Equiv.refl (Deck d))
  unfold binMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have total : (∑ s : PackSample (lattice 1) elliptic (Cube D) d n,
      packWeight (lattice 1) elliptic s *
        (count (input i).layout (B.tag input active kind lift i s) (g ∘ enum.symm,b) : ℚ)) =
      mean prob (C i) b (g ∘ enum.symm) := by
    refine Eq.trans ?_ (indexed_mean index (C i) b (g ∘ enum.symm))
    apply Finset.sum_congr rfl
    rintro ⟨π,v,t⟩ _
    congr 2
    have hj := index.apply_symm_apply (π,v)
    simpa only [C,hj] using B.translated_count input active kind lift i (π,v) t (g ∘ enum.symm) b
  have changeKey := mean_reindex key prob (C i) b (g ∘ enum.symm)
  rw [changeKey] at total
  have realTotal := congrArg ((↑) : ℚ → ℝ) total
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast] at realTotal
  exact realTotal.trans (mean_cast (fun _ => prob) (B.deckCounts input active kind lift enum index) i (g,b))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Original endpoint coordinates at the stable live row. -/
theorem dense_endpoints (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.src (Names.denseSlot p.pack.layout number c) = p.pack.layout.src c ∧
    (p.dense number).pack.layout.dst (Names.denseSlot p.pack.layout number c) = p.pack.layout.dst c :=
  ⟨Names.src_slot p.pack.layout _ _ c, Names.dst_slot p.pack.layout _ _ c⟩

/-- The dense row keeps the original integral bit width. -/
theorem dense_width (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.width (Names.denseSlot p.pack.layout number c) = p.pack.layout.width c :=
  Names.width_slot p.pack.layout _ _ c

/-- The physical charge and chosen midpoint are carried at the saved row. -/
theorem dense_marks (c : p.pack.layout.Edge) :
    (p.dense number).charged (Names.denseSlot p.pack.layout number c) = p.charged c ∧
    (p.dense number).midpoint (Names.denseSlot p.pack.layout number c) = p.midpoint c := by
  exact ⟨congrArg p.charged ((Names.denseSlot p.pack.layout number).symm_apply_apply c),
    congrArg p.midpoint ((Names.denseSlot p.pack.layout number).symm_apply_apply c)⟩

/-- The charged length on the quotient host is preserved cable by cable. -/
theorem dense_length : (p.dense number).length = p.length := by
  unfold length chargedLength
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [(p.dense_marks number c).1, p.dense_width number c,
    (p.dense_endpoints number c).1, (p.dense_endpoints number c).2]
  rfl

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackSequence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

theorem priorAt_succ {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    priorAt step z (i.val+1) = stateAt step z i ∘ nextPriorPin := by simp [priorAt,stateAt,i.isLt]

/-- Compile the successive pack motions as one circuit, retaining all selected
flags and keys. The K input arrays remain shared between the layers. -/
theorem traceFrame {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) (r : ℕ) (hr : r ≤ K) :
    ∃ f : Frame (PackTables B q l m w K) (PackTracePins B q l m w r),
      f.size ≤ 1 + r*step.size ∧ ∀ z, f.eval z = traceAssignment step z hr := by
  induction r with
  | zero =>
    let gate := (Frame.initial (Empty.elim : Empty → PackTables B q l m w K)).step (fun _ : Unit => .const false)
    let f : Frame (PackTables B q l m w K) (PackTracePins B q l m w 0) := gate.select (fun _ => ())
    have hs := Frame.step_size_le (Frame.initial (Empty.elim : Empty → PackTables B q l m w K))
      (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
    refine ⟨f,by simpa [f,gate] using hs,?_⟩
    intro z
    funext p
    rcases p with p | ⟨i,_⟩
    · simp [f,gate,traceAssignment,priorAt,StatementCircuit.Expr.eval]
    · exact i.elim0
  | succ r ih =>
    obtain ⟨old,hsize,hold⟩ := ih (by omega)
    let i : Fin K := ⟨r,by omega⟩
    let Mid := PackTables B q l m w K ⊕ PackTracePins B q l m w r
    let feed : Frame Mid (Input B (Fin q → Deck l) m w) :=
      Frame.initial (fun p => (stagePin i p).elim Sum.inl (fun a => .inr (.inl a)))
    let run := (step.subst feed).withInput
    let route : PackTracePins B q l m w (r+1) → Mid ⊕ BankStatePins B q l m w :=
      Sum.elim (fun a => .inr (nextPriorPin a))
        (fun p => Fin.lastCases (.inr (motionPin p.2)) (fun j => .inl (.inr (.inr (j,p.2)))) p.1)
    let f := (run.select route).subst old.withInput
    refine ⟨f,?_,?_⟩
    · have hh : old.withInput.size = old.size := Frame.withInput_size old
      simpa [f,run,feed,hh,Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_right hsize step.size
    · intro z
      let mid := old.withInput.eval z
      have input : feed.eval mid = stageAssignment z (priorAt step z r) i := by
        funext p
        rcases p with ⟨_|c,p⟩ | p <;> simp [feed,mid,stageAssignment,stagePin,hold,traceAssignment]
      funext p
      rcases p with p | ⟨j,b⟩
      · change f.eval z (.inl p) = priorAt step z (r+1) p
        have hnext : priorAt step z (r+1) = stateAt step z i ∘ nextPriorPin := priorAt_succ step z i
        rw [hnext]
        simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,stateAt,i]
      · induction j using Fin.lastCases with
        | last =>
          have hi : Fin.castLE hr (Fin.last r) = i := by apply Fin.ext; rfl
          simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,traceAssignment,stateAt,hi]
        | cast j =>
          simp only [f,Frame.subst_eval,Frame.select_eval,run,route,Sum.elim_inr,Fin.lastCases_castSucc,
            Frame.withInput_eval_inl]
          exact (Frame.withInput_eval_inr old z (.inr (j,b))).trans (congrFun (hold z) (.inr (j,b)))

/-- The full compiled tower of pack choices and the verified one-pack
transition used at every stage. -/
theorem packSequence_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
        (f : Frame (PackTables B q l m w K) (PackTracePins B q l m w K)),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        (∀ x base N A, PackInputFits q l m w P N A x base →
          ∃ j h, BankState P prob x base (step.eval x) j h) ∧
        ∀ z, f.eval z = traceAssignment step z (le_rfl : K ≤ K) := by
  obtain ⟨P,D,p,hP,make⟩ := bankState_frames B q m prob hn hsum
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hl hw
  obtain ⟨step,hs,he⟩ := make l w hl hw
  obtain ⟨f,hf,htrace⟩ := traceFrame step K le_rfl
  exact ⟨step,f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hs) _),he,htrace⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackRunData
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open PackedDeckCandidate

theorem baseAt_succ {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) (i : Fin K) (b : B) :
    baseAt prob z (i.val+1) b = baseAt prob z i.val b + PackedDeckMean.mean prob (tableCount z i) b 1 := by
  simp [baseAt,i.isLt]

/-- A convex average of counts bounded by H is bounded by H, even after
the independent uniform deck posttranslation. -/
theorem packMean_le {B J G : Type*} [Fintype J] [Fintype G] [Group G] (prob : J → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) (C : J → B → G → ℕ) (H : ℕ)
    (hc : ∀ j b g, C j b g ≤ H) (b : B) (x : G) : PackedDeckMean.mean prob C b x ≤ H := by
  rw [PackedDeckMean.mean_eq]
  calc
    _ ≤ ∑ j, prob j * H := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (show (0:ℚ) < Fintype.card G by exact_mod_cast Fintype.card_pos)).mpr (by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hc j b g)
        have h' : ∑ g, C j b g ≤ H * Fintype.card G := by simpa [mul_comm] using h
        exact_mod_cast h')) (hn j)
    _ = H := by rw [← Finset.sum_mul,hs,one_mul]

/-- The cumulative rational mean is bounded by the number of processed
packs times the per-cell input bound. -/
theorem baseAt_le {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j)
    (hs : ∑ j, prob j = 1) (z : PackTables B q l m w K → Bool) (H : ℕ)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H) (r : ℕ) (b : B) :
    baseAt prob z r b ≤ (r:ℚ)*H := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    have h : (if hr : r < K then PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0) ≤ H := by
      split
      · exact packMean_le prob hn hs _ H (hc _) b 1
      · positivity
    simpa [baseAt,add_mul] using add_le_add ih h

/-- Reading the count and mean banks of the next circuit stage is exactly
reading the new count and numerator ports of this stage. -/
theorem nextBank_eq {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    (∀ b g, bankAt step z (i.val+1) b g = ParseBatchSort.value (fun s => stateAt step z i (.inr (b,g,s)))) ∧
    (∀ b, storedAt step z (i.val+1) b =
      meanNumerator (fun a => stateAt step z i (.inl (.inl (.inl (.inl a))))) b) := by
  constructor <;> intros <;> simp [bankAt,storedAt,priorAt_succ,meanNumerator,nextPriorPin]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackRunBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

variable {B : Type*} [Fintype B] {q l m w K P H : ℕ}

private theorem fitsAt (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K)
    (hc0 : ∀ b g, bankAt step z i.val b g ≤ i.val*H)
    (hT : ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z i.val b = storedAt step z i.val b) :
    PackInputFits q l m w P (K*H+H) ((P*Fintype.card (Fin q → Deck l))*(K*H))
      (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val) := by
  let D := P*Fintype.card (Fin q → Deck l)
  refine ⟨hT,?_,?_,hw⟩
  · intro b
    change storedAt step z i.val b ≤ D*(K*H)
    have h₁ := baseAt_le prob hn hs z H hc i.val b
    have h₂ : (i.val : ℚ)*H ≤ (K : ℚ)*H :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (Nat.cast_nonneg _)
    have hh : (storedAt step z i.val b : ℚ) ≤ (D : ℚ)*((K:ℚ)*H) := by
      rw [← hT b]
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg D)
    exact_mod_cast hh
  · rintro (_|j) b g
    · exact (hc0 b g).trans ((Nat.mul_le_mul_right H i.isLt.le).trans (Nat.le_add_right _ _))
    · exact (hc i j b g).trans (Nat.le_add_left _ _)

/-- The two stored banks stay within range and contain the exact physical
counts and cleared expected means at every prefix. -/
theorem runBankBounds (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (r : ℕ) (hr : r ≤ K) :
    (∀ b g, bankAt step z r b g ≤ r*H) ∧
    ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z r b = storedAt step z r b := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    let i : Fin K := ⟨r,by omega⟩
    obtain ⟨hcounts,hT⟩ := ih (by omega)
    obtain ⟨j,h,hstate⟩ := verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)
    obtain ⟨nextCount,nextMean⟩ := nextBank_eq step z i
    constructor
    · intro b g
      have h₁ : bankAt step z (r+1) b g = bankAt step z r b g + tableCount z i j b (h*g) :=
        (nextCount b g).trans (hstate.accumulated b g)
      rw [h₁,Nat.succ_mul]
      exact Nat.add_le_add (hcounts b g) (hc i j b (h*g))
    · intro b
      change ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z (i.val+1) b = storedAt step z (i.val+1) b
      rw [baseAt_succ,nextMean]
      exact hstate.selected.updated b

/-- Each circuit stage has a genuine selected finite candidate and deck
translation, with no assumption about a future pack's choice. -/
theorem allStates (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K) :
    ∃ j h, BankState P prob (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val)
      (stateAt step z i) j h := by
  obtain ⟨hcounts,hT⟩ := runBankBounds prob hn hs step verified z hc hw i.val i.isLt.le
  exact verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

/-- Independent per-catalog existence selects a whole finite path before
any of the actual packs, levels, or profile choices are supplied. -/
theorem exists_prepared_path {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S)
    (prepare : ∀ s, Nonempty (Step s)) (b : ℕ) (initial : S) :
    ∃ path : PreparedPath b Step advance, path.catalog 0 = initial := by
  let select := fun s => (prepare s).some
  let catalog (n : ℕ) : S := Nat.rec initial (fun _ s => advance s (select s)) n
  exact ⟨⟨catalog,fun i => select (catalog i.val),fun _ => rfl⟩,rfl⟩

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

/-- The product quotient at each output level is a surjective image of the
starting one, so the same V controls the additive tile loss everywhere. -/
theorem tiles_le_start (I : Type*) [Fintype I] (terminal last j : ℕ) :
    Fintype.card (I → Deck (level word terminal last j + 1)) ≤
      Fintype.card (I → Deck (level word terminal last 0 + 1)) := by
  let hl := Nat.succ_le_succ (le_start word terminal last j)
  let f := fun (x : I → Deck (level word terminal last 0 + 1)) i => deckReduction hl (x i)
  exact Fintype.card_le_of_surjective f (Function.Surjective.piMap (fun _ => deckReduction_surjective hl))

/-- Given the starting level, one explicit threshold enforces all the chosen
output-depth floors and the final rounding floor at once. -/
theorem of_start (last lastFloor : ℕ) (floor : Fin b → ℕ) {high : ℕ}
    (hhigh : totalDrop word last + (lastFloor + ∑ i, floor i) ≤ high) :
    let terminal := high - totalDrop word last
    level word terminal last 0 = high ∧ lastFloor ≤ terminal ∧
    ∀ i : Fin b, floor i ≤ level word terminal last (i.val+1) := by
  intro terminal
  have hl : lastFloor + ∑ i, floor i ≤ terminal := by dsimp [terminal]; omega
  refine ⟨by rw [start]; dsimp [terminal]; omega,by omega,?_⟩
  intro i
  have hi : floor i ≤ ∑ i, floor i := single_le_sum (f := floor) (fun i _ => Nat.zero_le _) (mem_univ _)
  exact (show floor i ≤ terminal by omega).trans (terminal_le word _ _ _)

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSiteIncidence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {I : Type*} [Fintype I] {d D : ℕ} {L h : ℝ} {P R : Type*} {bits : P → ℕ}
  {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- The initial `X` in the midpoint metric is bounded by the catalog size times the initial
`Xsite`. Both expressions use exactly the same level's tile-count normalization. -/
theorem initial_midpoint_concentration (hh : 0 < h) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (∑ b, (r.midpointBits hh b)^2) ≤
      Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
        Real.sqrt (∑ b, (r.incidence b)^2)) := by
  classical
  let start (e : r.Active) := r.sourceAddress e.val
  let kind (e : r.Active) := r.step e.val e.property
  let w (e : r.Active) : ℝ := p.layout.width e.val
  let rows := sourceRows start kind w
  let offset (t : Hop I L h) := reduceMove d (centerCarry hh t)
  have hp : ∀ a s, 0 ≤ rows a s := sourceRows_nonneg start kind (fun e => Nat.cast_nonneg _)
  have hb (b : I → Deck (d+1)) : r.midpointBits hh b = slotMass rows offset b := by
    unfold midpointBits
    change _ = slotMass (sourceRows start kind w) offset b
    rw [slotMass_rows]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro j _
    have haddr : r.segmentAddress hh e j = start e * offset (kind e,j) := centerAddress _ _ _ _
    rw [haddr]
  have hsrc (a : I → Deck (d+1)) : sourceMass rows a ≤ r.incidence a := by
    change sourceMass (sourceRows start kind w) a ≤ _
    rw [sourceMass_rows]
    unfold incidence
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun e _ => by split_ifs <;> positivity)
  have henergy := slotMass_energy rows offset hp
  have he : (∑ a, sourceMass rows a^2) ≤ ∑ a, r.incidence a^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hp a s)) (hsrc a) 2)
  have hz := Real.sqrt_le_sqrt (henergy.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  simp_rw [hb]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Nonlocal width and incidence concentration are both nonnegative. -/
theorem nonneg_width_concentration : 0 ≤ s.nonlocalWidth ∧ 0 ≤ s.incidenceConcentration := by
  refine ⟨sum_nonneg (fun _ _ => ?_),mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

/-- Initial length and concentration in the precise normalization expected by
`Shortening.exists_shortening_epoch`. Both estimates use the actual geodesic subdivision. -/
theorem initial_for_recurrence (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hweight : 0 < weight)
    (hM : s.potential weight ≤ M) :
    chargedLength (p.layout.subdivide (s.routes h)) (s.physical h) (fun j => s.active j.1) ≤ M*L ∧
    tileConcentration (s.midpointBits hh) ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hw,hx⟩ := s.nonneg_width_concentration
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ M at hM
  have h1 : s.nonlocalWidth ≤ M := by linarith [mul_nonneg hweight.le hx]
  have h2 : s.incidenceConcentration ≤ M / weight := (le_div_iff₀ hweight).mpr (by linarith)
  constructor
  · apply (s.chargedLength_subdivided hh).trans
    simpa only [nonlocalWidth,mul_comm L] using (mul_le_mul_of_nonneg_right h1 hL)
  have he : tileConcentration (s.midpointBits hh) ≤
      (Fintype.card (Hop I L h) : ℝ)*s.incidenceConcentration := s.initial_midpoint_concentration hh
  exact he.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring))

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundPlacedInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.CombiningStep BorderVNP.Epoch BorderVNP.Crossing Finset
open scoped Classical

variable {D d : ℕ} {I P : Type} [Fintype I] {R : Type*} [CommSemiring R]
  {bits : P → ℕ} {L h : ℝ} {p : Pack D P bits R} (s : SiteRoutes p I d L)

private theorem pop_le (hh : 0 < h) (t : I → Deck (d+1)) :
    (testedWidth (s.initialPlacedPack hh).pack.layout.width ((s.initialPlacedPack hh).occupies t) : ℝ) ≤
      s.midpointBits hh t := by
  classical
  let F (e : p.layout.Edge) := if he : s.active e then
    ∑ j : Fin (hopCount L h), if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0 else 0
  have hF : (∑ e, F e) = s.midpointBits hh t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => s.active e = true) F]
    have hn : (∑ e : {e // ¬ s.active e = true}, F e.val) = 0 :=
      sum_eq_zero (fun e _ => by simp [F,e.property])
    rw [hn,add_zero]
    apply sum_congr rfl
    intro e _
    simp [F,e.property]
  rw [← hF]
  unfold testedWidth
  push_cast
  change (∑ x : Σ e, Fin ((s.routes h).interior e + 1), if (s.initialPlacedPack hh).occupies t x then (p.layout.width x.1 : ℝ) else 0) ≤ _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  by_cases he : s.active e
  · have hn : (s.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
    simp only [F,he,reduceDIte]
    rw [← Equiv.sum_comp (finCongr hn) (fun j => if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0)]
    apply sum_le_sum
    intro j _
    by_cases ho : (s.initialPlacedPack hh).occupies t ⟨e,j⟩
    · have ht := ho.2.2
      change productTileName d (if hh' : s.active e then _ else _) = t at ht
      simp only [he,reduceDIte] at ht
      have haddr : s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t := ht
      change (if (s.initialPlacedPack hh).occupies t ⟨e,j⟩ then (p.layout.width e : ℝ) else 0) ≤
        (if s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t then (p.layout.width e : ℝ) else 0)
      simp only [ho,haddr,ite_true,le_refl]
    · simp [ho]
      split_ifs <;> positivity
  · simp only [F,he]
    have hn (j : Fin ((s.routes h).interior e + 1)) : ¬(s.initialPlacedPack hh).occupies t ⟨e,j⟩ :=
      fun hh' => he hh'.1
    simp [hn]

/-- Actual input coordinates for the recurrence. The input tensor is exactly the
site pack tensor. The initial concentration omits any geometrically coincident edge. -/
theorem initial_placed_bounds (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hw : 0 < weight)
    (hM : s.potential weight ≤ M) :
    (s.initialPlacedPack hh).pack.tensor = p.tensor ∧ (s.initialPlacedPack hh).length ≤ M*L ∧
    (s.initialPlacedPack hh).concentration ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hlen,hx⟩ := s.initial_for_recurrence hh hL hw hM
  refine ⟨s.tensor_subdivided h,hlen,le_trans ?_ hx⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (s.pop_le hh t) 2)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInputGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Site locations of the real starting network are in the fixed relative site alphabet. -/
theorem initial_site_catalog (s : SiteRoutes p I d L) (hh : 0 < h) (v : (s.initialPlacedPack hh).pack.layout.Site) :
    relative d ((s.initialPlacedPack hh).site v) ∈ startingSites I L h := by
  classical
  rcases v with v | ⟨e,j⟩
  · change relative d (productProjection _ (translatePoint _ (productOrigin I))) ∈ _
    rw [relative_projection,normalize_translate]
    exact mem_insert_self _ _
  · by_cases he : s.active e
    · change relative d (s.physical h (.inr ⟨e,j⟩)) ∈ _
      rw [s.physical_equality he,relative_projection,normalize_translate]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · have hj := j.isLt
      simp [routes,he] at hj

/-- One cutoff works for all depths, all inputs and all active subdivided cables. Each
entry identifies its two true endpoints and its true selected midpoint by a single
common tile translation, and realizes the exact catalog length. -/
theorem initial_framed_catalog (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ l, ∀ d, l ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
      let initial := s.initialPlacedPack hh
      ∀ e : initial.pack.layout.Edge, initial.charged e = true →
      ∃ (t : Hop I L h) (a : I → gamma 1),
        productProjection (d+1) (translatePoint a (hopType hh t).ends.1) = initial.site (initial.pack.layout.src e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).ends.2) = initial.site (initial.pack.layout.dst e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).center) = initial.midpoint e ∧
        dist (initial.site (initial.pack.layout.src e)) (initial.site (initial.pack.layout.dst e)) =
          2*(hopType hh t).radius ∧ 2*(hopType hh t).radius ≤ h := by
  obtain ⟨l,hl⟩ := eventually_hop_length (I := I) (L := L) hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s initial e he
  rcases e with ⟨c,j⟩
  change s.active c = true at he
  let t : Hop I L h := (s.step c he,⟨j.val,s.hop_index he j⟩)
  let a := s.origin (p.layout.src c)
  have ha := s.physical_source he j
  have hb := s.physical_target he j
  have hleft : (hopType hh t).ends.1 = hopPosition t 0 := (framedHop hh t).first
  have hright : (hopType hh t).ends.2 = hopPosition t 1 := (framedHop hh t).last
  refine ⟨t,a,?_,?_,?_,?_,?_⟩
  · rw [hleft]; exact ha.symm
  · rw [hright]; exact hb.symm
  · change _ = if he' : s.active c then _ else _
    simp only [he,reduceDIte]
    rfl
  · change dist (s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩))
      (s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)) = 2*(hopType hh t).radius
    rw [ha,hb]
    exact (hl (d+1) hd a t).trans (by change _ = 2*(hopLength h t.1/2); ring)
  · change 2*(hopLength h t.1/2) ≤ h
    linarith [(hopLength_bounds hh t.1).2]

private theorem center_to_first (t : SegmentType I) : dist t.center t.ends.1 = t.radius := by
  have zero : productLine t.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (t.direction i)) (0 * ‖t.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc := (congrArg (shiftTo t.center) zero).trans (shiftTo_chart_zero _)
  calc
    _ = dist (shiftTo t.center (productLine t.direction 0))
        (shiftTo t.center (productLine t.direction (-t.radius))) := congrArg (fun x => dist x _) hc.symm
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,zero_sub,neg_neg,abs_of_pos t.positive,t.unit,mul_one]

/-- The physical input of the prepared epoch satisfies its full three-part catalog predicate
at every sufficiently deep level, uniformly in the starting site pack. -/
theorem initial_placedAt (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ floor, ∀ d, floor ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
        PlacedAt (startingSites I L h) h (s.initialPlacedPack hh) := by
  obtain ⟨l,hl⟩ := initial_framed_catalog (L := L) I hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s
  refine ⟨s.initial_site_catalog hh,?_,?_⟩
  · intro e he
    obtain ⟨t,_,_,_,_,hdist,hlen⟩ := hl d hd s e he
    exact hdist.le.trans (hlen.trans (by linarith))
  · intro e he
    obtain ⟨t,a,hs,_,hm,hdist,_⟩ := hl d hd s e (((s.initialPlacedPack hh).active_iff _).mp he).1
    rw [hdist,← hm,← hs]
    apply (productProjection_dist_le _ _ _).trans
    rw [(translatePoint_isometry a).dist_eq,center_to_first]
    linarith

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

set_option maxHeartbeats 1200000 in
/-- All histogram successors together equal the original disjoint input tensor.
The first equality is a permutation of input wires and the second is the
sewn crossing identity for the publicly ordered allocator. -/
theorem tensor_sum (x : Ports (fun z : Fin k × P => bits z.2)) :
    (raw child).tensor x = ∑ q : s.Index e, (s.result e q).pack.tensor x := by
  apply (Names.value_denseLayout (raw child).layout s.slot (raw child).table x).symm.trans
  apply (exact_sum e s.input s.label s.perm s.orient (0,false) x).trans
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ (s.Index e)) (Subsingleton.elim _ _)

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Shortening.Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The saved state retains the physical successor tensor pointwise. -/
theorem tensor (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    ∀ x, (view (i.val+1) (F.advance i c q)).pack.tensor x = ((F.stage i c).result e q).pack.tensor x :=
  (F.sound i c q).1

/-- The saved state retains the physical successor's charged length. -/
theorem length (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).length = ((F.stage i c).result e q).length :=
  (F.sound i c q).2.1

/-- The saved state retains the physical successor's midpoint concentration. -/
theorem concentration (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).concentration = ((F.stage i c).result e q).concentration :=
  (F.sound i c q).2.2

/-- The step identity and the actual storage adapter prove the adaptive tensor invariant. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro j hj c x
  let i : Fin b := ⟨j,hj⟩
  apply ((F.stage i c).tensor_sum e x).trans
  exact Finset.sum_congr (congrArg (@Finset.univ ((F.stage i c).Index e)) (Subsingleton.elim _ _))
    fun q _ => (F.tensor i c q x).symm

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseMeasurements
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Packing Shortening CombiningStep Epoch SeedIntervals Finset
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

variable (s : Stage m B d' child) (r : PlacedStep m B d' child)

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Transport only the input measurements. The fit for the actual dense
allocation is supplied by its independently rebuilt canonical placement. -/
theorem measurements_dense {hk : 0 < k} {h ν u v : ℝ}
    (M : PlacedStep.Measurements r hk h ν u v) (hbin : s.bin = r.bin) (hperm : s.perm = r.perm)
    (hold : s.placed.old = r.placed.old) (hchart : s.placed.chart = r.placed.chart)
    (hproject : s.placed.project = r.placed.project) (fit : s.placed.fits s.input s.label s.perm s.orient h ν) :
    Nonempty (Measurements s hk h ν u v) := by
  let ep := Names.denseSlot (raw child).layout s.slot
  let moved : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' :=
    ⟨raw child,r.placed.old,fun c => (r.bin c).isSome,M.oldMid⟩
  have len : s.placed.input s.input s.label s.perm = r.placed.input (raw child) r.bin r.perm := by
    unfold Placement.input
    rw [hold]
    change chargedLength (DirectoryCircuit.densePack (raw child) s.slot).layout r.placed.old
      (fun c => (s.bin (ep.symm c)).isSome) = _
    rw [hbin]
    exact moved.dense_length s.slot
  have src (x : (raw child).layout.Edge) : s.input.layout.src (ep x) = (raw child).layout.src x :=
    Names.src_slot _ _ _ x
  have dst (x : (raw child).layout.Edge) : s.input.layout.dst (ep x) = (raw child).layout.dst x :=
    Names.dst_slot _ _ _ x
  refine ⟨{
    mean := M.mean
    oldMid := M.oldMid ∘ ep.symm
    addr := M.addr ∘ ep.symm
    keeps := len.trans (r.input_length M.keeps)
    fits := fit
    midpoint := ?_
    center := ?_
    half := ?_
    norm := ?_
    deviation := ?_ }⟩
  · intro c a hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    have htag : r.bin x = some a := by
      change s.bin (ep.symm (ep x)) = some a at hc
      simpa only [Equiv.symm_apply_apply,hbin] using hc
    change M.addr (ep.symm (ep x)) = a ∧ a.1 = productTileName d' (M.oldMid (ep.symm (ep x))) ∧
      dist (M.oldMid (ep.symm (ep x))) (s.placed.old (s.input.layout.src (ep x))) ≤
        dist (s.placed.old (s.input.layout.src (ep x))) (s.placed.old (s.input.layout.dst (ep x)))/2
    rw [ep.symm_apply_apply,src,dst,hold]
    exact M.midpoint x a htag
  · simpa only [hperm,hproject,hchart] using M.center
  · simpa only [len,hperm,hchart] using M.half
  · simpa only [len] using M.norm
  · change Real.sqrt _ * Real.sqrt (binEnergy fun a =>
      count (Names.denseLayout (raw child).layout s.slot) (CutCircuit.denseBin _ s.slot s.bin) a / k - M.mean a) ≤ _
    simp only [CutCircuit.dense_count,hbin]
    exact M.deviation

/-- Both physical rows, with a single coefficient per prepared bin and motion
catalog, valid for every chosen stable row order and attained histogram. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B] (u v : ℝ), 0 ≤ u → 0 ≤ v →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k d d' : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child), Measurements s hk h ν u v →
      ∀ V : ℝ, (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V → ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := PlacedStep.childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2)*W + C*(Real.sqrt k)⁻¹*X + C*V ∧
      (s.result e q).concentration / k ≤ C*(W+(Real.sqrt k)⁻¹*X) := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro k d d' hk P bits child s M V hv q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ PlacedStep.childMaximum child hk := by
    unfold PlacedStep.childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk s.input s.label s.perm s.orient s.placed M.fits M.oldMid M.addr M.midpoint M.center
    M.mean _ V hX hv M.half M.norm M.deviation q
  rw [M.keeps] at h
  exact h

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Filter Topology Shortening Adaptive PlacedStep
open scoped Classical

universe u

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Each measured sorted child tuple and its actual saved histogram satisfy
the stage inequalities on the same node used in the tensor expansion. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.stage i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.stage i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.stage i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := Stage.measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.stage i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseCatalog
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Framed Packing PackMotions CombiningStep
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d k n : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (s : Stage m B.Bin d child)
    (ω : Fin k → Hecke.PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- Each output profile in the publicly ordered interval allocation has all
its relative sites in the same finite successor catalog and all its charged
cables within the common cap. The tracked output center is its true quotient
midpoint on this very sewn network. -/
theorem dense_result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : s.placed.fits s.input s.label s.perm s.orient h ν) (q : s.Index e) :
    Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
  have sites := Catalog.actual_sites e s.input s.label s.perm s.orient d pat S s.placed q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : s.input.layout.Edge) (hc : (s.label c).isSome = true) :
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c)) ≤ 2*h := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hc
    rw [s.placed.bin_length c a ha]
    exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  have bound := preserved_wire_cap e s.input s.label s.perm s.orient s.placed hν fits short q
  refine ⟨sites,bound,?_⟩
  intro c _
  let out := s.result e q
  exact (surfaceMidpoint_dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c))).1.le

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {d D : ℕ} {P R : Type*} {bits : P → ℕ} {p : Pack D P bits R}

private theorem sum_wires {E A : Type*} [Fintype E] [AddCommMonoid A] (ch : E → Bool) (f : E → A) :
    (∑ e : {e // ch e = true}, f e.val) = ∑ e, if ch e then f e else 0 := by
  classical
  let F (e : E) := if ch e then f e else 0
  have hy : (∑ e : {e // ch e = true}, F e.val) = ∑ e : {e // ch e = true}, f e.val :=
    sum_congr rfl (fun e _ => by simp [F,e.property])
  have hn : (∑ e : {e // ¬ch e = true}, F e.val) = 0 := sum_eq_zero (fun e _ => by simp [F,e.property])
  change _ = ∑ e, F e
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => ch e = true) F,hy,hn,add_zero]

/-- Actual weighted length is a sum over the physically charged cable subtype. -/
theorem length_as_sum {l : ℕ} (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :
    (∑ e : Wires p ch, (p.layout.width e.val : ℝ)*dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))) =
      chargedLength p.layout pos ch := sum_wires ch (fun e => (p.layout.width e : ℝ)*dist (pos (p.layout.src e)) (pos (p.layout.dst e)))

/-- Changing a rounded endpoint is exactly changing its tile address. -/
theorem failure_address (x y : SurfaceHost I (d+1)) :
    coordinateRoundingFailure d (fun k => x k) (fun k => y k) =
    if productAddress d x = productAddress d y then 0 else 1 := by
  classical
  unfold coordinateRoundingFailure
  congr 1
  apply propext
  constructor
  · intro h
    funext k
    have hk := congrArg (surfaceAddress d) (congrFun h k)
    simpa only [productAddress,surfaceAddress_roundedSite] using hk
  · intro h
    funext k
    exact congrArg (deckSite d) (congrFun h k)

variable {L : ℝ}

/-- The returned width and histogram are exactly those of the rounded site realization.
This also counts the source and destination separately for a directed cable. -/
theorem final_wire_identities (pos : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool)
    (s : SiteRoutes p I d L)
    (hs : ∀ v, reduceMove d (s.origin v) = productAddress d (pos v))
    (hc : ∀ e, s.active e ↔ ch e ∧ productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e))) :
    let keep (e : Wires p ch) := (p.layout.width e.val : ℝ)*coordinateRoundingFailure d
      (fun k => pos (p.layout.src e.val) k) (fun k => pos (p.layout.dst e.val) k)
    let ends (b : Wires p ch × Bool) (k : I) := surfaceAddress d
      (roundedSite d (pos (endAt p.layout b.1.val b.2) k))
    s.nonlocalWidth = ∑ e, keep e ∧ s.incidence = tileMass ends (fun b => keep b.1) := by
  classical
  let a (v : p.layout.Site) := productAddress d (pos v)
  let f (e : p.layout.Edge) := (p.layout.width e : ℝ) * coordinateRoundingFailure d
    (fun k => pos (p.layout.src e) k) (fun k => pos (p.layout.dst e) k)
  have hf (e : p.layout.Edge) : (if s.active e then (p.layout.width e : ℝ) else 0) =
      if ch e then f e else 0 := by
    dsimp [f]; rw [failure_address]
    split_ifs <;> simp_all
  constructor
  · change (∑ e, if s.active e then (p.layout.width e : ℝ) else 0) = ∑ e : Wires p ch, f e.val
    rw [sum_wires]; exact sum_congr rfl (fun e _ => hf e)
  · funext t
    simp only [SiteRoutes.incidence, SiteRoutes.sourceAddress, hs, tileMass, surfaceAddress_roundedSite,
      Fintype.sum_prod_type, Fintype.sum_bool, endAt, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
    have H (site : p.layout.Edge → p.layout.Site) :
        (∑ e : s.Active, if a (site e.val) = t then (p.layout.width e.val : ℝ) else 0) =
          ∑ e : Wires p ch, if a (site e.val) = t then f e.val else 0 := by
      rw [sum_wires s.active (fun e => if a (site e) = t then (p.layout.width e : ℝ) else 0),
        sum_wires ch (fun e => if a (site e) = t then f e else 0)]
      apply sum_congr rfl
      intro e _
      by_cases h : a (site e) = t
      · simpa only [h,ite_true] using hf e
      · simp [h]
    rw [add_comm]
    exact congrArg₂ (· + ·) (H p.layout.dst) (H p.layout.src)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

/-- The final physical site realization. Its type pins the underlying tensor to the given
input segment pack. The level loss and all concentration and record factors are uniform
over cover depth and network size. -/
theorem final_site_rounding :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
    ∃ (σ : I → Fin m) (s : SiteRoutes p I (d+1) L),
      let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
      (∀ v k, s.site v k = roundedSite (d+1) (moved v k)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved (p.layout.src e)) ≠
        productAddress (d+1) (moved (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  classical
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨N,select⟩ := hn (I := I) (max h 0)
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  refine ⟨a,m,N,H,u,hu,?_⟩
  intro d D P R _ bits p pos ch tag he
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hne (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨σ,hwidth,hinc⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hne
  let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved (p.layout.src e)) (moved (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,hsites⟩ := hroutes p moved ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities moved ch s hs hc
  refine ⟨σ,s,hsites,hc,?_,?_,?_⟩
  · rw [hb,← length_as_sum pos ch]
    simpa [← he,w,ends,endAt,moved,productMotion] using hwidth
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    convert! hinc using 1
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    convert! hz using 2

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochPlacedVariance
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Finset Hecke PackMotions
open scoped Classical BorderVNP.Epoch.Cube

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I]

/-- The tile norm over exactly the active edge subtype is the physical pack
concentration, for any Boolean implementation of its positive charge mask. -/
theorem PlacedPack.active_midpoint_concentration {d : ℕ} (p : PlacedPack D P bits K I d)
    (active : p.pack.layout.Edge → Bool)
    (ha : ∀ c, active c = true ↔ p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c)) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // active c = true} =>
      fun i => addressAt (d+1) (by omega) (p.midpoint c.val i)) (fun c => (p.pack.layout.width c.val : ℝ))) =
    p.concentration := by
  classical
  have he (t : I → Deck (d+1)) :
      (∑ c : {c : p.pack.layout.Edge // active c = true},
        if productTileName d (p.midpoint c.val) = t then (p.pack.layout.width c.val : ℝ) else 0) =
      (testedWidth p.pack.layout.width (p.occupies t) : ℝ) := by
    let f (c : p.pack.layout.Edge) := if p.occupies t c then (p.pack.layout.width c : ℝ) else 0
    change _ = ((∑ c, if p.occupies t c then p.pack.layout.width c else 0 : ℕ) : ℝ)
    push_cast
    change _ = ∑ c, f c
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c => active c = true) f]
    have hz : (∑ c : {c : p.pack.layout.Edge // ¬ active c = true}, f c.val) = 0 := by
      apply sum_eq_zero
      intro c _
      exact ite_eq_right (fun h => c.property ((ha c.val).mpr ⟨h.1,h.2.1⟩))
    rw [hz,add_zero]
    apply sum_congr rfl
    intro c _
    have hc := (ha c.val).mp c.property
    simp [f,PlacedPack.occupies,hc.1,hc.2]
  unfold tileConcentration PlacedPack.concentration CombiningStep.tileNorm
  congr 2
  apply congrArg binEnergy
  funext t
  exact he t

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)

/-- The catalog midpoint is within the half-length of the first actual
endpoint after quotient projection, independently of any choice of geodesic. -/
theorem Labels.midpoint_src_le {d : ℕ} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)
    (L : Labels B input active sites) (w : Active input active) :
    dist (labelMidpoint (d := d) B input active L.kind L.lift w)
      (sites w.1 ((input w.1).layout.src w.2.val)) ≤ (L.kind w).val.radius := by
  let s := (L.kind w).val
  have zero : productLine s.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (s.direction i)) (0 * ‖s.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc : shiftTo s.center (productLine s.direction 0) = s.center := (congrArg (shiftTo s.center) zero).trans (shiftTo_chart_zero _)
  have hd : dist s.center s.ends.1 = s.radius := by
    change dist s.center (shiftTo s.center (productLine s.direction (-s.radius))) = _
    calc
      _ = dist (shiftTo s.center (productLine s.direction 0)) (shiftTo s.center (productLine s.direction (-s.radius))) :=
        congrArg (fun z => dist z _) hc.symm
      _ = _ := by rw [(shiftTo_isometry _).dist_eq, dist_productLine, zero_sub,neg_neg,abs_of_pos s.positive,s.unit,mul_one]
  rw [←L.src w]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans hd)

private theorem square_refined_bound {T A : Type*} [Fintype T] [Fintype A]
    (f : A → ℝ) (g : T → ℝ) (v : ℝ) (hr : binEnergy f ≤ binEnergy g) (hg : tileConcentration g ≤ v) :
    (Fintype.card T : ℝ) * binEnergy f ≤ v^2 := by
  have h : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f) ≤ v :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)).trans hg
  have hf : 0 ≤ binEnergy f := sum_nonneg fun _ _ => sq_nonneg _
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hf] at hs

set_option maxHeartbeats 1200000 in
/-- The exact single-pack radius bound in the motion selection uses the
concentration of any actual stored midpoints of the child. Its constant
precedes the cover level, the pack family, the labels and all samples. -/
theorem tracked_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2+2*n))
      (L : Labels B input active sites)
      (tracked : Active input active → SurfaceHost (Cube D) (d+2+2*n)),
      (∀ w : Active input active, dist (tracked w) (sites w.1 ((input w.1).layout.src w.2.val)) ≤
        dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) *
        binEnergy (fun a => (SeedIntervals.count (input i).layout (B.tag (d := d+2) (n := n) input active L.kind L.lift i s) a : ℝ)) ≤
      ((N:ℝ) * tileConcentration (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
        fun k => addressAt (d+2+2*n) (by omega) (tracked ⟨i,x⟩ k)) (fun x => ((input i).layout.width x.val : ℝ))))^2 := by
  classical
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := Cube D) (2*h) n
  refine ⟨N,?_⟩
  intro d copies P bits K input active sites L tracked ht i s
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active L.kind L.lift ⟨i,x⟩
  let weight (x : E) := ((input i).layout.width x.val : ℝ)
  let measure (x : E) := tracked ⟨i,x⟩
  have hd (x : E) : dist (measure x) (mid x) ≤ 2*h := by
    let w : Active input active := ⟨i,x⟩
    have hm := L.midpoint_src_le B input active sites w
    have hs := ht w
    rw [L.length w] at hs
    have hl := B.short (L.kind w).val (L.kind w).property
    have tr := dist_triangle (tracked w) (sites i ((input i).layout.src x.val)) (mid x)
    rw [dist_comm (sites i ((input i).layout.src x.val)) (mid x)] at tr
    linarith only [hm,hs,hl,tr]
  have HL := hN d s measure mid weight (fun _ => Nat.cast_nonneg _) hd
  have HR := tag_refines_midpoints (d := d) (n := n) B input active L.kind L.lift i s
  let tag := B.tag (d := d+2) (n := n) input active L.kind L.lift i s
  let mass := tileMass (fun x : E => productTileName (d+1) (sampleMove s (mid x))) weight
  exact square_refined_bound (fun a => (SeedIntervals.count (input i).layout tag a : ℝ)) mass _ HR HL

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundPlacedFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round CombiningStep Finset
open scoped Classical

variable {D d : ℕ} {I : Type} [Fintype I] {P : Type} {R : Type*} {bits : P → ℕ} (p : PlacedPack D P bits R I d)

/-- Geometrically coincident edges have zero weighted length. -/
theorem positive_length : chargedLength p.pack.layout p.site p.active = p.length := by
  unfold chargedLength length
  apply sum_congr rfl
  intro e _
  by_cases h : p.site (p.pack.layout.src e) = p.site (p.pack.layout.dst e)
  · simp [active,h]
  · simp [active,h]

/-- The output charge mask and exact quotient midpoints identify the recurrence's X with the
tile concentration on which the final rounding estimate acts. -/
theorem final_coordinates {l : ℕ} (η : d+1 = l) (hc : p.canonical) :
    chargedLength p.pack.layout (levelCast η ∘ p.site) p.active = p.length ∧
    tileConcentration (midpointMass (by omega) (levelCast η ∘ p.site) p.active) = p.concentration := by
  subst l
  refine ⟨p.positive_length,?_⟩
  have h := p.active_midpoint_concentration p.active p.active_iff
  have hm (e : Wires p.pack p.active) : p.midpoint e.val =
      surfaceMidpoint (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) := hc e.val
  simp_rw [hm] at h
  convert! h using 1

end Shortening.PlacedPack

namespace Shortening.PlacedStep

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch
variable {D m k d d' : ℕ} {I : Type} [Fintype I] [NeZero D] {P B : Type} [Fintype B] {bits : P → ℕ} {K : Type*} [Field K]
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m)

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochChoosePlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Crossing Epoch Framed Hecke PackMotions Packing
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Transporting a chosen source midpoint to an equal level leaves the
measured tile concentration equal to that of the original placed pack. -/
theorem cast_active_midpoint_concentration {d l : ℕ} (hl : d+1 = l) (hlpos : 0 < l)
    {P : Type} {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K (Cube D) d) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // p.active c = true} =>
      fun k => addressAt l hlpos (levelCast hl (p.midpoint c.val) k)) (fun c => (p.pack.layout.width c.val : ℝ))) =
      p.concentration := by
  subst l
  exact p.active_midpoint_concentration p.active p.active_iff

/-- The variance radius used to choose independent whole-pack motions is a
uniform constant times the actual stored midpoint norm of each child. -/
theorem child_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) * binEnergy (fun a =>
        (SeedIntervals.count (child i).pack.layout
          (B.tag (d := d+2) (n := n) (fun j => (child j).pack) (fun j => (child j).active) L.kind L.lift i s) a : ℝ)) ≤
        ((N:ℝ)*(child i).concentration)^2 := by
  obtain ⟨N,H⟩ := B.tracked_sample_energy n
  refine ⟨N,?_⟩
  intro d copies P bits K child L hm i s
  let input := fun i => (child i).pack
  let act := fun i => (child i).active
  let eq := Nat.add_right_comm (d+1) (2*n) 1
  let tracked (w : Active input act) := levelCast eq ((child w.1).midpoint w.2.val)
  have ht (w : Active input act) : dist (tracked w) (childSites (d := d+1) (n := n) child w.1
      ((input w.1).layout.src w.2.val)) ≤
      dist (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.src w.2.val))
      (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.dst w.2.val))/2 := by
    simpa only [tracked,childSites,levelCast_dist] using hm w.1 w.2.val w.2.property
  have HB := H d input act (childSites (d := d+1) (n := n) child) L tracked ht i s
  exact HB.trans_eq (congrArg (fun z : ℝ => ((N:ℝ)*z)^2)
    (cast_active_midpoint_concentration eq (by omega) (child i)))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenMeasuredRound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter Set
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {K : Type*}

/-- A physical certificate for any particular labeled sample satisfying (6.2).
This form accepts the labels and the motion choices of the public reconstruction. -/
theorem eventually_measured_samples {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ l, ∀ {k m : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites)
        (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (v : ℝ),
        Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
          SeedIntervals.count (parallelPacks input).layout (jointBin input (B.tag input active L.kind L.lift) ω) a / k -
          binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n) a) ≤
          v * PlacedStep.childMaximum child hk / Real.sqrt k →
        ∃ (g : Placement (m := m) (parallelPacks input)
          (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart)
          (Cube D) (SurfaceHost (Cube D) (d+1))),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        Nonempty (PlacedStep.Measurements (B.placedStep child L ω g) hk h ν u v) := by
  obtain ⟨δ,hδ,hmin⟩ := B.exists_minLength
  obtain ⟨l₀,hsample⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  filter_upwards [B.eventually_fitted (K := K) hh hη] with n fitted
  obtain ⟨l₁,fit⟩ := fitted
  refine ⟨max l₀ l₁,δ⁻¹,(inv_pos.mpr hδ).le,?_⟩
  intro d hd k m hk P bits child input active sites L ω v dev
  obtain ⟨g,hold,hchart,hproject,hfits,half⟩ :=
    fit d (by omega) (m := m) input active sites L ω
  let step := B.placedStep child L ω g
  obtain ⟨oldMid,addr,midpoint,center⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  have hlen (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [← L.src w,← L.dst w]
    exact hsample (d+1) (by omega) n _ _ _
      (mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
  have norm := B.tag_mean_norm input active L.kind L.lift hδ hmin sites ω hlen
  let mean := binMean input (B.tag (d := d+1) (n := n) input active L.kind L.lift) (sampleProb (d+1) n)
  have hi : g.input (parallelPacks input) step.bin step.perm =
      chargedLength (parallelPacks input).layout (movedOld input ω sites) (fun c => (step.bin c).isSome) :=
    congrArg (fun z => chargedLength (parallelPacks input).layout z (fun c => (step.bin c).isSome)) hold
  refine ⟨g,hold,hchart,hproject,⟨{
    mean := mean
    oldMid := oldMid
    addr := addr
    keeps := B.keeps_length child L ω g hchart
    fits := hfits
    midpoint := midpoint
    center := center
    half := half
    norm := ?_
    deviation := dev
  }⟩⟩
  exact norm.trans_eq (congrArg (fun z : ℝ => δ⁻¹*(z/k)) hi.symm)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackConcentration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate PackedDeckEnergy

private theorem sum_updates {K : ℕ} (A : ℕ → ℕ) (f : Fin K → ℕ) (hz : A 0 = 0)
    (hs : ∀ i : Fin K, A (i.val+1) = A i.val + f i) : A K = ∑ i, f i := by
  let term t := if ht : t < K then f ⟨t,ht⟩ else 0
  have go (t : ℕ) (ht : t ≤ K) : A t = ∑ r ∈ Finset.range t, term r := by
    induction t with
    | zero => simp [hz]
    | succ t ih =>
      have h := hs ⟨t,ht⟩
      simpa [Finset.sum_range_succ,← ih (by omega),term,show t < K from ht] using h
  rw [go K le_rfl,← Fin.sum_univ_eq_sum_range term]
  exact Finset.sum_congr rfl fun i _ => by simp [term,i.isLt]

/-- Eq. (6.2) for the selected motions on the output wires of the actual
near-linear pack sequence. The circuit has fixed gate constants and a
fixed probability denominator across levels and count widths. -/
theorem packConcentration_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 0 < K → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B q l m w K) (PackTracePins B q l m w K),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        ∀ (z : PackTables B q l m w K → Bool) (H : ℕ),
          (∀ i j b g, tableCount z i j b g ≤ H) →
          packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w →
          ∃ (choice : Fin K → Fin m) (deck : Fin K → Fin q → Deck l),
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              ∑ i, tableCount z i (choice i) b (deck i*g)) ∧
            (∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z K b =
              ParseBatchSort.value (fun s => f.eval z (.inl (.inr (b,s))))) ∧
            ∀ radius : ℝ, 0 ≤ radius →
              (∀ i j, (Fintype.card (Fin q → Deck l) : ℝ) *
                Epoch.binEnergy (fun a : (Fin q → Deck l) × B => (tableCount z i j a.2 a.1 : ℝ)) ≤ radius^2) →
              Real.sqrt (Fintype.card (Fin q → Deck l)) * Real.sqrt (Epoch.binEnergy
                (fun a : (Fin q → Deck l) × B =>
                  (∑ i, moved (tableCount z) i (choice i,deck i) a)/K -
                  (∑ i, Epoch.motionMean (motionWeight (fun _ => prob)) (moved (tableCount z)) i a)/K)) ≤
                radius / Real.sqrt K := by
  obtain ⟨P,D,p,hP,make⟩ := packSequence_frames B q m prob hn hs
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hK hl hw
  obtain ⟨step,f,hsize,verified,trace⟩ := make K l w hl hw
  refine ⟨f,hsize,?_⟩
  intro z H hc hcap
  choose choice deck state using allStates prob hn hs step verified z hc hcap
  have updates (i : Fin K) (b : B) (g : Fin q → Deck l) : bankAt step z (i.val+1) b g =
      bankAt step z i.val b g + tableCount z i (choice i) b (deck i*g) :=
    ((nextBank_eq step z i).1 b g).trans ((state i).accumulated b g)
  have hstart (b : B) (g : Fin q → Deck l) : (bankAt step z 0 b g : ℚ) = baseAt prob z 0 b := by
    simp [baseAt]
  have picked (i : Fin K) : CoverDeck.increment
      (fun b g => (bankAt step z i.val b g : ℚ) - baseAt prob z i.val b)
      (fun b g => (tableCount z i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean prob (tableCount z i) b 1)
      (deck i) ≤ ∑ j, prob j * uniformScore (bankAt step z i.val) (tableCount z i j) (baseAt prob z i.val)
        (fun b => PackedDeckMean.mean prob (tableCount z i) b 1) := (state i).selected.increment_le
  have hT := (runBankBounds prob hn hs step verified z hc hcap K le_rfl).2
  refine ⟨choice,deck,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [trace z]
    exact (state i).selected.flags j
  · intro i b
    rw [trace z]
    exact (state i).selected.key b
  · intro b g
    rw [trace z]
    exact sum_updates (fun t => bankAt step z t b g) _ (bankAt_zero step z b g) (fun i => updates i b g)
  · intro b
    rw [trace z]
    exact hT b
  · intro radius hr hbound
    have h := run_concentrated hK hr (fun _ => prob) (fun _ => hn) (fun _ => hs) (tableCount z)
      (bankAt step z) (baseAt prob z) choice deck hstart updates (baseAt_succ prob z) picked
      (fun i j => by simpa only [energy_cast_counts] using hbound i j)
    rw [normalized_array (fun _ => prob) (tableCount z) (bankAt step z) (baseAt prob z) choice deck
      hstart updates (baseAt_succ prob z)] at h
    exact h

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledSampleChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

private theorem named_energy {l : ℕ} (F : (Cube D → Deck l) × B.Bin → ℝ) :
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => F (a.1 ∘ enum.symm,a.2)) = binEnergy F :=
  Equiv.sum_comp ((enum.arrowCongr (Equiv.refl (Deck l))).prodCongr (Equiv.refl B.Bin)) (fun a => (F a)^2)

include enum in
private theorem card_names (l : ℕ) :
    Fintype.card (Fin q → Deck l) = Fintype.card (Cube D → Deck l) :=
  Fintype.card_congr (enum.arrowCongr (Equiv.refl (Deck l)))

/-- Normalized deviation at the physical names equals the deviation at the
canonical bit-key names, for the same choices and the true pack sample law. -/
theorem sampled_deviation_eq {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l) :
    let C := B.deckCounts input active kind lift enum index
    let tags := B.tag (d := l) (n := n) input active kind lift
    let ω := fun i => deckSample enum index (choice i,deck i)
    binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
      binMean input tags (sampleProb l n) a) =
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => (∑ i, moved C i (choice i,deck i) a)/copies -
      (∑ i, motionMean (motionWeight (fun _ => indexedProbability index)) (moved C) i a)/copies) := by
  dsimp only
  rw [← named_energy B enum]
  apply congrArg binEnergy
  funext a
  rw [B.joint_deck_count input active kind lift enum index choice deck a.1 a.2,
    B.deck_binMean input active kind lift enum index a.1 a.2,Nat.cast_sum]
  rfl

/-- A fixed circuit family reads the actual unshifted candidate histograms
and selects forward geometric samples. Its choices achieve (6.2) for the
joint physical bins, at the same level-independent gate constants as the
deck computation. -/
theorem compiledSample_frames :
    ∃ P Dg p : ℕ, 0 < P ∧ ∀ copies l w : ℕ, 0 < copies → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q l m w copies) (PackTracePins B.Bin q l m w copies),
        f.size ≤ 1+copies*(Fintype.card (Cube D → Deck l)*Dg*(l+w+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool) (kind : Active input active → B.types)
          (lift : Active input active → Cube D → gamma 1) (z : PackTables B.Bin q l m w copies → Bool)
          (H : ℕ), tableCount z = B.deckCounts input active kind lift enum index →
          (∀ i j b g, B.deckCounts (d := l) input active kind lift enum index i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck l)) P copies H ≤ w →
          ∃ (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l),
            let tags := B.tag (d := l) (n := n) input active kind lift
            let ω := fun i => deckSample enum index (choice i,deck i)
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
            ∀ R : ℝ, 0 ≤ R →
              (∀ i j, (Fintype.card (Cube D → Deck l) : ℝ) * binEnergy (fun a =>
                (SeedIntervals.count (input i).layout (tags i ((index j).1,(index j).2,1)) a : ℝ)) ≤ R^2) →
              Real.sqrt (Fintype.card (Cube D → Deck l)) * Real.sqrt (binEnergy fun a =>
                SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
                binMean input tags (sampleProb l n) a) ≤ R / Real.sqrt copies := by
  let prob := indexedProbability index
  have hp (j) : 0 ≤ prob j := (PackedDeckMean.motionProbability_pos _ _ (index j)).le
  have hs : ∑ j, prob j = 1 := by
    obtain ⟨den,weights,hd,hs,_,he,_⟩ := PackedDeckMean.quaternion_candidate_numerators index
    have each (j : Fin m) : prob j = (weights j : ℚ)/den := he j
    simp_rw [each]
    rw [← Finset.sum_div,← Nat.cast_sum,hs,div_self (Nat.cast_ne_zero.mpr hd.ne')]
  obtain ⟨P,Dg,p,hP,make⟩ := packConcentration_frames B.Bin q m prob hp hs
  refine ⟨P,Dg,p,hP,?_⟩
  intro copies l w hk hl hw
  obtain ⟨f,hf,hout⟩ := make copies l w hk hl hw
  have hcard := card_names enum l
  refine ⟨f,by rwa [← hcard],?_⟩
  intro Port bits K input active kind lift z H hz hcounts hwidth
  obtain ⟨choice,deck,flags,keys,counts,_,bound⟩ := hout z H (by rwa [hz]) (by rwa [hcard])
  refine ⟨choice,deck,flags,keys,?_,?_⟩
  · intro b g
    rw [B.joint_deck_count input active kind lift enum index choice deck]
    simpa [hz] using counts b g
  · intro R hr hR
    have cap (i : Fin copies) (j : Fin m) : (Fintype.card (Fin q → Deck l) : ℝ) *
        binEnergy (fun a : (Fin q → Deck l) × B.Bin => (tableCount z i j a.2 a.1 : ℝ)) ≤ R^2 := by
      rw [hz,hcard]
      have hh := hR i j
      rw [← named_energy B enum] at hh
      exact hh
    have hbound := bound R hr cap
    rw [hz,hcard] at hbound
    rw [B.sampled_deviation_eq enum index input active kind lift choice deck]
    exact hbound

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledChildChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions Framed
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1400000 in
/-- The physical samples chosen on the trace wires satisfy the exact
deviation hypothesis of the measured shortening step. Their radius constant
is chosen before the depth, fan-in, count width, and children. -/
theorem compiledChildSample_frames :
    ∃ N P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q (d+1) m w k) (PackTracePins B.Bin q (d+1) m w k),
        f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)),
          let input := fun i => (child i).pack
          let active := fun i => (child i).active
          ∀ (L : Labels B input active (childSites (d := d) (n := n) child)),
            (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
              dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
            ∀ (z : PackTables B.Bin q (d+1) m w k → Bool) (H : ℕ),
              tableCount z = B.deckCounts input active L.kind L.lift enum index →
              (∀ i j b g, B.deckCounts (d := d+1) input active L.kind L.lift enum index i j b g ≤ H) →
              packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
              ∃ (choice : Fin k → Fin m) (deck : Fin k → Fin q → Deck (d+1)),
                let tags := B.tag (d := d+1) (n := n) input active L.kind L.lift
                let ω := fun i => deckSample enum index (choice i,deck i)
                (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
                (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q (d+1) (deck i) b) ∧
                (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
                Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / k -
                  binMean input tags (sampleProb (d+1) n) a) ≤
                  (N : ℝ)*PlacedStep.childMaximum child hk / Real.sqrt k := by
  obtain ⟨N,energy⟩ := B.child_sample_energy n
  obtain ⟨P,C,e,hP,make⟩ := B.compiledSample_frames enum index
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨f,hf,choose⟩ := make k (d+2) w hk (by omega) hw
    refine ⟨f,hf,?_⟩
    intro Port bits K child input active L hm z H hz hcounts hwidth
    obtain ⟨j,deck,flags,keys,counts,dev⟩ := choose input active L.kind L.lift z H hz hcounts hwidth
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup'
      (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (Finset.mem_univ i)
    have hX₀ : 0 ≤ X := ((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)
    refine ⟨j,deck,flags,keys,counts,dev ((N : ℝ)*X) (mul_nonneg (Nat.cast_nonneg _) hX₀) ?_⟩
    intro i a
    exact (energy d child L hm i ((index a).1,(index a).2,1)).trans (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hX i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenRetainedLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Hecke Packing Finset
open scoped Classical BorderVNP.Epoch.Cube

/-- Exact per-tile count of a disjoint parallel union, for any tile test on
its sites. Old boxes, both cable ends, and all external intervals are counted
in their own constituent. -/
theorem parallel_localRecords {D k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    (input : Fin k → Pack D P bits K) (ex : Bool) (prior payload : ∀ i, (input i).layout.Site → ℕ)
    (test : ∀ i, (input i).layout.Site → Prop) :
    localRecords (parallelPacks input).layout ex (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
      (fun v => test v.1 v.2) = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (test i) := by
  let box (v : Σ i, (input i).layout.Site) := if test v.1 v.2 then boxCost ex (prior v.1 v.2) (payload v.1 v.2) else 0
  let src (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.src c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let dst (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.dst c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let port (x : Fin k × P) := if test x.1 ((input x.1).layout.attach x.2) then recordCost ex (bits x.2) else 0
  change (∑ v, box v) + (∑ c, src c) + (∑ c, dst c) + (∑ x, port x) = _
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [localRecords,testedWidth,sum_add_distrib]
  rfl

private theorem cast_local_cap {D l d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I] (p : PlacedPack D P bits K I d) (hl : d+1 = l) (hpos : 0 < l)
    (prior payload : p.pack.layout.Site → ℕ) (ex : Bool) (M : ℕ)
    (h : ∀ t, localRecords p.pack.layout ex prior payload (fun v => productTileName d (p.site v) = t) ≤ M) :
    ∀ t, localRecords p.pack.layout ex prior payload
      (fun v => (fun k => addressAt l hpos (levelCast hl (p.site v) k)) = t) ≤ M := by
  subst l; exact h

namespace PreparedBins

/-- Uniform per-tile cap after the selected motions of all children, before
splitting their cables. Both record modes use the very same physical motions,
with a linear factor in the number of children. -/
theorem moved_children_localRecords (D n : ℕ) :
    ∃ C : ℕ, ∀ d {k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
      (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (ex : Bool) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ t, localRecords (parallelPacks fun i => (child i).pack).layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (movedOld (fun i => (child i).pack) ω
          (childSites (d := d+1) (n := n) child) v) = t) ≤ C*k*M := by
  obtain ⟨C,hC⟩ := final_round_record_bounds n (Cube D)
  refine ⟨C,?_⟩
  intro d k P _ bits K child ω prior payload ex M hc t
  let input := fun i => (child i).pack
  let x := childSites (d := d+1) (n := n) child
  let out (i : Fin k) (v : (input i).layout.Site) := productTileName (d+1) (sampleMove (ω i) (x i v)) = t
  have bound (i : Fin k) : localRecords (input i).layout ex (prior i) (payload i) (out i) ≤ C*M := by
    let s := ω i
    let g (j : Cube D) := gammaSL 1 (s.2.2 j).out * wordMatrix s.2.1 j
    let hg : ∀ j, Clears (g j) n := sample_clears s
    let y (v : (input i).layout.Site) : SurfaceHost (Cube D) (d+2+2*n) := WithLp.toLp 2 (fun j => x i v (s.1 j))
    have hold (u) : localRecords (input i).layout ex (prior i) (payload i)
        (fun v => (fun j => addressAt (d+2+2*n) (by omega) (y v j)) = u) ≤ M := by
      let a (v : (input i).layout.Site) (j : Cube D) := addressAt (d+2+2*n) (by omega) (x i v j)
      have test : (fun v => (fun j => a v (s.1 j)) = u) = fun v => a v = u ∘ s.1.symm := by
        funext v; apply propext
        constructor
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1.symm j)
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1 j)
      change localRecords _ _ _ _ (fun v => (fun j => a v (s.1 j)) = u) ≤ M
      rw [test]
      exact cast_local_cap (child i) (Nat.add_right_comm (d+1) (2*n) 1) (by omega) _ _ _ _ (hc i) _
    have H := hC d g hg (input i).layout y (prior i) (payload i) ex M hold t
    simp only [surfaceAddress_roundedSite] at H
    exact H
  calc
    _ = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (out i) :=
      parallel_localRecords input ex prior payload out
    _ ≤ ∑ _i : Fin k, C*M := sum_le_sum fun i _ => bound i
    _ = _ := by simp [Nat.mul_left_comm,Nat.mul_assoc]

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

/-- Every physical input leaf is bounded by the maximum over this very tuple. -/
theorem leaf_le_maximum {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A) (cost : A → ℝ)
    (i : Fin (k^b)) : cost (flat i) ≤ maximumLeaf hk flat cost := le_sup' (fun j => cost (flat j)) (mem_univ i)

/-- A pointwise bound on the original leaf array holds at every nested leaf of the program. -/
theorem allLeaves_of_flat {k : ℕ} {A : Type*} (test : A → Prop) (b : ℕ) (flat : Fin (k^b) → A)
    (hf : ∀ i, test (flat i)) : allLeaves test b (leavesEquiv k A b flat) := by
  induction b with
  | zero => exact hf 0
  | succ n ih => exact fun i => ih (fun j => flat (copyIndex k n (i,j))) (fun j => hf _)

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Shortening.PlacedStep
open BorderVNP.Packing BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Cover Filter Topology Finset
open scoped Classical

universe u

attribute [local instance] portFintype

/-- The flat tensor of all actual routed inputs agrees with the flat tensor of
their initial geodesic equality subdivisions. -/
theorem input_tensor {I : Type} [Fintype I] {D k b l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]
    {L δ : ℝ} {hδ : 0 < δ} (state : Fin (k^b) → PlacedPack D P bits K I l)
    (sites : ∀ a, InitialSites (state a) L hδ)
    (x : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (sites i).pack)).tensor x =
      (parallelPacks (fun i => (state i).pack)).tensor x := by
  calc
    _ = ∏ i, (sites i).pack.tensor (fun p => x (i,p)) := Network.parallel_value _ _ x
    _ = ∏ i, (state i).pack.tensor (fun p => x (i,p)) := by
      apply prod_congr rfl
      intro i _
      have hs := congrArg (fun z : PlacedPack D P bits K I l => z.pack.tensor) (sites i).realizes
      exact congrFun (((sites i).routes.tensor_subdivided δ).symm.trans hs.symm) _
    _ = _ := (Network.parallel_value _ _ x).symm

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSiteProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

omit [NeZero D] [Field K] in
/-- The initial site potential is invariant under this relabeling of the integer depth. -/
theorem reindexRoutes_potential {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) (w : ℝ) :
    (reindexRoutes he routes).potential w = routes.potential w := by cases he; rfl

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseSiteHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

omit [NeZero D] [Field K] in
/-- Saving the output in its sparse public slots preserves the canonical midpoint convention. -/
theorem canonical_dense {d rows : ℕ} (p : PlacedPack D P bits K I d)
    (slot : p.pack.layout.Edge ↪ Fin rows) (hc : p.canonical) : (p.dense slot).canonical := by
  intro e
  obtain ⟨x,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective e
  rw [(p.dense_marks slot x).2,(p.dense_endpoints slot x).1,(p.dense_endpoints slot x).2]
  exact hc x

namespace Program

variable (F : Program (B := B) e view)

/-- All attained terminal layouts, flattened on the public free labels, preserve the full input tensor. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (x : Ports fun z : Fin (k^b) × P => bits z.2) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor x =
      ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x :=
  F.system.tensor_flatHistories _ F.exact b le_rfl flat x

/-- A positive-stage saved state obtained by reindexing the selected sorted output
has the canonical midpoint used in the final rounded-width theorem. -/
theorem saved_canonical
    (slots : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      Σ r : ℕ, ((F.stage j c).result e q).pack.layout.Edge ↪ Fin r)
    (store : ∀ j c q, view (j.val+1) (F.advance j c q) =
      ((F.stage j c).result e q).dense (slots j c q).2)
    (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e) :
    (view (j.val+1) (F.advance j c q)).canonical := by
  exact (congrArg PlacedPack.canonical (store j c q)).mpr (canonical_dense _ _ (fun _ => rfl))

/-- Every attained final history has its canonical geometric midpoint if the last
state was saved by reindexing its true sorted profile. -/
theorem terminal_canonical (hb : 0 < b)
    (store : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      (view (j.val+1) (F.advance j c q)).canonical)
    (flat : Fin (k^b) → A 0) (i : F.Hist flat) : (F.terminal flat i).canonical := by
  cases b with
  | zero => omega
  | succ j =>
    let z := (F.system.histories (j+1) le_rfl (leavesEquiv k (A 0) (j+1) flat)).term i
    exact store ⟨j,z.2.1.down⟩ (fun a => (F.system.layer j).state (z.1 a)) z.2.2

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTerminalLoads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Finset
open scoped Classical

/-- Every cleared motion on the finite product satisfies the endpoint load bound,
including when the retained weights are chosen by testing the moved addresses. -/
theorem all_motion_loads (I : Type) [Fintype I] (ρ : ℝ) (a : ℕ) :
    ∃ N : ℕ, ∀ d (g : I → SL) (hg : ∀ i, Clears (g i) a)
      {W : Type} [Fintype W] (center : W → I → Surface (d+2+2*a))
      (ends : W × Bool → I → Surface (d+2+2*a)) (width keep : W → ℝ),
      (∀ j, 0 ≤ width j) → (∀ j, 0 ≤ keep j ∧ keep j ≤ width j) →
      (∀ b k, dist (center b.1 k) (ends b k) ≤ ρ) →
      let before (j : W) (i : I) := addressAt (d+2+2*a) (by omega) (center j i)
      let after (b : W × Bool) (i : I) := surfaceAddress (d+1) (surfaceMotion (hg i) (d+2) (ends b i))
      tileConcentration (tileMass after (fun b => keep b.1)) ≤
        2*N * tileConcentration (tileMass before width) := by
  classical
  let ι := (Fintype.equivFin I).symm
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ a (Fintype.card I)
  refine ⟨N,?_⟩
  intro d g hg W _ center ends width keep hw hk hd before after
  let inp := ι.symm.arrowCongr (Equiv.refl (Deck (d+2+2*a)))
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  have H := (hN d (fun k => g (ι k)) (fun k => hg (ι k)) width (fun z : W × Bool => keep z.1)
    hw (fun z => hk z.1) (fun j k => center j (ι k)) (fun j k => ends j (ι k))
    (fun b k => hd b (ι k))).2
  change tileConcentration (tileMass (fun j => out (after j)) (fun b => keep b.1)) ≤
    N*Fintype.card Bool * tileConcentration (tileMass (fun j => inp (before j)) width) at H
  rw [Framed.relabel_tile_concentration out after,Framed.relabel_tile_concentration inp before] at H
  simpa only [Fintype.card_bool,Nat.cast_ofNat,mul_comm (N:ℝ) 2] using H

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTerminalMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open Cover Cover.Frame Shortening Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {D : ℕ} {P R : Type*} {bits : P → ℕ}

/-- The integer objective sums the same moved widths as the geometric averaging estimate. -/
theorem score_as_sum (p : Pack D P bits R) {d : ℕ}
    (moved : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool) :
    (terminalScore p moved ch : ℝ) = ∑ e : Wires p ch, (p.layout.width e.val : ℝ)*
      coordinateRoundingFailure d (fun i => moved (p.layout.src e.val) i)
        (fun i => moved (p.layout.dst e.val) i) := by
  let f (e : p.layout.Edge) : ℝ := if ch e ∧ productAddress d (moved (p.layout.src e)) ≠
    productAddress d (moved (p.layout.dst e)) then p.layout.width e else 0
  have hsum : (terminalScore p moved ch : ℝ) = ∑ e, f e := by
    simp only [terminalScore,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,f]
  rw [hsum,← Fintype.sum_subtype_add_sum_subtype (fun e => ch e = true) f]
  have hn : (∑ e : {e // ¬ch e = true}, f e.val) = 0 := sum_eq_zero (fun e _ => by simp [f,e.property])
  rw [hn,add_zero]
  apply sum_congr rfl
  intro e _
  rw [failure_address]
  by_cases h : productAddress d (moved (p.layout.src e.val)) = productAddress d (moved (p.layout.dst e.val))
  · simp [f,e.property,h]
  · simp [f,e.property,h]

/-- The fixed length-dependent table supports any global minimizer of the rounded
integer width. Tile labels and charge bits refer to the same minimizing candidate. -/
theorem final_site_minimum :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a), Nonempty (I → Fin m) ∧
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
      let moved (τ : I → Fin m) (v : p.layout.Site) :=
        productMotion (d+2) (Equiv.refl _) (fun k => hu (τ k)) (pos v)
      ∀ σ, (∀ τ, terminalScore p (moved σ) ch ≤ terminalScore p (moved τ) ch) →
      ∃ s : SiteRoutes p I (d+1) L,
      (∀ v, reduceMove (d+1) (s.origin v) = productAddress (d+1) (moved σ v)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved σ (p.layout.src e)) ≠
        productAddress (d+1) (moved σ (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨_,select⟩ := hn (I := I) (max h 0)
  obtain ⟨N,hinc⟩ := all_motion_loads I (max h 0) a
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  have hn : Nonempty (I → Fin m) := by
    obtain ⟨σ,_⟩ := select 0 (W := Empty) Empty.elim (fun _ => 0) (fun _ => le_rfl)
      Empty.elim (fun b => b.1.elim) (fun j => nomatch j) (fun b => nomatch b.1)
    exact ⟨σ⟩
  refine ⟨a,m,N,H,u,hu,hn,?_⟩
  intro d D P R _ bits p pos ch tag he moved σ hmin
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hnear (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨τ,hw,_⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hnear
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved σ (p.layout.src e)) (moved σ (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,_⟩ := hroutes p (moved σ) ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities (moved σ) ch s hs hc
  let keep (e : Wires p ch) := w e * coordinateRoundingFailure (d+1)
    (fun k => moved σ (p.layout.src e.val) k) (fun k => moved σ (p.layout.dst e.val) k)
  have hkeep (e : Wires p ch) : 0 ≤ keep e ∧ keep e ≤ w e := by
    dsimp only [keep]; rw [failure_address]
    split <;> simp [w]
  have hi := hinc d (fun k => u (σ k)) (fun k => hu (σ k)) (fun e k => center e k)
    (fun b k => ends b k) w keep (fun _ => Nat.cast_nonneg _) hkeep hnear
  refine ⟨s,hs,hc,?_,?_,?_⟩
  · rw [hb,← score_as_sum p (moved σ) ch,← length_as_sum pos ch]
    have hle : (terminalScore p (moved σ) ch : ℝ) ≤ terminalScore p (moved τ) ch := by exact_mod_cast hmin τ
    apply hle.trans
    rw [score_as_sum]
    simpa only [← he,w,ends,endAt,Bool.false_eq_true,↓reduceIte,moved,productMotion,Equiv.refl_apply] using hw
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    simp only [surfaceAddress_roundedSite]
    exact hi
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    exact hz

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseFitted
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive Hecke Packing CombiningStep PackMotions
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

namespace CanonicalPlacement

variable {D : ℕ} [NeZero D] {S T P : Type} [Fintype S] [Fintype T]
    {bits : P → ℕ} {K Q : Type*} [PseudoMetricSpace Q] {window : Set (HyperbolicHost (Cube D))}
    {rows : ℕ} (r : S → ℝ) (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin rows)
    (data : p.layout.Edge → Option (Segment T S window)) (old : p.layout.Site → Q)
    (project : T → HyperbolicHost (Cube D) → Q)

omit [NeZero D] [Fintype S] [Fintype T] in
/-- Relabeling every physical cable transports its two exact endpoint
realizations and true length, before selecting any sorted interval. -/
theorem Realizes.dense (realized : Realizes r p data old project) :
    Realizes r (DirectoryCircuit.densePack p slot) (data ∘ (Names.denseSlot p.layout slot).symm) old project := by
  let ep := Names.denseSlot p.layout slot
  have src (x : p.layout.Edge) : (Names.denseLayout p.layout slot).src (ep x) = p.layout.src x :=
    Names.src_slot p.layout _ _ x
  have dst (x : p.layout.Edge) : (Names.denseLayout p.layout slot).dst (ep x) = p.layout.dst x :=
    Names.dst_slot p.layout _ _ x
  constructor
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x]
    exact realized.src x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.dst x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)
  · intro c y hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    rw [show (DirectoryCircuit.densePack p slot).layout.src (ep x) = p.layout.src x from src x,
      show (DirectoryCircuit.densePack p slot).layout.dst (ep x) = p.layout.dst x from dst x]
    exact realized.length x y (by change data (ep.symm (ep x)) = some y at hc; rwa [ep.symm_apply_apply] at hc)

end CanonicalPlacement

namespace PreparedBins

variable {D m d n k rows : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

omit [Field K] in
set_option maxHeartbeats 1000000 in
/-- At every sufficiently deep quotient and every sampled motion, the
actually sorted interval allocator has a fitted physical placement. Its
endpoint lifts are constructed from its own selected edges. -/
theorem dense_fitted {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∃ floor : ℕ, ∀ d ≥ floor, ∀ {n m k rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows), ∃ g : B.DensePlacement child L ω slot m,
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) ∧
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
      g.project = (fun a => tileProject a.1) ∧
      let s := B.densePlacedStep child L ω slot g
      g.fits s.input s.label s.perm s.orient h θ := by
  obtain ⟨floor,realizes⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  refine ⟨floor,?_⟩
  intro d hd n m k rows P bits child L ω slot
  let input := fun i => (child i).pack
  let active := fun i => (child i).active
  let shape := fun w : Active input active => (L.kind w).val
  let r := fun t : B.types => t.val.radius
  let old := movedOld input ω (childSites child)
  let data := parallelData input active L.kind shape L.lift ω
  let p := raw child
  let ep := Names.denseSlot p.layout slot
  have re := realizes (d+1) (by omega) n k input active L.kind shape L.lift ω r (childSites child)
    (fun _ => rfl) (fun w => mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num))
    L.src L.dst
  have rd := re.dense r p slot data old tileProject
  have hbin : CanonicalPlacement.bin r B.chart (DirectoryCircuit.densePack p slot) (data ∘ ep.symm) =
      CutCircuit.denseBin p.layout slot (B.publicBin child L ω) :=
    congrArg (fun tag => tag ∘ ep.symm) (parallel_bin input active L.kind shape L.lift ω r B.chart)
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart (DirectoryCircuit.densePack p slot)
    (data ∘ ep.symm) old tileProject tileProject_nonexpanding rd
    (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  exact ⟨g,hg,hc,hp,hfit⟩

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicStageTrace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
variable {k m d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

variable (slot : (raw child).layout.Edge ↪ Fin rows)

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Fixed-sample geometry and measured (6.3) inputs for any actual public
row order. Only the measured deviation of the prescribed samples is
required. The shape, wire-width selection and moves never depend on local
field entries. -/
theorem eventually_dense_samples {θ : ℝ} (hh : 0 ≤ h) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor : ℕ, ∃ u : ℝ, 0 ≤ u ∧ ∀ d ≥ floor, ∀ {k m rows : ℕ} (hk : 0 < k)
      {P : Type} {bits : P → ℕ} (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseTrace child L ω slot s) ∧
        Nonempty (Stage.Measurements s hk h θ u v) := by
  obtain ⟨l₂,dense⟩ := B.dense_fitted (K := K) hh hη
  filter_upwards [B.eventually_measured_samples (K := K) hh hη] with n run
  obtain ⟨l₁,u,hu,measured⟩ := run
  refine ⟨max l₁ l₂,u,hu,?_⟩
  intro d hd k m rows hk P bits child L ω slot v dev
  obtain ⟨rawG,old₁,chart₁,proj₁,⟨M⟩⟩ := measured d ((le_max_left ..).trans hd) (m := m) hk child L ω v dev
  obtain ⟨g,old₂,chart₂,proj₂,fit⟩ := dense d ((le_max_right ..).trans hd) (m := m) child L ω slot
  let s := B.densePlacedStep child L ω slot g
  let r := B.placedStep child L ω rawG
  refine ⟨s,⟨⟨g,rfl,old₂,chart₂,proj₂⟩⟩,?_⟩
  exact Stage.measurements_dense s r M rfl rfl (old₂.trans old₁.symm) (chart₂.trans chart₁.symm)
    (proj₂.trans proj₁.symm) fit

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledAt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch PackMotions Packing Framed Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- A single deviation coefficient is realized by the compiled physical selector on all depths. -/
theorem exists_compiledAt (n : ℕ) : ∃ N : ℕ, CompiledAt.{u} B n N := by
  obtain ⟨N,P,C,e,hP,h⟩ := B.compiledChildSample_frames (factorEnum D) (candidateEnum D n)
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  obtain ⟨f,hsize,run⟩ := h d k w hd hk hw
  exact ⟨f,hsize,fun child L hm z H hz hb hf => run child L hm z H hz hb hf⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Shortening.SeedIntervals
open BorderVNP.Shortening.CombiningStep BorderVNP.Packing
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)

end PackedHistoryCircuit.Normalized.Stage

namespace Shortening.PreparedBins

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Hecke
open BorderVNP.Packing Framed PackMotions CombiningStep BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)

/-- For all sufficiently deep outputs, any physically measured stable-order step with the
chosen whole-pack motion satisfies the record certificate on its own installed histograms.
One factor works for all child layouts, row injections, fan-ins and original bit widths. -/
theorem dense_result_localRecords (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ (d : ℕ), 0 < d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (s : Stage m B.Bin d child)
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      ∀ {u v : ℝ}, Stage.Measurements s hk h ν u v → s.RecordFactor e C := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := Cube D) (B := B.Bin) e hm h ν hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d hd k hk P bits child s ω hold u v measured
  cases d with
  | zero => omega
  | succ d =>
    intro _ q ex prior payload M oldCap o
    have moved := move d child ω prior payload ex M oldCap
    have dense (t : Cube D → Deck (d+2)) : localRecords s.input.layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (s.placed.old v) = t) ≤ N*k*M := by
      apply (Names.localRecords_denseLayout (raw child).layout s.slot ex (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName (d+1) (s.placed.old v) = t)).le.trans
      rw [hold]
      exact moved t
    have out := cap (d+1) s.input s.label s.perm s.orient s.placed measured.fits measured.oldMid
      (fun c a hc => (measured.midpoint c a hc).2) measured.center q ex
      (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (N*k*M) dense o
    have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
    have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
    calc
      _ ≤ C*(1+N*k*M) := out
      _ ≤ C*((1+N)*k+(1+N)*k*M) := Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
      _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseSourceReceipts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Filter
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (e : PaidIdentity K D m)
variable {k d n rows : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (slot : (raw child).layout.Edge ↪ Fin rows)

set_option maxHeartbeats 1400000 in
/-- After the catalog fixes the word cutoff, choose the depth, record and
mean constants once. Every computed sample satisfying (6.2) gives a joint
receipt on the sorted network, without choosing new labels or a new motion. -/
theorem eventually_dense_receipts {H ν θ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H)
    (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∀ᶠ n in atTop, ∃ floor C : ℕ, ∃ u : ℝ, 0 ≤ u ∧ 0 < floor ∧ ∀ d ≥ floor,
      ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
      (slot : (raw child).layout.Edge ↪ Fin rows) (v : ℝ), B.SampleDeviation child L ω hk v →
      ∃ s : Stage m B.Bin d child, Nonempty (B.DenseReceipt e child L ω slot s hk H ν u v C) := by
  filter_upwards [B.eventually_dense_samples (K := K) hh hη] with n install
  obtain ⟨l,u,hu,run⟩ := install
  obtain ⟨C,records⟩ := B.dense_result_localRecords e n hm hh ht
  refine ⟨max 1 l,C,u,hu,(by omega),?_⟩
  intro d hd k rows hk P bits child hchild L ω slot v dev
  obtain ⟨s,⟨trace⟩,⟨small⟩⟩ := run d ((le_max_right ..).trans hd) (m := m) hk child L ω slot v dev
  have moved : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child) := by
    rw [trace.realizes]; exact trace.moved
  have chart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart := by
    rw [trace.realizes]; exact trace.chart
  have project : s.placed.project = fun a => tileProject a.1 := by
    rw [trace.realizes]; exact trace.project
  let wide : Stage.Measurements s hk H ν u v :=
    {small with fits := s.placed.fits_mono s.input s.label s.perm s.orient hH hθ small.fits}
  exact ⟨s,⟨⟨trace,wide,records d (by omega) hk child s ω moved small,fun q =>
    B.dense_result_catalog child s ω e (fun i => (hchild i).sites) moved chart project hsafe small.fits q⟩⟩⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDensePath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {hCap hSaving ν : ℝ} {e : PaidIdentity K D m}

variable {S : Finset (HyperbolicHost I)}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)
variable (before : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
  CableSlots (raw (fun j => (c j).val)))
variable (after : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val)
  (s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val))
  (q : s.Index e), CableSlots (s.result e q).pack)

/-- A sufficient starting threshold supplies the calculated stage depths,
including the final site motion. -/
theorem levels_at_start (lastFloor : ℕ) (hh : path.threshold last lastFloor ≤ high) :
    path.depth last high 0 = high ∧
      lastFloor ≤ high - Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last ∧
      (∀ i : Fin b, (path.pattern i).floor ≤ path.depth last high (i.val+1)) ∧
      (∀ j, Fintype.card (I → Deck (path.depth last high j+1)) ≤ Fintype.card (I → Deck (high+1))) := by
  let w := fun i => (path.pattern i).word
  let l := high - Adaptive.Levels.totalDrop w last
  obtain ⟨hs,hl,hf⟩ := Adaptive.Levels.of_start w last lastFloor (fun i => (path.pattern i).floor) hh
  exact ⟨hs,hl,hf,fun j => (Adaptive.Levels.tiles_le_start w I l last j).trans_eq
    (congrArg (fun v => Fintype.card (I → Deck (v+1))) hs)⟩

end StagePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochTerminalChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing Finset
open scoped Classical

variable {D d : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {L : ℝ} {p : Pack D P bits R}

/-- The chosen physical route has the least aligned public ordinal at each active cable. -/
theorem firstRoutes_first (s : SiteRoutes p I d L) : s.firstRoutes.FirstAligned := by
  intro e he j hj
  change Fintype.equivFin _ ((Fintype.equivFin _).symm _) ≤ j
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ hj

end Cover.SiteRoutes

namespace Epoch.Round

open Shortening Shortening.Catalog Cover Cover.Frame Crossing Finset
open scoped Classical

/-- Uniform physical realization by the minimizing motion and least aligned
move on every reached terminal pack. The coefficient and initial move budget
are chosen before the length catalog. -/
theorem terminal_catalog_minimum : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite →
    ∃ (a m H : ℕ) (Cout : ℝ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
      0 ≤ Cout ∧ Nonempty (I → Fin m) ∧
      ∀ {d l D : ℕ} (η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        let moved (σ : I → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (levelCast η (p.site v))
        ∀ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) →
        ∃ o : SiteOutput p (d+1) L (Fintype.card I*C) Cout H,
          (∀ v, reduceMove (d+1) (o.routes.origin v) = productAddress (d+1) (moved σ v)) ∧
          (∀ e, o.routes.active e ↔ p.active e ∧ productAddress (d+1) (moved σ (p.pack.layout.src e)) ≠
            productAddress (d+1) (moved σ (p.pack.layout.dst e))) ∧ o.routes.FirstAligned := by
  obtain ⟨C,hC,round⟩ := final_site_minimum
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  let _ := (hV.subset (show S ⊆ V from fun _ hv => hv.1)).fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,hm,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,m,H,2*N,u,hu,by positivity,hm,?_⟩
  intro d l D η P _ R bits p hcanon hfit moved σ hmin
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨s,hs,hch,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht σ hmin
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s.firstRoutes,hw,hx,?_⟩,hs,hch,s.firstRoutes_first⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenCompiledSourceTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K]

variable {e : PaidIdentity K D m} {h H ν : ℝ} {S : Finset (HyperbolicHost (Cube D))}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

end SourceTemplate

/-- All geometric, record and compiled-sample parameters come from the
same prepared finite bin system. -/
theorem sourceTemplate_of_bins (e : PaidIdentity K D m) {η θ : ℝ} (B : PreparedBins D S h η)
    (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    Nonempty (SourceTemplate e h H ν S) := by
  obtain ⟨n,l,C,u,hu,hl,run⟩ := (B.eventually_dense_receipts e hm hh hH ht hθ hsafe hη).exists
  obtain ⟨N,compiled⟩ := PreparedBins.exists_compiledAt.{u} B n
  exact ⟨{
    tolerance := η
    bins := B
    word := n
    floor := l
    floor_pos := hl
    mean := u
    mean_nonneg := hu
    motion := N
    record := C
    compiled := compiled
    run_selected := fun d hd {_ _} hk {_ _} child prep L ω slot dev =>
      run d hd hk child prep L ω slot N dev }⟩

/-- A fixed short radius and a source-visible path for every finite round count
and every initial relative catalog, before the fan-in and quotient depth. -/
theorem exists_source_path (e : PaidIdentity K D m) (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ b (S : Finset (HyperbolicHost (Cube D))),
      ∃ path : SourcePath b e h H ν, path.catalog 0 = S := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro b S
  apply Adaptive.exists_prepared_path
  intro S'
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S'
  exact sourceTemplate_of_bins e B hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseSiteCalibration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing Catalog Filter
open scoped Classical Topology
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- The site-to-site quantitative calibration on the dense public program.
Its width coefficient and initial move budget precede the height. Its error,
potential weight and fan-in follow the finite per-stage and final motion
constants. The bound uses the actual leaf maximum on the given input tuple. -/
theorem site_calibration (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν > (0:ℝ), ∃ H > (0:ℝ), ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
    ∃ b : ℕ, 0 < b ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (B : Fin b → Type) [∀ i, Fintype (B i)]
      (u v : Fin b → ℝ) (Cout : ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cout →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view) (V : ℝ), 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (u i) (v i))) →
      ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
        {d cap : ℕ} (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout cap),
        (∀ i, (out i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun j => (sites j).routes.potential weight)/2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  obtain ⟨ν,hν,H,hH,cal⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,H,hH,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,coeff⟩ := cal L A hL hA
  refine ⟨b,hb,?_⟩
  intro δ hδ B finite u v Cout hu hv hout
  obtain ⟨weight,hw,E,hE,late⟩ := coeff B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k hk
  obtain ⟨hk,bound⟩ := hk
  refine ⟨hk,?_⟩
  intro P fp bits states depth view F V hV tiles measured flat sites d cap out
  let M := maximumLeaf hk id (fun j => (sites j).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)
  have initial (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL hw (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)).2
  have est := bound depth view F M V hM hV tiles measured (leavesEquiv k (states 0) b flat)
    (allLeaves_of_flat _ b flat initial)
  refine ⟨?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (out i).width_le (mul_le_mul_of_nonneg_left (out i).concentration_le hw.le)).trans_eq
    (by rw [mul_assoc]; rfl)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseSiteInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.StagePath

open Crossing Cover Epoch Round Shortening Catalog Packing
open scoped Classical

variable {I : Type} [Fintype I] {D m b : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {h H ν L : ℝ} (path : StagePath b e I h H ν)

/-- Each flat leaf of the sorted program starts at the given input pack and
site routes, with their exact original potential. -/
theorem initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high,
    path.depth last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        ∀ i, HEq (initial i).routes (routes i) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depth last high 0
  let r (i) : SiteRoutes (input i) I before L := Adaptive.reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh,by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => Adaptive.reindexRoutes_potential _ _ w,
    fun i => Adaptive.reindexRoutes_heq _ _⟩

end PackedHistoryCircuit.Normalized.StagePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedSiteEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K]

set_option maxHeartbeats 1600000 in
/-- One calibrated schedule for every admissible enriched-state program,
at every deep enough level, with its actual public terminal motions. -/
theorem exists_enriched_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{u,v} d := by
  let I := Cube D
  obtain ⟨C,hC,setup⟩ := terminal_catalog_minimum
  obtain ⟨L,hL,hgen,final⟩ := setup I (1/4) (by norm_num)
  let A : ℝ := Fintype.card I*C
  obtain ⟨ν,hν,H,hH,cal⟩ := site_calibration (I := I) e hm
  obtain ⟨b,hb,coeff⟩ := cal L A hL.le (mul_nonneg (Nat.cast_nonneg _) hC)
  obtain ⟨h,hh,hs,prepare⟩ := exists_source_path e hm hH hν
  obtain ⟨source,hinit⟩ := prepare b (SiteRoutes.startingSites I L h)
  let path := source.asPath
  obtain ⟨V,hV,segment⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  obtain ⟨a,t,cap,Cout,u,clears,hout,ht,finish⟩ := final V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := coeff hh (fun i => (source.pattern i).bins.Bin)
    (fun i => (source.pattern i).mean) (fun i => ((source.pattern i).motion : ℝ)) Cout
    (fun i => (source.pattern i).mean_nonneg) (fun i => Nat.cast_nonneg _) hout
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let floor := max startFloor (∑ i, (source.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hs,H,ν,b,hb,k,hk2,source,hinit,a,t,u,clears,ht,cap,A,Cout,
    floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd
  let high := S.high d
  have hhigh : path.threshold a 1 ≤ high := by
    change S.drop + (1 + ∑ i, (source.pattern i).floor) ≤ d+1+S.drop
    have hf : (∑ i, (source.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨hstart,_,floors,vol⟩ := path.levels_at_start a high 1 hhigh
  refine ⟨⟨hstart,floors⟩,?_,?_⟩
  · intro P bits input route
    exact leaves (k := k) (bits := bits) weight a high hstart
      (by change startFloor ≤ d+1+S.drop+1; have := (le_max_left startFloor _).trans hd; omega)
      hinit input route
  · intro P fp bits states view F valid measured names flat initial σ hmin
    have canon (i : F.Hist flat) : (F.terminal flat i).canonical :=
      F.terminal_canonical hb (F.saved_canonical (fun j c q => ⟨names.capacity j c q,names.number j c q⟩)
        names.stored) flat i
    have fits (i : F.Hist flat) : FitsCatalog (F.terminal flat i) V (1/4) := by
      let state := (F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i)
      change FitsCatalog (view b state) V (1/4)
      intro c
      obtain ⟨act,distinct⟩ := ((view b state).active_iff c.val).mp c.property
      have short := (valid state).short _ act
      exact ⟨short.trans (by change 2*h ≤ 1/4; linarith),
        segment _ _ _ ((valid state).sites _) ((valid state).sites _) distinct short⟩
    have finalData (i : F.Hist flat) :=
      finish (S.finish_level d) (F.terminal flat i) (canon i) (fits i) (σ i) (hmin i)
    choose out origins charges first using finalData
    let depth := path.depth a high
    have maxTile (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
      exact_mod_cast vol (i.val+1)
    obtain ⟨bound,tensor⟩ := round depth view F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
      maxTile measured flat initial out
    exact ⟨⟨out,origins,charges,first,bound,tensor⟩⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

theorem solution.{endpointU0, endpointU1} : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.exists_enriched_executions.{endpointU0, endpointU1} := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.exists_enriched_executions.{endpointU0, endpointU1}

