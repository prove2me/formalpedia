-- Prove2me | solution 1 for Renneson.FormalSteps.Layout.atTenThree
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:45:20.543438+00:00
-- url     : https://prove2.me/submissions/f3b30b02-964a-4ea9-8b85-e7e4a3a2120e

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_08.hex_04.Thm_Renneson_FormalCenters_no_two
import Theorems.hex_08.hex_b7.Thm_Renneson_FormalCenters_short_at_six
import Theorems.hex_2f.hex_02.Thm_Renneson_FormalSteps_count_by_center
import Theorems.hex_b7.hex_3a.Thm_Renneson_FormalSteps_degree_at
import Theorems.hex_77.hex_a6.Thm_Renneson_FormalSteps_domains
import Theorems.hex_e7.hex_fd.Thm_Renneson_FormalSteps_unmatched_count
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference

namespace Renneson

section -- FormalLayers.Profile
namespace FormalLayers

theorem pairs_eq (n : ℕ) : pairs n = n.choose 2 :=
  (Nat.choose_two_right n).symm

end FormalLayers
end

section -- FormalExchange.Data
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma sum_ordered {K : Type*} [AddCommMonoid K] (A : Finset (ZMod M)) (f : ZMod M → ZMod M → K) :
    (∑ i ∈ ordered A, f i.1 i.2) = overPairs A f := by
  rw [ordered,sum_filter,sum_product,overPairs]
  refine sum_congr rfl fun b _ => ?_
  have eq : A.erase b = A.filter (fun a => a ≠ b) := by ext a; simp [and_comm]
  rw [eq,sum_filter]

end
end FormalExchange
end

section -- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2

lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega

end
end FormalExchange
end

section -- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2

lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

lemma occupancy (board : Board A) (c : ZMod M) :
    2*(domain A c).card ≤ A.card + (starts A c).card := by
  have sub := card_le_card (union_subset (domain_sub A c) (outputs_sub A c))
  have eq := card_union_add_card_inter (domain A c) (outputs A c)
  rw [← ends_eq,ends_card board,outputs_card board] at eq
  omega

lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2

end
end FormalCenters
end

section -- FormalCenters.Cycles
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma step_ne (out : c ∉ A) (h : b ∈ A) : step c b ≠ b := by
  intro e
  have f : b = c := by unfold step at e; linear_combination e
  exact out (f ▸ h)

lemma NoFour.return_third (h : NoFour A) (board : Board A)
    (size : 4 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c)
    (hd : step c (step c b) ∈ domain A c) :
    step c (step c (step c b)) = b := by
  by_contra ne
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have f := step_ne out (mem_domain.mp hb).1
  have g := step_ne out (mem_domain.mp ha).1
  have k := step_ne out (mem_domain.mp hd).1
  exact h c b hb ha hd (by simp [Ne.symm f,Ne.symm g,Ne.symm k,
    Ne.symm (no_two board size hb),Ne.symm (no_two board size ha),Ne.symm ne])

end
end FormalCenters
end

section -- FormalExchange.Weights
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {m j : ℤ}

lemma ordered_card (A : Finset (ZMod M)) : (ordered A).card = 2 * pairs A.card := by
  calc
    _ = ∑ _i ∈ ordered A, 1 := by simp
    _ = overPairs A (fun _ _ => (1:ℕ)) := sum_ordered A (fun _ _ => (1:ℕ))
    _ = A.card * (A.card-1) := by
      unfold overPairs
      calc
        _ = ∑ _b ∈ A, (A.card-1) := by
          refine sum_congr rfl fun b hb => ?_
          simp [card_erase_of_mem hb]
        _ = _ := by simp
    _ = _ := by
      rw [pairs_eq]
      cases A.card with
      | zero => norm_num
      | succ n => simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n 1

lemma pairs_positive {n : ℕ} (size : 2 ≤ n) : 0 < (pairs n : ℝ) := by
  rw [pairs_eq]
  exact_mod_cast Nat.choose_pos size

end
end FormalExchange
end

section -- FormalExchange.Totals
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {m j : ℤ}

lemma classP_unit (A : Finset (ZMod M)) (m j : ℤ) :
    inUnit (frac (profile A) m j) := by
  change inUnit (classP A m j)
  unfold classP inUnit
  have h := card_le_card (show classPairs A m j ⊆ ordered A from filter_subset ..)
  rw [ordered_card] at h
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast h

end
end FormalExchange
end

section -- FormalSteps.Shapes
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

lemma initial_middle (A : Finset (ZMod M)) (c : ZMod M) :
    (initial A c).card + (middle A c).card = (starts A c).card :=
  card_sdiff_add_card_inter _ _

lemma decomposition (board : Board A) (c : ZMod M) :
    (isolated A c).card + 2*(initial A c).card + (middle A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  have h := card_sdiff_add_card_eq_card sub
  have u := card_union_add_card_inter (starts A c) (ends A c)
  rw [ends_card board] at u
  have k := initial_middle A c
  unfold initial middle at *
  unfold isolated
  omega

lemma mem_middle : b ∈ middle A c ↔ b ∈ starts A c ∧ b ∈ ends A c := mem_inter
lemma mem_initial : b ∈ initial A c ↔ b ∈ starts A c ∧ b ∉ ends A c := mem_sdiff

lemma mem_triangle : b ∈ triangles A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c ∧
    step c (step c b) ∈ domain A c ∧ step c (step c (step c b)) = b ∧ step c b ≠ b :=
  mem_filter

lemma middle_eq (board : Board A) (noFour : NoFour A) (size : 4 ≤ (domain A c).card) :
    middle A c = triangles A c := by
  ext b
  rw [mem_middle,mem_triangle]
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hb'⟩ := mem_starts.mp hx
    have ha := (mem_starts.mp hb).2
    have e := noFour.return_third board size hx hb' ha
    exact ⟨hb',ha,e.symm ▸ hx,congrArg (step c) e,
      step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb')⟩
  · rintro ⟨hb,ha,hx,e,_⟩
    exact ⟨mem_starts.mpr ⟨hb,ha⟩,mem_image.mpr
      ⟨_,mem_starts.mpr ⟨hx,by rw [e]; exact hb⟩,e⟩⟩

lemma middle_empty (board : Board A) (noFour : NoFour A) (size : 6 ≤ (domain A c).card) :
    middle A c = ∅ :=
  disjoint_iff_inter_eq_empty.mp (short_at_six board noFour size).disjoint

lemma starts_sub (A : Finset (ZMod M)) (c : ZMod M) : starts A c ⊆ domain A c := filter_subset ..

lemma mem_atSize {r : ℕ} : b ∈ atSize A c r S ↔ (domain A c).card = r ∧ b ∈ S := by
  unfold atSize; split <;> simp_all

variable {j : ℕ}

lemma section_matched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c 1 j = atSize A c (j+2) (initial A c) ∪ atSize A c (j+3) (middle A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_initial,mem_middle]
  have e : b ∈ starts A c → b ∈ domain A c := fun h => starts_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto

end
end FormalSteps
end

section -- FormalSteps.Frequencies
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

abbrev middleCount (A : Finset (ZMod M)) := amount A (middle A)

lemma amount_nonnegative (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    0 ≤ amount A F r := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma amount_above (six : SixBound A) (F : ZMod M → Finset (ZMod M)) (hi : 6 < r) :
    amount A F r = 0 := by
  apply sum_eq_zero
  intro c _
  have := six c
  simp [atSize,show (domain A c).card ≠ r by omega]

lemma no_middle (board : Board A) (noFour : NoFour A) (big : 6 ≤ r) :
    middleCount A r = 0 := by
  apply sum_eq_zero
  intro c _
  unfold atSize
  split_ifs with h
  · rw [middle_empty board noFour (by omega),card_empty,Nat.cast_zero]
  · simp

lemma matched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + middleCount A (j+3) := by
  rw [singleMatch,count_by_center board size _ big,pathCount,middleCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_matched board c big]
  by_cases e : (domain A c).card = j+3
  · simp [atSize,e]
  · simp [atSize,e]

lemma triangle_count (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * profile A .tri = middleCount A 5 := by
  have pos := pairs_positive size
  change _ * triFreq A = _
  rw [triFreq,mul_div_cancel₀ _ pos.ne']
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,if_pos h,if_pos h,middle_eq board noFour (by omega)]
  · simp [h,atSize]

lemma matched_count' (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + (pairs A.card:ℝ) * (if j = 2 then profile A .tri else 0) := by
  rw [matched_count board size big]
  by_cases eq : j = 2
  · rw [if_pos eq,eq,triangle_count board noFour size]
  · rw [if_neg eq,mul_zero,no_middle board noFour (by omega)]

end
end FormalSteps
end

section -- FormalSteps.Equations
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {j r : ℕ}

abbrev inputs (A : Finset (ZMod M)) := amount A (domain A)

lemma input_count (board : Board A) (r : ℕ) :
    inputs A r = isolatedCount A r + 2 * pathCount A r + middleCount A r := by
  unfold inputs isolatedCount pathCount middleCount amount
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases e : (domain A c).card = r
  · simp only [atSize,if_pos e]
    exact_mod_cast (decomposition board c).symm
  · simp [atSize,e]

lemma count_paths (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card)
    (big : 3 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j = pathCount A (j+2) := by
  rw [matched_count' board noFour size (by omega : 2 ≤ j),if_neg (by omega),mul_zero,add_zero]

lemma exact_six (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = inputs A 6 := by
  have i := unmatched_count board size (by decide : 2 ≤ 5)
  have p := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at i p
  rw [pathCount,amount_above six _ (by decide),add_zero] at i
  rw [I6,input_count board,mul_add,mul_left_comm _ 2,i,p,no_middle board noFour le_rfl,add_zero]

end
end FormalSteps
end

section -- FormalSteps.Weight
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

lemma paid_expansion (x : Var → ℝ) :
    paid x = (unmatched x 2 + singleMatch x 2)/3 +
      unmatched x 3 + singleMatch x 3 + unmatched x 4 + singleMatch x 4 + unmatched x 5 := by
  rw [paid,List.sum_toFinset _ (show classes.Nodup by decide)]
  norm_num [classes,unmatched,singleMatch]
  ring

variable [NeZero M]

lemma unmatch_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 = isolatedCount A 3 + pathCount A 4 := by
  have p := unmatched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p

lemma paid_single (x : Var → ℝ) (nn : ∀ m j, 0 ≤ frac x m j) : unmatched x 2 ≤ 3*paid x := by
  rw [paid_expansion,unmatched]
  unfold unmatched singleMatch
  linarith only [nn 1 2, nn (-1) 3,nn (-1) 4,nn (-1) 5,nn 1 3,nn 1 4]

end
end FormalSteps
end

section -- FormalSteps.Packing
namespace FormalSteps
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M} {r : ℕ}

def heads (A : Finset (ZMod M)) (r : ℕ) :=
  Finset.univ.filter fun c => (domain A c).card = r

lemma mem_heads : c ∈ heads A r ↔ (domain A c).card = r := by simp [heads]

lemma sum_heads (A : Finset (ZMod M)) (r : ℕ) :
    ∑ c ∈ heads A r, (domain A c).card = r * (heads A r).card := by
  rw [sum_congr rfl (fun _ hc => mem_heads.mp hc),sum_const,smul_eq_mul,Nat.mul_comm]

omit [NeZero M] in
lemma shared_inputs (board : Board A) (ne : c ≠ d) :
    (domain A c ∩ domain A d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xc,xd⟩ := mem_inter.mp hx
  obtain ⟨yc,yd⟩ := mem_inter.mp hy
  obtain ⟨xa,xca⟩ := mem_domain.mp xc
  obtain ⟨ya,yca⟩ := mem_domain.mp yc
  have diff (b : ZMod M) : step c b ≠ step d b := by
    unfold step
    exact fun eq => ne (sub_right_inj.mp eq)
  have eq : step c x - step d x = step c y - step d y := by unfold step; abel
  have e := board.difference xca (mem_domain.mp xd).2 yca (mem_domain.mp yd).2
    (diff x) (diff y) eq
  exact step_inj board xa ya e.1

theorem Packing.remaining (p : Packing A) (board : Board A) (ten : A.card = 10)
    (some : (heads A 6).Nonempty) : (heads A 3).card ≤ 1 := by
  obtain ⟨c,hc⟩ := some
  have six := mem_heads.mp hc
  have sub (d : ZMod M) (hd : d ∈ heads A 3) : domain A d ⊆ A \ domain A c := by
    have three := mem_heads.mp hd
    have ne : c ≠ d := by rintro rfl; omega
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_domain.mp hx).1,
      disjoint_right.mp (p.separation ne (by omega) three.ge) hx⟩
  apply card_le_one.mpr
  intro d hd e he
  by_contra ne
  have overlap := shared_inputs board ne
  have bound := card_le_card (union_subset (sub d hd) (sub e he))
  rw [card_sdiff_of_subset (show domain A c ⊆ A from filter_subset _ _)] at bound
  have := card_union_add_card_inter (domain A d) (domain A e)
  have := mem_heads.mp hd
  have := mem_heads.mp he
  omega

end
end FormalSteps
end

section -- FormalSteps.Inputs
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r : ℕ}

lemma amount_heads (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    amount A F r = ∑ c ∈ heads A r, ((F c).card:ℝ) := by
  rw [amount,heads,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  unfold atSize
  split <;> simp

lemma amount_zero {F : ZMod M → Finset (ZMod M)} (h : heads A r = ∅) :
    amount A F r = 0 := by rw [amount_heads,h,sum_empty]

lemma inputs_heads (A : Finset (ZMod M)) (r : ℕ) :
    inputs A r = r * ((heads A r).card:ℝ) := by
  rw [inputs,amount_heads]
  exact_mod_cast sum_heads A r

lemma six_identity (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = 6 * ((heads A 6).card:ℝ) := by
  rw [exact_six board noFour six size,inputs_heads]
  norm_num

lemma h6_identity (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    H6 A.card (profile A) = ((heads A 6).card:ℝ) := by
  rw [H6,six_identity board noFour six size]
  ring

end
end FormalSteps
end

section -- FormalSteps.Layout
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {d : ZMod M}

namespace Layout
variable (h : Layout A)
include h

lemma min_size (hc : c ∈ heads A 6) : 10 ≤ A.card := by
  have b := mem_heads.mp hc
  have := h.few c b
  have := occupancy h.board c
  omega

lemma at_most_one (small : A.card ≤ 14) : (heads A 6).card ≤ 1 := by
  apply card_le_one.mpr
  intro c hc d hd
  exact Classical.byContradiction fun ne =>
    h.exclusive ne (mem_heads.mp hc) (.inl ⟨mem_heads.mp hd,h.min_size hc,small⟩)

lemma no_four (some : (heads A 6).Nonempty) (ten : A.card = 10) : heads A 4 = ∅ := by
  obtain ⟨c,hc⟩ := some
  have m := mem_heads.mp hc
  refine eq_empty_of_forall_notMem fun d hd => ?_
  have n := mem_heads.mp hd
  have ne : c ≠ d := by rintro rfl; omega
  exact h.exclusive ne m (.inr (.inr ⟨n,ten⟩))

lemma hcount : H6 A.card (profile A) = ((heads A 6).card:ℝ) :=
  h6_identity h.board h.noFour h.six h.size

lemma oneSix (small : A.card ≤ 14) : H6 A.card (profile A) ≤ 1 := by
  rw [h.hcount]
  exact_mod_cast h.at_most_one small

end Layout
end
end FormalSteps
end

section -- FormalSteps.Ten
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M]
namespace Layout
variable (h : Layout A)
include h

theorem atTenThree (ten : A.card = 10) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 + 27*H6 A.card (profile A) ≤ 30 := by
  by_cases some : (heads A 6).Nonempty
  · rw [unmatch_two_counts h.board h.size,pathCount,amount_zero (h.no_four some ten)]
    have b := input_count h.board 3
    rw [inputs_heads,Nat.cast_ofNat] at b
    have r : ((heads A 3).card:ℝ) ≤ 1 := by exact_mod_cast h.pack.remaining h.board ten some
    have i : 0 ≤ pathCount A 3 := amount_nonnegative ..
    have j : 0 ≤ middleCount A 3 := amount_nonnegative ..
    linarith only [b,r,i,j,h.oneSix (by omega)]
  · rw [h.hcount,not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero]
    have nn (m j : ℤ) : 0 ≤ frac (profile A) m j := (classP_unit A m j).1
    have bound := mul_le_mul_of_nonneg_left (paid_single (profile A) nn) (pairs_positive h.size).le
    have dom := (le_div_iff₀ (pairs_positive h.size)).mp
      (domains h.board h.noFour h.six h.pack h.size)
    have n : (A.card:ℝ) = 10 := by exact_mod_cast ten
    linarith only [bound,dom,n]

end Layout
end
end FormalSteps
end

end Renneson

theorem solution : type_of% @Renneson.FormalSteps.Layout.atTenThree := @Renneson.FormalSteps.Layout.atTenThree
