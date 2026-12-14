-- Prove2me | solution 1 for Renneson.FormalLayers.concrete_profiles
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:32:48.107194+00:00
-- url     : https://prove2.me/submissions/7f280836-83a5-4a0f-9a08-9e5146b1a976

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
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_1b.hex_11.Thm_Renneson_FormalLayers_concrete_lengths
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- FormalCuts.Words
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

omit [DecidableEq G] in
lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

end

omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)

end
end FormalCuts
end

section -- FormalCuts.Exchange
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

open Research.Modulus.SignedRows
variable {P Q U V : Finset G}

lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl

end
end FormalCuts
end

section -- FormalLayers.Family
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}

omit [DecidableEq G] in
lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl

/-- A plain pivot is absent from every mask at that sum. -/
lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A) (hout : b ∉ U)
    (he : dblStamp b U = dblStamp a V) : b ∉ V := by
  intro hin
  have sub : b ::ₘ U.val ≤ A.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨hout,U.nodup⟩)).mpr ?_
    exact fun x hx => (FormalCuts.Supported.of_sub hu).cons hb x hx
  have sup := (((FormalCuts.Supported.of_sub ((erase_subset b V).trans hv')).cons ha).cons ha)
  have same : wordVal (b ::ₘ U.val) = wordVal (a ::ₘ a ::ₘ (V.erase b).val) := by
    apply add_right_cancel (b := (b,1))
    rw [← val_cons_word,wordVal_double,he,← val_cons_word,← wordVal_double]
    rw [Multiset.cons_swap b a,Multiset.cons_swap b a,erase_val,Multiset.cons_erase hin]
  have h := Multiset.nodup_of_le sub A.nodup
  rw [hv sub sup same] at h
  exact (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..)

end
end FormalLayers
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

section -- FormalLayers.Data
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

lemma N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

def used (A : Finset G) (s : ℕ) (z : G) : Finset G :=
  A.filter fun a => Used A a (z,s)

variable [Fintype G]

omit [Fintype G] in
lemma ordinary_iff : z ∈ ordinary A s ↔ ∃ U ⊆ A, U.card = s ∧ U.val.sum = z := by
  simp only [ordinary,mem_image,mem_powersetCard]
  exact ⟨fun ⟨u,⟨h,k⟩,e⟩ => ⟨u,h,k,e⟩,fun ⟨u,h,k,e⟩ => ⟨u,⟨h,k⟩,e⟩⟩

omit [Fintype G] [DecidableEq G] in
lemma wordVal_subset (hs : S.card = s) (hz : S.val.sum = z) : wordVal S.val = (z,s) :=
  Prod.ext hz hs

omit [DecidableEq G] in
lemma sums_iff : z ∈ sums A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ wordVal w = (z,s) := by
  simp [sums]

theorem repeated_iff (hv : UniqueSums A) :
    z ∈ repeated A s ↔
    ∃ w : Multiset G, FormalCuts.Supported A w ∧ ¬w.Nodup ∧ wordVal w = (z,s) := by
  constructor
  · intro hz
    obtain ⟨hz,ho⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,he⟩ := sums_iff.mp hz
    refine ⟨w,hw,fun h => ho ?_,he⟩
    exact ordinary_iff.mpr ⟨⟨w,h⟩,fun {_} hx => hw _ hx,
      congrArg Prod.snd he,congrArg Prod.fst he⟩
  · rintro ⟨w,hw,hd,he⟩
    refine mem_sdiff.mpr ⟨sums_iff.mpr ⟨w,hw,he⟩,fun ho => hd ?_⟩
    obtain ⟨U,hu,hc,e⟩ := ordinary_iff.mp ho
    have eq := hv (val_le_iff.mpr hu) hw ((wordVal_subset hc e).trans he.symm)
    exact eq ▸ U.nodup

end
end FormalLayers
end

section -- FormalLayers.Pivots
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A U V S : Finset G} {a b z : G} {s k h : ℕ}

def labels (A : Finset G) (s : ℕ) (z : G) := plain A s z ∪ triple A s z

omit [DecidableEq G] in
lemma card_mask (he : dblStamp b U = (z,s)) : U.card + 2 = s :=
  congrArg Prod.snd he

omit [DecidableEq G] in
lemma unique_mask (hv : UniqueSums A) (hu : U ⊆ A) (hv' : V ⊆ A)
    (he : dblStamp b U = dblStamp b V) : U = V :=
  same_subset hv hu hv' (add_right_cancel he)

omit [DecidableEq G] in
lemma unique_label (hd : Doubling A) (hb : b ∈ A) (ha : a ∈ A)
    (he : dblStamp b U = dblStamp a U) : b = a :=
  hd b hb a ha (congrArg Prod.fst (add_left_cancel he))

lemma plain_iff : b ∈ plain A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∉ U ∧ dblStamp b U = (z,s) := by
  constructor
  · intro hb
    obtain ⟨hb,S,hs,hb',e⟩ := mem_filter.mp hb
    exact ⟨hb,S.erase b,(erase_subset ..).trans hs,notMem_erase b S,
      (stamp_to_dblStamp hb').symm.trans e⟩
  · rintro ⟨hb,U,hu,hb',e⟩
    refine mem_filter.mpr ⟨hb,insert b U,insert_subset hb hu,mem_insert_self ..,?_⟩
    rwa [stamp_to_dblStamp (mem_insert_self ..),erase_insert hb']

lemma triple_iff : b ∈ triple A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ b ∈ U ∧ dblStamp b U = (z,s) := mem_filter

lemma labels_iff : b ∈ labels A s z ↔
    b ∈ A ∧ ∃ U : Finset G, U ⊆ A ∧ dblStamp b U = (z,s) := by
  rw [labels,mem_union,plain_iff,triple_iff]
  constructor
  · rintro (⟨hb,U,hu,_,e⟩ | ⟨hb,U,hu,_,e⟩) <;> exact ⟨hb,U,hu,e⟩
  · rintro ⟨hb,U,hu,e⟩
    by_cases h : b ∈ U
    · exact .inr ⟨hb,U,hu,h,e⟩
    · exact .inl ⟨hb,U,hu,h,e⟩

lemma triple_mask_iff (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : b ∈ triple A s z ↔ b ∈ U := by
  constructor
  · intro hx
    obtain ⟨_,V,hv',hb',e⟩ := triple_iff.mp hx
    exact unique_mask hv hv' hu (e.trans he.symm) ▸ hb'
  · exact fun h => triple_iff.mpr ⟨hb,U,hu,h,he⟩

lemma labels_disjoint (hv : UniqueSums A) (s : ℕ) (z : G) :
    Disjoint (plain A s z) (triple A s z) := by
  refine disjoint_left.mpr fun b hp ht => ?_
  obtain ⟨hb,U,hu,hout,e⟩ := plain_iff.mp hp
  exact hout ((triple_mask_iff hv hb hu e).mp ht)

lemma labels_subset (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ A :=
  fun _ hb => (labels_iff.mp hb).1

lemma labels_card (hv : UniqueSums A) (s : ℕ) (z : G) :
    (labels A s z).card = (plain A s z).card + (triple A s z).card :=
  card_union_of_disjoint (labels_disjoint hv s z)

lemma labels_bound (hv : UniqueSums A) (s : ℕ) (z : G) :
    (plain A s z).card + (triple A s z).card ≤ A.card := by
  rw [← labels_card hv]
  exact card_le_card (labels_subset ..)

lemma plain_disjoint_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : Disjoint (plain A s z) U := by
  refine disjoint_left.mpr fun a ha => ?_
  obtain ⟨ha,V,hv',hout,e⟩ := plain_iff.mp ha
  exact avoids_plain hv ha hb hv' hu hout (e.trans he.symm)

lemma mask_used (hb : b ∈ A) (hu : U ⊆ A) (he : dblStamp b U = (z,s)) :
    U ⊆ used A s z := by
  intro a ha
  refine mem_filter.mpr ⟨hu ha,?_⟩
  rw [← he, ← wordVal_double]
  exact used_of_mem (((FormalCuts.Supported.of_sub hu).cons hb).cons hb) (by simp [ha])

lemma labels_used (A : Finset G) (s : ℕ) (z : G) : labels A s z ⊆ used A s z := by
  intro b hb
  obtain ⟨hb,U,hu,e⟩ := labels_iff.mp hb
  exact mem_filter.mpr ⟨hb,b ::ₘ U.val,(FormalCuts.Supported.of_sub hu).cons hb,
    (wordVal_double b U).trans e⟩

omit [DecidableEq G] in
lemma used_unused (A : Finset G) (s : ℕ) (z : G) :
    (used A s z).card + (unused A s z).card = A.card :=
  card_filter_add_card_filter_not ..

omit [DecidableEq G] in
lemma distinct_masks (hd : Doubling A)
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b)
    (he : dblStamp a U = dblStamp b V) : U ≠ V := by
  rintro rfl
  exact hne (unique_label hd ha hb he)

lemma small_pivots (hd : Doubling A) (z : G)
    (h : (labels A 2 z).Nonempty) :
    (plain A 2 z).card = 1 ∧ (triple A 2 z).card = 0 := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨hb,U,hu,e⟩ := labels_iff.mp hb
  have hU := card_mask e
  have eU : U = ∅ := card_eq_zero.mp (by omega)
  have he : plain A 2 z = {b} := by
    ext a
    rw [mem_singleton]
    constructor
    · intro ha
      obtain ⟨ha,V,_,_,e'⟩ := plain_iff.mp ha
      have hV := card_mask e'
      have eV : V = ∅ := card_eq_zero.mp (by omega)
      rw [eV,← eU] at e'
      exact unique_label hd ha hb (e'.trans e.symm)
    · rintro rfl
      exact plain_iff.mpr ⟨hb,U,hu,by simp [eU],e⟩
  refine ⟨by rw [he,card_singleton], card_eq_zero.mpr ?_⟩
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_,V,_,ha,e'⟩ := triple_iff.mp ha
  have hV := card_mask e'
  exact (Nat.not_lt_of_ge (show V.card ≤ 0 by omega)) (card_pos.mpr ⟨a,ha⟩)

lemma many_used (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (h : (labels A s z).Nonempty) :
    (plain A s z).card + (s-2) + (if 2 ≤ (labels A s z).card then 1 else 0)
      ≤ (used A s z).card := by
  have hpu : plain A s z ⊆ used A s z := subset_union_left.trans (labels_used ..)
  split
  · rename_i htwo
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp htwo
    obtain ⟨ha,U,hu,e⟩ := labels_iff.mp ha
    obtain ⟨hb,V,hv',f⟩ := labels_iff.mp hb
    have neq := distinct_masks hd ha hb hne (e.trans f.symm)
    have hU := card_mask e
    have hV := card_mask f
    have hlt : U.card < (U ∪ V).card := by
      by_contra! hle
      have eq := eq_of_subset_of_card_le (subset_union_left (s₁:=U) (s₂:=V)) hle
      have eq' := eq_of_subset_of_card_le (subset_union_right (s₁:=U) (s₂:=V))
        (show (U ∪ V).card ≤ V.card by omega)
      exact neq (eq.trans eq'.symm)
    have hh := card_le_card (union_subset hpu (union_subset (mask_used ha hu e) (mask_used hb hv' f)))
    rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨plain_disjoint_mask hv ha hu e,plain_disjoint_mask hv hb hv' f⟩)] at hh
    omega
  · obtain ⟨a,ha⟩ := h
    obtain ⟨ha,U,hu,e⟩ := labels_iff.mp ha
    have hh := card_le_card (union_subset hpu (mask_used ha hu e))
    rw [card_union_of_disjoint (plain_disjoint_mask hv ha hu e)] at hh
    have hU := card_mask e
    omega

lemma bound_plain (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    (plain A s z).card ≤ A.card-s+1 := by
  by_cases hx : 2 ≤ (plain A s z).card
  · have hh : 2 ≤ (labels A s z).card := by rw [labels_card hv]; omega
    have hu := many_used hv hd hs (card_pos.mp (show 0 < (labels A s z).card by omega))
    rw [if_pos hh] at hu
    have hA := used_unused A s z
    omega
  · omega

variable [Fintype G]

lemma repeated_of_mask (hv : UniqueSums A) (hb : b ∈ A) (hu : U ⊆ A)
    (he : dblStamp b U = (z,s)) : z ∈ repeated A s := by
  refine (repeated_iff hv).mpr ⟨b ::ₘ b ::ₘ U.val, ((FormalCuts.Supported.of_sub hu).cons hb).cons hb,
    fun h => (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..),?_⟩
  exact (wordVal_double b U).trans he

end
end FormalLayers
end

section -- FormalLayers.Buckets
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {n s x y k : ℕ}

lemma xySet_iff : (x,y) ∈ xySet n s ↔ x ≤ n-s+1 ∧ 0 < x+y ∧ x+y ≤ n ∧
    (s=2 → x=1 ∧ y=0) := by
  simp only [xySet,mem_filter,mem_product,mem_range]
  omega

variable {G : Type*} [DecidableEq G] [AddCommGroup G]
variable {A : Finset G} {z : G}

def xy (A : Finset G) (s : ℕ) (z : G) := ((plain A s z).card,(triple A s z).card)

lemma xy_mem (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (z : G) :
    xy A s z ∈ xySet A.card s ↔ (labels A s z).Nonempty := by
  rw [xy,xySet_iff,← card_pos,labels_card hv]
  refine ⟨fun h => h.2.1,fun h => ⟨bound_plain hv hd hs hs' z,h,labels_bound hv s z,?_⟩⟩
  rintro rfl
  exact small_pivots hd z (card_pos.mp (by rwa [labels_card hv]))

lemma xy_zero (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (h : xy A s z ∉ xySet A.card s) : xy A s z = (0,0) := by
  rw [xy_mem hv hd hs hs',← card_pos,labels_card hv] at h
  exact Prod.ext (show (plain A s z).card = 0 by omega) (show (triple A s z).card = 0 by omega)

variable [Fintype G]

def tailCount (A : Finset G) (s a b : ℕ) :=
  ((repeated A s).filter fun z => a ≤ (plain A s z).card ∧ b ≤ (triple A s z).card).card

def bucketSum (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ p ∈ xySet A.card s, f p.1 p.2 * (bucket A s p.1 p.2).card

lemma bucket_eq (A : Finset G) (s : ℕ) (p : ℕ × ℕ) :
    bucket A s p.1 p.2 = (repeated A s).filter fun z => xy A s z = p := by
  rcases p with ⟨x,y⟩
  simp only [bucket,xy,Prod.mk.injEq]

lemma bucket_reindex (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    bucketSum A s f =
      ∑ z ∈ repeated A s with xy A s z ∈ xySet A.card s, f (xy A s z).1 (xy A s z).2 := by
  unfold bucketSum
  rw [← sum_fiberwise_eq_sum_filter' _ _ (xy A s) (fun p => f p.1 p.2)]
  exact sum_congr rfl fun p _ => by rw [bucket_eq,sum_const,smul_eq_mul,mul_comm]

lemma bucket_moment (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) (f : ℕ → ℕ → ℕ) (hz : f 0 0 = 0) :
    bucketSum A s f = ∑ z ∈ repeated A s, f (plain A s z).card (triple A s z).card := by
  rw [bucket_reindex]
  refine sum_subset (filter_subset ..) fun z h h' => ?_
  have eq := xy_zero hv hd hs hs' (fun k => h' (mem_filter.mpr ⟨h,k⟩))
  rw [eq]
  exact hz

lemma bucket_tail (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    bucketSum A s (fun x y => if a ≤ x ∧ b ≤ y then 1 else 0) = tailCount A s a b := by
  rw [bucket_moment hv hd hs hs' _ (by split <;> omega),tailCount,card_filter]

end
end FormalLayers
end

section -- FormalLayers.TailTests
namespace FormalLayers
open Finset

def triangleGraph : Graph := {(0,1),(1,2),(2,0),(3,5),(4,6)}

def zeroGraph : Graph := {(0,6),(1,7),(2,8),(3,9),(4,10),(5,11)}
def oneGraph : Graph := {(0,1),(1,6),(2,7),(3,8),(4,9),(5,10)}
def twoGraph : Graph := {(0,2),(1,3),(2,6),(3,7),(4,8),(5,9)}

end FormalLayers
end

section -- FormalLayers.TailEmbedding
namespace FormalLayers
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n s a b k : ℕ} {A W : Finset (ZMod M)} {c u v : ZMod M}
variable {E : Graph} {I : Finset ℕ} {B : Finset (Finset ℕ)}

structure GraphAt (A : Finset (ZMod M)) (c : ZMod M) (n : ℕ) (E : Graph)
    (f : ℕ → ZMod M) : Prop where
  inside : ∀ i ∈ range n, f i ∈ A
  inj : Set.InjOn f (range n)
  arrows : ∀ e ∈ E, e.1 ∈ range n ∧ step c (f e.1) = f e.2

lemma center_mask (hu : u ∈ W) (he : step c v = u) (hs : W.card + 1 = s) :
    dblStamp v (W.erase u) = (c + W.val.sum,s) := by
  have hh : u ::ₘ (W.erase u).val = W.val := by rw [erase_val,Multiset.cons_erase hu]
  have hc : 0 < W.card := card_pos.mpr ⟨u,hu⟩
  apply Prod.ext
  · change (W.erase u).val.sum + (v+v) = c + W.val.sum
    conv => rhs; rw [← hh,Multiset.sum_cons]
    unfold step at he
    linear_combination he
  · change (W.erase u).card + 2 = s
    rw [card_erase_of_mem hu]
    omega

lemma no_loop (hc : c ∉ A) (hv : v ∈ A) : v ≠ step c v := by
  intro he
  have eq : c = v := by unfold step at he; linear_combination he
  exact hc (eq.symm ▸ hv)

variable {f : ℕ → ZMod M}

lemma GraphAt.sub (h : GraphAt A c n E f) (hi : I ⊆ range n) : I.image f ⊆ A := by
  intro x hx
  obtain ⟨i,hj,rfl⟩ := mem_image.mp hx
  exact h.inside _ (hi hj)

lemma GraphAt.size (h : GraphAt A c n E f) (hi : I ⊆ range n) :
    (I.image f).card = I.card :=
  card_image_of_injOn (h.inj.mono (show (I:Set ℕ) ⊆ range n from hi))

lemma GraphAt.source (h : GraphAt A c n E f) {i : ℕ} (hi : i ∈ inputs E I) :
    i ∈ range n ∧ f i ∈ A ∧ step c (f i) ∈ I.image f := by
  obtain ⟨⟨j,l⟩,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨he,hj⟩ := mem_filter.mp hp
  obtain ⟨hj',e⟩ := h.arrows (j,l) he
  exact ⟨hj',h.inside _ hj',e.symm ▸ mem_image_of_mem f hj⟩

lemma GraphAt.plain (h : GraphAt A c n E f) (hi : I ⊆ range n)
    (hs : I.card + 1 = s) :
    (inputs E I \ I).card ≤ (plain A s (c+(I.image f).val.sum)).card := by
  refine card_le_card_of_injOn f ?_ (h.inj.mono ?_)
  · intro i hx
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hx
    obtain ⟨hr,ha,hu⟩ := h.source hin
    refine plain_iff.mpr ⟨ha,_,(erase_subset ..).trans (h.sub hi),?_,
      center_mask hu rfl (by rw [h.size hi,hs])⟩
    intro hy
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_erase.mp hy).2
    exact hout ((h.inj (hi hj) hr e) ▸ hj)
  · exact fun _ hx => (h.source (mem_sdiff.mp hx).1).1

lemma GraphAt.triple (h : GraphAt A c n E f) (hc : c ∉ A) (hi : I ⊆ range n)
    (hs : I.card + 1 = s) :
    (inputs E I ∩ I).card ≤ (triple A s (c+(I.image f).val.sum)).card := by
  refine card_le_card_of_injOn f ?_ (h.inj.mono ?_)
  · intro i hx
    obtain ⟨hin,hI⟩ := mem_inter.mp hx
    obtain ⟨_,ha,hu⟩ := h.source hin
    exact triple_iff.mpr ⟨ha,_,(erase_subset ..).trans (h.sub hi),
      mem_erase.mpr ⟨no_loop hc ha,mem_image_of_mem f hI⟩,
      center_mask hu rfl (by rw [h.size hi,hs])⟩
  · exact fun _ hx => hi (mem_inter.mp hx).2

variable [NeZero M]

theorem GraphAt.tail (h : GraphAt A c n E f) (board : Board A) (hc : c ∉ A)
    (hw : witnessesTail E n s a b k B) (hpos : 0 < a+b) :
    k ≤ tailCount A s a b := by
  have hv : UniqueSums A := unique_of_valid board.valid
  obtain ⟨hcard,hmem⟩ := hw
  refine hcard.trans (card_le_card_of_injOn (fun I : Finset ℕ => c + (I.image f).val.sum) ?_ ?_)
  · intro I hI
    obtain ⟨hi,hs,ha,hb⟩ := hmem I hI
    have hx := ha.trans (h.plain hi hs)
    have hy := hb.trans (h.triple hc hi hs)
    refine mem_filter.mpr ⟨?_,hx,hy⟩
    have hn : (labels A s (c+(I.image f).val.sum)).Nonempty :=
      card_pos.mp (by rw [labels_card hv]; omega)
    obtain ⟨v,hv'⟩ := hn
    obtain ⟨hv',U,hu,e⟩ := labels_iff.mp hv'
    exact repeated_of_mask hv hv' hu e
  · intro I hI J hJ he
    obtain ⟨hi,hs,_,_⟩ := hmem I hI
    obtain ⟨hj,ht,_,_⟩ := hmem J hJ
    have heq : I.image f = J.image f :=
      same_subset hv (h.sub hi) (h.sub hj) (Prod.ext (add_left_cancel he)
        (show (I.image f).card = (J.image f).card by rw [h.size hi,h.size hj]; omega))
    exact image_injOn_powerset_of_injOn h.inj (mem_powerset.mpr hi) (mem_powerset.mpr hj) heq

end
end FormalLayers
end

section -- FormalLayers.LabelOrder
namespace FormalLayers
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n : ℕ} {A : Finset (ZMod M)} {c v : ZMod M}
variable {E : Graph} {H T L : List (ZMod M)}

def inner (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def outer (A : Finset (ZMod M)) (c : ZMod M) := domain A c \ inner A c

def orderBlock (c : ZMod M) (H T : List (ZMod M)) :=
  H ++ T ++ T.map (step c)

lemma inner_sub (A : Finset (ZMod M)) (c : ZMod M) : inner A c ⊆ domain A c := filter_subset ..

lemma outer_iff : v ∈ outer A c ↔ v ∈ domain A c ∧ step c v ∉ domain A c := by
  simp only [outer,inner,mem_sdiff,mem_filter]
  tauto

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma block_eq (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c) :
    (orderBlock c H T).toFinset = domain A c ∪ (outer A c).image (step c) := by
  have he : (T.map (step c)).toFinset = (outer A c).image (step c) := by
    rw [← hT]
    ext x
    simp
  rw [orderBlock,List.toFinset_append,List.toFinset_append,he,hH,hT,outer,
    union_sdiff_of_subset (inner_sub ..)]

lemma block_data (board : Board A) (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c)
    (ld : H.length = (inner A c).card) (lt : T.length = (outer A c).card) :
    (orderBlock c H T).toFinset ⊆ A ∧
    (orderBlock c H T).toFinset.card = (orderBlock c H T).length := by
  rw [block_eq hH hT]
  constructor
  · apply union_subset (domain_sub ..)
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact (mem_domain.mp (outer_iff.mp hb).1).2
  · have hd : Disjoint (domain A c) ((outer A c).image (step c)) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx'
      exact (outer_iff.mp hb).2 hx
    have hi : Set.InjOn (step c) (outer A c) := by
      intro x hx y hy he
      exact step_inj board (domain_sub A c (outer_iff.mp hx).1)
        (domain_sub A c (outer_iff.mp hy).1) he
    have hc : (outer A c).card + (inner A c).card = (domain A c).card :=
      card_sdiff_add_card_eq_card (inner_sub ..)
    rw [card_union_of_disjoint hd,card_image_of_injOn hi,orderBlock,List.length_append,
      List.length_append,List.length_map,ld,lt]
    omega

def arranged (c : ZMod M) (E : Graph) (L : List (ZMod M)) : Prop :=
  ∀ e ∈ E, e.1 < L.length ∧ e.2 < L.length ∧
    step c (L[e.1]?.getD 0) = L[e.2]?.getD 0

lemma graph_of_list (hA : A.card = n) (hL : L.toFinset ⊆ A)
    (hc : L.toFinset.card = L.length) (hE : arranged c E L) :
    ∃ f, GraphAt A c n E f := by
  let R := (A \ L.toFinset).toList
  let D := L ++ R
  have hD : D.toFinset = A := by
    rw [show D = L ++ (A \ L.toFinset).toList from rfl, List.toFinset_append,
      toList_toFinset,union_sdiff_of_subset hL]
  have hl : D.length = n := by
    rw [show D = L ++ (A \ L.toFinset).toList from rfl,List.length_append,length_toList,
      ← hc,add_comm,card_sdiff_add_card_eq_card hL,hA]
  have hd : D.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(D:Multiset (ZMod M)))).mp
    change D.toFinset.card = D.length
    rw [hD,hl,hA]
  let f := fun i : ℕ => D[i]?.getD 0
  have hf (i : ℕ) (hi : i < D.length) : f i = D[i] := by
    simp [f,List.getElem?_eq_getElem hi]
  have hL' (i : ℕ) (hi : i < L.length) : f i = L[i]?.getD 0 := by
    simp only [f,D,List.getElem?_append_left hi]
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    have hi' : i < D.length := by rw [hl]; exact mem_range.mp hi
    rw [← hD,hf i hi',List.mem_toFinset]
    exact List.getElem_mem hi'
  · intro i hi j hj he
    have hi' : i < D.length := by rw [hl]; exact mem_range.mp hi
    have hj' : j < D.length := by rw [hl]; exact mem_range.mp hj
    rw [hf i hi',hf j hj'] at he
    have h : (⟨i,hi'⟩ : Fin D.length) = ⟨j,hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hd he
    exact congrArg Fin.val h
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := hE e he
    have hh : L.length ≤ n := by rw [← hl,show D = L ++ R from rfl,List.length_append]; omega
    exact ⟨mem_range.mpr (h₁.trans_le hh),by rw [hL' _ h₁,hL' _ h₂,h₃]⟩

lemma graph_of_block (board : Board A) (hA : A.card = n)
    (hH : H.toFinset = inner A c) (hT : T.toFinset = outer A c)
    (ld : H.length = (inner A c).card) (lt : T.length = (outer A c).card)
    (hE : arranged c E (orderBlock c H T)) : ∃ f, GraphAt A c n E f := by
  obtain ⟨hL,hc⟩ := block_data board hH hT ld lt
  exact graph_of_list hA hL hc hE

end
end FormalLayers
end

section -- FormalLayers.TailWitnesses
namespace FormalLayers

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def sevenX : Finset (Finset ℕ) :=
  {{0,5,6},{1,5,6},{2,5,6}}

theorem sevenX_ok : witnessesTail triangleGraph 7 4 3 0 3 sevenX := by
  decide +kernel

def sevenY : Finset (Finset ℕ) :=
  {{0,1,2}}

theorem sevenY_ok : witnessesTail triangleGraph 7 4 0 3 1 sevenY := by
  decide +kernel

def tenA : Finset (Finset ℕ) :=
  {{2,3,8,9},{2,7,8,9},{3,6,8,9},{6,7,8,9}}

theorem tenA_ok : witnessesTail twoGraph 10 5 4 0 4 tenA := by
  decide +kernel

def tenB : Finset (Finset ℕ) :=
  {{2,3,6,8},{2,3,6,9},{2,3,7,8},{2,3,7,9},{2,6,7,8},
   {2,6,7,9},{2,6,8,9},{3,6,7,8},{3,6,7,9},{3,7,8,9}}

theorem tenB_ok : witnessesTail twoGraph 10 5 3 1 10 tenB := by
  decide +kernel

def tenC : Finset (Finset ℕ) :=
  {{0,3,6,8,9},{0,6,7,8,9},{1,2,7,8,9},{1,6,7,8,9},{2,3,6,8,9},
   {2,3,7,8,9},{2,6,7,8,9},{3,6,7,8,9}}

theorem tenC_ok : witnessesTail twoGraph 10 6 4 0 8 tenC := by
  decide +kernel

def twelveZero : Finset (Finset ℕ) :=
  {{0,7,8,9,10},{0,7,8,9,11},{0,7,8,10,11},{0,7,9,10,11},{0,8,9,10,11},
   {1,6,8,9,10},{1,6,8,9,11},{1,6,8,10,11},{1,6,9,10,11},{1,8,9,10,11},
   {2,6,7,9,10},{2,6,7,9,11},{2,6,7,10,11},{2,6,9,10,11},{2,7,9,10,11},
   {3,6,7,8,10},{3,6,7,8,11},{3,6,7,10,11},{3,6,8,10,11},{3,7,8,10,11},
   {4,6,7,8,9},{4,6,7,8,11},{4,6,7,9,11},{4,6,8,9,11},{4,7,8,9,11},
   {5,6,7,8,9},{5,6,7,8,10},{5,6,7,9,10},{5,6,8,9,10},{5,7,8,9,10},
   {6,7,8,9,10},{6,7,8,9,11},{6,7,8,10,11},{6,7,9,10,11},{6,8,9,10,11},
   {7,8,9,10,11}}

theorem twelveZero_ok : witnessesTail zeroGraph 12 6 4 0 36 twelveZero := by
  decide +kernel

def twelveOne : Finset (Finset ℕ) :=
  {{0,6,7,8,9},{0,6,7,8,10},{0,6,7,9,10},{0,6,8,9,10},{0,7,8,9,10},
   {1,2,8,9,10},{1,3,7,9,10},{1,4,7,8,10},{1,5,7,8,9},{1,6,7,8,9},
   {1,6,7,8,10},{1,6,7,9,10},{1,6,8,9,10},{1,7,8,9,10},{1,7,8,9,11},
   {1,7,8,10,11},{1,7,9,10,11},{1,8,9,10,11},{2,6,8,9,10},{3,6,7,9,10},
   {4,6,7,8,10},{5,6,7,8,9},{6,7,8,9,10},{6,7,8,9,11},{6,7,8,10,11},
   {6,7,9,10,11},{6,8,9,10,11},{7,8,9,10,11}}

theorem twelveOne_ok : witnessesTail oneGraph 12 6 4 0 28 twelveOne := by
  decide +kernel

def twelveTwo : Finset (Finset ℕ) :=
  {{0,3,6,8,9},{0,6,7,8,9},{1,2,7,8,9},{1,6,7,8,9},{2,3,6,8,9},
   {2,3,7,8,9},{2,3,8,9,10},{2,3,8,9,11},{2,6,7,8,9},{2,7,8,9,10},
   {2,7,8,9,11},{3,6,7,8,9},{3,6,8,9,10},{3,6,8,9,11},{6,7,8,9,10},
   {6,7,8,9,11}}

theorem twelveTwo_ok : witnessesTail twoGraph 12 6 4 0 16 twelveTwo := by
  decide +kernel

end FormalLayers
end

section -- FormalLayers.Patterns
namespace FormalLayers
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M n p : ℕ} {A : Finset (ZMod M)} {c v : ZMod M}

private lemma listFour {α : Type*} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,u,rfl,hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp hu
  exact ⟨a,b,c,d,rfl⟩

private lemma listSix {α : Type*} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a,b,c,d,e,f] := by
  obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,u,rfl,hu⟩ := List.length_eq_succ_iff.mp ht
  obtain ⟨c,d,e,f,rfl⟩ := listFour hu
  exact ⟨a,b,c,d,e,f,rfl⟩

lemma triangle_order (board : Board A) (hn : A.card = 7) (hs : (domain A c).card = 5)
    (ht : (triangles A c).card = 3)
    (hall : ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c) :
    ∃ f, GraphAt A c 7 triangleGraph f := by
  have heq : inner A c = triangles A c := by
    ext x
    exact ⟨fun h => hall x (mem_filter.mp h).1 (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩⟩
  have hI : (inner A c).card = 3 := heq.symm ▸ ht
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (triangles A c).card by omega)
  obtain ⟨hb,h₁,h₂,h₃,hne⟩ := mem_filter.mp hb
  have hn₂ : step c (step c b) ≠ step c b :=
    fun e => hne (step_inj board (domain_sub A c h₁) (domain_sub A c hb) e)
  have hn₃ : step c (step c b) ≠ b := by
    intro e
    have e' := congrArg (step c) e
    exact hne (e'.symm.trans h₃)
  let H := [b,step c b,step c (step c b)]
  have he : H.toFinset = inner A c := by
    apply eq_of_subset_of_card_le
    · have h₀ : b ∈ inner A c := mem_filter.mpr ⟨hb,h₁⟩
      have h₁' : step c b ∈ inner A c := mem_filter.mpr ⟨h₁,h₂⟩
      have h₂' : step c (step c b) ∈ inner A c := mem_filter.mpr ⟨h₂,by rwa [h₃]⟩
      simp only [H,List.toFinset_cons,List.toFinset_nil]
      exact insert_subset h₀ (insert_subset h₁' (insert_subset h₂' (empty_subset ..)))
    · have hd : H.Nodup := by simp [H,hne.symm,hn₂.symm,hn₃.symm]
      rw [List.toFinset_card_of_nodup hd,hI]
      exact le_rfl
  have ho : (outer A c).toList.length = 2 := by
    rw [length_toList,outer,card_sdiff_of_subset (inner_sub ..),hs,hI]
  refine graph_of_block board hn he (toList_toFinset _) hI.symm (length_toList _) ?_
  obtain ⟨x,y,hxy⟩ := List.length_eq_two.mp ho
  simp [arranged,triangleGraph,orderBlock,H,hxy,h₃]

def pathGraph (p : ℕ) := if p = 0 then zeroGraph else if p = 1 then oneGraph else twoGraph

lemma paths_arranged (c : ZMod M) {H R : List (ZMod M)} (h : H.length = p)
    (hr : R.length = 6 - 2*p) (hp : p ≤ 2) :
    arranged c (pathGraph p) (orderBlock c H (H.map (step c) ++ R)) := by
  interval_cases p
  · have hE := List.length_eq_zero_iff.mp h
    obtain ⟨a,b,d,e,f,g,rfl⟩ := listSix hr
    simp [arranged,orderBlock,hE,pathGraph,zeroGraph]
  · obtain ⟨a,t,rfl,ht⟩ := List.length_eq_succ_iff.mp h
    rw [List.length_eq_zero_iff.mp ht]
    obtain ⟨b,d,e,f,rfl⟩ := listFour hr
    simp [arranged,orderBlock,pathGraph,oneGraph]
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
    obtain ⟨d,e,rfl⟩ := List.length_eq_two.mp hr
    simp [arranged,orderBlock,pathGraph,twoGraph]

lemma paths_order (board : Board A) (hn : A.card = n) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = p) (hp : p ≤ 2) :
    ∃ f, GraphAt A c n (pathGraph p) f := by
  let H := (inner A c).toList
  let D := (inner A c).image (step c)
  let R := (outer A c \ D).toList
  have hd : D ⊆ outer A c := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    exact outer_iff.mpr ⟨hz,hend y hy hz⟩
  have hD : D.card = p := by
    refine (card_image_of_injOn ?_).trans hI
    intro x hx y hy he
    exact step_inj board (domain_sub A c (inner_sub A c hx))
      (domain_sub A c (inner_sub A c hy)) he
  have hR : R.length = 6 - 2*p := by
    rw [show R = (outer A c \ D).toList from rfl,length_toList,card_sdiff_of_subset hd,
      outer,card_sdiff_of_subset (inner_sub ..),hs,hI,hD]
    omega
  have hH : H.length = p := (length_toList _).trans hI
  have hT : (H.map (step c) ++ R).toFinset = outer A c := by
    have e : (H.map (step c)).toFinset = D := by
      ext x
      simp [H,D]
    rw [List.toFinset_append,e,show R = (outer A c \ D).toList from rfl,toList_toFinset,
      union_sdiff_of_subset hd]
  refine graph_of_block board hn (toList_toFinset _) hT (length_toList _) ?_
    (paths_arranged c hH hR hp)
  rw [List.length_append,List.length_map,hH,hR,outer,card_sdiff_of_subset (inner_sub ..),hs,hI]
  omega

variable [NeZero M]

theorem tail_triangle (board : Board A) (hn : A.card = 7) (hs : (domain A c).card = 5)
    (ht : (triangles A c).card = 3)
    (hall : ∀ b ∈ domain A c, step c b ∈ domain A c → b ∈ triangles A c) :
    3 ≤ tailCount A 4 3 0 ∧ 1 ≤ tailCount A 4 0 3 := by
  obtain ⟨_,hg⟩ := triangle_order board hn hs ht hall
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  exact ⟨hg.tail board hc sevenX_ok (by decide),hg.tail board hc sevenY_ok (by decide)⟩

theorem tail_ten (board : Board A) (hn : A.card = 10) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = 2) :
    4 ≤ tailCount A 5 4 0 ∧ 10 ≤ tailCount A 5 3 1 ∧ 8 ≤ tailCount A 6 4 0 := by
  obtain ⟨_,hg⟩ := paths_order board hn hs hend hI le_rfl
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  exact ⟨hg.tail board hc tenA_ok (by decide),hg.tail board hc tenB_ok (by decide),
    hg.tail board hc tenC_ok (by decide)⟩

theorem tail_twelve (board : Board A) (hn : A.card = 12) (hs : (domain A c).card = 6)
    (hend : ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c)
    (hI : (inner A c).card = p) (hp : p ≤ 2) :
    36 ≤ tailCount A 6 4 0 + 10*p := by
  obtain ⟨_,hg⟩ := paths_order board hn hs hend hI hp
  have hc := center_outside board (by omega : 2 ≤ (domain A c).card)
  interval_cases p
  · have h := hg.tail board hc twelveZero_ok (by decide)
    omega
  · have h := hg.tail board hc twelveOne_ok (by decide)
    omega
  · have h := hg.tail board hc twelveTwo_ok (by decide)
    omega

end
end FormalLayers
end

section -- FormalLayers.Normalize
namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)

lemma freqZ_val (A : Finset G) (s : ℕ) (f : ℕ → ℕ → ℕ) :
    freqZ A.card (withLayers A x) s (fun a b => (f a b:ℝ)) =
      (bucketSum A s f:ℝ) / N A.card := by
  simp only [freqZ,withLayers,zValue,bucketSum,Nat.cast_sum,Nat.cast_mul,mul_div_assoc,sum_div]

lemma tailFreq_val (hv : UniqueSums A) (hd : Doubling A) (hs : 2 ≤ s)
    (hs' : s ≤ A.card) {a b : ℕ} (h : 0 < a+b) :
    tailFreq A.card (withLayers A x) s a b = (tailCount A s a b:ℝ)/N A.card := by
  have hh := freqZ_val x A s (fun i j => if a ≤ i ∧ b ≤ j then 1 else 0)
  rw [bucket_tail hv hd hs hs' h] at hh
  simpa only [tailFreq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh

end
end FormalLayers
end

section -- FormalLayers.Concrete
namespace FormalLayers
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {x : Var → ℝ}

lemma raw_seven (board : Board A) (ht : TailCenters A x) (hn : A.card = 7) :
    21*x .tri ≤ (tailCount A 4 3 0:ℝ) ∧ 7*x .tri ≤ (tailCount A 4 0 3:ℝ) := by
  by_cases h : 0 < x .tri
  · obtain ⟨hl,c,hs,htri,hall⟩ := ht.triangle hn h
    obtain ⟨hx,hy⟩ := tail_triangle board hn hs htri hall
    exact ⟨hl.trans (by exact_mod_cast hx),le_trans (show 7*x .tri ≤ 1 by linarith)
      (by exact_mod_cast hy)⟩
  · have hh := le_of_not_gt h
    exact ⟨le_trans (by linarith : 21*x .tri ≤ 0) (by positivity),
      le_trans (by linarith : 7*x .tri ≤ 0) (by positivity)⟩

lemma raw_ten (board : Board A) (he : ExchangeProfile A.card x) (ht : TailCenters A x)
    (hn : A.card = 10) :
    4*H6 A.card x ≤ (tailCount A 5 4 0:ℝ) ∧
    10*H6 A.card x ≤ (tailCount A 5 3 1:ℝ) ∧ 8*H6 A.card x ≤ (tailCount A 6 4 0:ℝ) := by
  by_cases h : 0 < H6 A.card x
  · obtain ⟨c,hs,hend,hi,hH⟩ := ht.six (.inl hn) h
    change ((inner A c).card:ℝ) = _ at hi
    have h₁ := he.pathMin (by omega) (by omega)
    have h₂ := he.pathMax (by omega) (by omega)
    have hh : (A.card:ℝ) = 10 := by exact_mod_cast hn
    rw [hh] at h₁
    have hp : (inner A c).card = 2 := by
      exact_mod_cast (show ((inner A c).card:ℝ) = 2 by linarith)
    obtain ⟨ha,hb,hc⟩ := tail_ten board hn hs hend hp
    rw [hH,mul_one,mul_one,mul_one]
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hc⟩
  · have hh := le_of_not_gt h
    exact ⟨le_trans (by linarith : 4*H6 A.card x ≤ 0) (by positivity),
      le_trans (by linarith : 10*H6 A.card x ≤ 0) (by positivity),
      le_trans (by linarith : 8*H6 A.card x ≤ 0) (by positivity)⟩

lemma raw_twelve (board : Board A) (he : ExchangeProfile A.card x) (ht : TailCenters A x)
    (hn : A.card = 12) :
    36*H6 A.card x - 10*(pairs A.card:ℝ)*singleMatch x 4 ≤ (tailCount A 6 4 0:ℝ) := by
  by_cases h : 0 < H6 A.card x
  · obtain ⟨c,hs,hend,hi,hH⟩ := ht.six (.inr hn) h
    change ((inner A c).card:ℝ) = _ at hi
    have h₂ := he.pathMax (by omega) (by omega)
    have hp : (inner A c).card ≤ 2 := by
      exact_mod_cast (show ((inner A c).card:ℝ) ≤ 2 by linarith)
    have hh := tail_twelve board hn hs hend rfl hp
    rw [hH,mul_one,mul_assoc (10:ℝ),← hi,sub_le_iff_le_add]
    exact_mod_cast hh
  · have hB : 0 ≤ singleMatch x 4 := (he.fracBounds 1 4).1
    have h' : (0:ℝ) ≤ 10*pairs A.card * singleMatch x 4 := by positivity
    have hh : (0:ℝ) ≤ tailCount A 6 4 0 := by positivity
    linarith

theorem concrete_tails (board : Board A) (he : ExchangeProfile A.card x) (ht : TailCenters A x) :
    TailProfile A.card (withLayers A x) where
  tail7x hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_seven board ht hn).1
  tail7y hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_seven board ht hn).2
  tail10a hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_ten board he ht hn).1
  tail10b hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_ten board he ht hn).2.1
  tail10c hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact (raw_ten board he ht hn).2.2
  tail12 hn := by
    rw [tailFreq_val x (unique_of_valid board.valid) board.double (by decide) (by omega)
      (by decide),div_le_div_iff_of_pos_right (N_pos _)]
    exact raw_twelve (x:=x) board he ht hn

theorem exchange_transport (he : ExchangeProfile A.card x)
    (hx : ∀ t r, x (.exchange t r) = exchangeMass A t r) :
    ExchangeProfile A.card (withLayers A x) where
  fracBounds := he.fracBounds
  massBounds := he.massBounds
  exchangeBounds t r := by
    change inUnit (exchangeMass A t r)
    rw [← hx]
    exact he.exchangeBounds t r
  triBounds := he.triBounds
  rank t r h := by
    change exchangeMass A t r = rankValue A.card x t r
    rw [← hx,he.rank t r h]
  total := he.total
  helpers := he.helpers
  orderThree := he.orderThree
  separation := he.separation
  matchTwo := he.matchTwo
  matchThree := he.matchThree
  matchMass := he.matchMass
  missingTwo := he.missingTwo
  missingMass := he.missingMass
  properLimit := he.properLimit
  properSep := he.properSep
  endpoints := he.endpoints
  joint := he.joint
  siblings := he.siblings
  triangle := he.triangle
  isolated := he.isolated
  last := he.last
  domain := he.domain
  five := he.five
  six := he.six
  together := he.together
  small := he.small
  noneSix := he.noneSix
  oneSix := he.oneSix
  excludeFive := he.excludeFive
  pathMin := he.pathMin
  pathMax := he.pathMax
  four := he.four
  three := he.three

theorem concrete_profiles (board : Board A) (hn : 6 ≤ A.card) (hm : M < 2^A.card)
    (he : ExchangeProfile A.card (FormalExchange.profile A))
    (ht : TailCenters A (FormalExchange.profile A)) :
    let y := withLayers A (FormalExchange.profile A)
    ExchangeProfile A.card y ∧ LengthProfile A.card y ∧ TailProfile A.card y := by
  have hm' : Fintype.card (ZMod M) < 2^A.card := by rwa [ZMod.card]
  exact ⟨exchange_transport he (fun _ _ => rfl),
    concrete_lengths _ (unique_of_valid board.valid) board.double hn hm',
    concrete_tails board he ht⟩

end
end FormalLayers
end

end Renneson

theorem solution : type_of% @Renneson.FormalLayers.concrete_profiles := @Renneson.FormalLayers.concrete_profiles
