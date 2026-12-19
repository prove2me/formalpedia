-- Prove2me | solution 1 for MounirSy.DensePerfectRulers
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-19T16:26:06.531426+00:00
-- url     : https://prove2.me/submissions/68bcefcf-bd43-4d95-b571-01f9ef6cf8bd

/-
Dense infinite rulers with prescribed representation functions
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

Simultaneous difference and sum multiplicities on the integers.
See InfiniteRulers.prescribed and positive_side for compatible seeds,
fang_bound for symmetric intervals and perfect_rulers for the
nonnegative integers. The definition of Thick uses arbitrarily large
witnesses to lower bounds on upper limits.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Countable
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 800000

/-! # I. Finite modular blocks, using the construction of Ruzsa -/


noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v p r d g M L e : ℕ}

def atGap (A : Finset ℕ) (d : ℕ) := A.filter (fun a => a+d ∈ A)

def Ruler (A : Finset ℕ) (g : ℕ) : Prop :=
  ∀ d, 0 < d → (atGap A d).card ≤ g

def InfiniteRuler (S : Set ℕ) (g : ℕ) : Prop :=
  ∀ d, 0 < d → ∀ A : Finset ℕ, (∀ a ∈ A, a ∈ S ∧ a+d ∈ S) → A.card ≤ g

def count (S : Set ℕ) (N : ℕ) : ℕ := ((range N).filter (· ∈ S)).card

section Field

variable [Fact p.Prime]

abbrev period (p : ℕ) := p*(p-1)
abbrev Marks (p : ℕ) := (ZMod p)ˣ

instance perNe (p : ℕ) [hp : Fact p.Prime] : NeZero (period p) :=
  ⟨Nat.mul_ne_zero hp.out.ne_zero (by have := hp.out.one_lt; omega)⟩

lemma index_card (p : ℕ) [Fact p.Prime] : Fintype.card (Marks p) = p-1 := ZMod.card_units p

def idx (p : ℕ) [Fact p.Prime] : ZMod (p-1) ≃+ Additive (Marks p) :=
  zmodAddEquivOfGenerator (IsAddCyclic.exists_generator (α:=Additive (Marks p)) |>.choose_spec)
    (by rw [Nat.card_congr (Additive.toMul : Additive (Marks p) ≃ Marks p), Nat.card_eq_fintype_card]; exact index_card p)

def crt (p : ℕ) [h : Fact p.Prime] :
    ZMod (period p) ≃+* ZMod p × ZMod (p-1) :=
  ZMod.chineseRemainder ((Nat.coprime_self_sub_right h.out.one_le).mpr (by simp))

def mark (x : Marks p) : ZMod (period p) :=
  (crt p).symm (x.val, (idx p).symm (Additive.ofMul x))

lemma fst_mark (x : Marks p) : (crt p (mark x)).1 = x.val := by simp [mark]

lemma idx_mark (x : Marks p) : idx p (crt p (mark x)).2 = Additive.ofMul x := by simp [mark]

lemma mark_inj : Function.Injective (mark (p:=p)) := by
  intro x y h
  exact Units.val_injective (by rw [← fst_mark x, ← fst_mark y, h])

lemma mark_sum {x y z w : Marks p} {a b c d : ℕ}
    (h : (a:ZMod (period p)) * mark x + b * mark y = c * mark z + d * mark w) :
    (a:ZMod p)*x.val + b*y.val = c*z.val + d*w.val ∧
    x.val^a * y.val^b = z.val^c * w.val^d := by
  have h1 := congrArg (fun t => (crt p t).1) h
  have h2 := congrArg (fun t => idx p (crt p t).2) h
  constructor
  · simpa only [map_add,map_mul,map_natCast,Prod.fst_add,Prod.fst_mul,Prod.fst_natCast,
      fst_mark] using h1
  · simp only [map_add,map_mul,map_natCast,Prod.snd_add,Prod.snd_mul,Prod.snd_natCast] at h2
    simp only [← nsmul_eq_mul,map_nsmul,idx_mark] at h2
    have h3 := congrArg Additive.toMul h2
    simpa using congrArg Units.val h3

lemma mark_sidon {x y z w : Marks p} (hne : x ≠ y) (h : mark x - mark y = mark z - mark w) :
    x=z ∧ y=w := by
  have he : mark x + mark w = mark z + mark y := sub_eq_sub_iff_add_eq_add.mp h
  obtain ⟨h1,h2⟩ := mark_sum (a:=1) (b:=1) (c:=1) (d:=1) (x:=x) (y:=w) (z:=z) (w:=y)
    (by simpa)
  simp only [Nat.cast_one, one_mul, pow_one] at h1 h2
  have hz : (x.val-y.val)*(x.val-z.val) = 0 := by
    linear_combination x.val*h1 - h2
  have hxz := Units.val_injective (sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun heq => hne (Units.val_injective heq)))))
  subst z
  exact ⟨rfl, Units.val_injective (add_left_cancel h1).symm⟩

end Field

end InfiniteRulers
end


noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v p r d g M L e : ℕ}

variable [Fact p.Prime]

def coord (M : ℕ) (x : Marks p) := (mark x).val % M

def block (p M : ℕ) [Fact p.Prime] := univ.image (coord (p:=p) M)

lemma coord_cast (h : M ∣ period p) (x : Marks p) :
    ZMod.castHom h (ZMod M) (mark x) = (coord M x : ZMod M) := by
  have hc := congrArg (ZMod.castHom h (ZMod M)) (ZMod.natCast_zmod_val (mark x))
  rw [map_natCast] at hc
  rw [← hc, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_mod _ _).symm

lemma proj_inj (h : p ∣ M) : Function.Injective (coord (p:=p) M) := by
  intro x y he
  have h1 := congrArg (· % p) he
  simp only [coord, Nat.mod_mod_of_dvd _ h] at h1
  have f (w : Marks p) : ((mark w).val : ZMod p) = w.val := by
    have hh := congrArg (fun t => (crt p t).1) (ZMod.natCast_zmod_val (mark w))
    simpa only [map_natCast, Prod.fst_natCast, fst_mark] using hh
  exact Units.val_injective (by rw [← f x, ← f y, ZMod.natCast_eq_natCast_iff]; exact h1)

lemma block_card (h : p ∣ M) : (block p M).card = p-1 := by
  rw [block, card_image_of_injective _ (proj_inj h), card_univ, index_card]

lemma block_span (h : 0 < M) : block p M ⊆ range M := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (Nat.mod_lt _ h)

def liftMark (p M a : ℕ) [Fact p.Prime] : Marks p :=
  if h : a ∈ block p M then (mem_image.mp h).choose else 1

lemma lift_spec (h : a ∈ block p M) : coord M (liftMark p M a) = a := by
  rw [liftMark, dif_pos h]
  exact (mem_image.mp h).choose_spec.2

def liftGap (p M d a : ℕ) [Fact p.Prime] : ZMod (period p) :=
  mark (liftMark p M (a+d)) - mark (liftMark p M a)

lemma liftGap_mod (hm : M ∣ period p) (ha : a ∈ atGap (block p M) d) :
    (liftGap p M d a).val % M = d % M := by
  have h := congrArg (ZMod.castHom hm (ZMod M)) (ZMod.natCast_zmod_val (liftGap p M d a))
  rw [map_natCast, liftGap, map_sub, coord_cast, coord_cast, lift_spec (mem_filter.mp ha).2,
    lift_spec (mem_filter.mp ha).1, Nat.cast_add, add_sub_cancel_left,
    ZMod.natCast_eq_natCast_iff] at h
  exact h

lemma block_ruler (hp : 0 < M) (hm : period p = r*M) : Ruler (block p M) r := by
  intro d hd
  suffices (atGap (block p M) d).card ≤ (range r).card by simpa using this
  apply card_le_card_of_injOn (fun a => (liftGap p M d a).val / M)
  · intro a _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hm ▸ (liftGap p M d a).val_lt))
  intro a ha b hb hq
  dsimp at hq
  have he : liftGap p M d a = liftGap p M d b := by
    have hm' : M ∣ period p := by rw [hm]; exact dvd_mul_left _ _
    apply ZMod.val_injective
    rw [← Nat.mod_add_div (liftGap p M d a).val M,
        ← Nat.mod_add_div (liftGap p M d b).val M, hq,
        liftGap_mod hm' ha, liftGap_mod hm' hb]
  have hn : liftMark p M (a+d) ≠ liftMark p M a := by
    intro h
    have ht := congrArg (coord M) h
    rw [lift_spec (mem_filter.mp ha).2, lift_spec (mem_filter.mp ha).1] at ht
    omega
  have he' := congrArg (coord M) (mark_sidon hn he).2
  rwa [lift_spec (mem_filter.mp ha).1, lift_spec (mem_filter.mp hb).1] at he'

end InfiniteRulers
end


noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B : Finset ℕ} {m n t s i j a b k l u v p r d g M L e : ℕ}

def atSum (A : Finset ℕ) (n : ℕ) := A.filter (fun a => 2*a ≤ n ∧ n-a ∈ A)

def SumCap (A : Finset ℕ) (g : ℕ) : Prop :=
  ∀ n, (atSum A n).card ≤ g

def InfiniteSumCap (S : Set ℕ) (g : ℕ) : Prop :=
  ∀ n, ∀ A : Finset ℕ, (∀ a ∈ A, a ∈ S ∧ 2*a ≤ n ∧ n-a ∈ S) → A.card ≤ g

lemma mem_atSum : a ∈ atSum A n ↔ a ∈ A ∧ 2*a ≤ n ∧ n-a ∈ A := by
  simp only [atSum, mem_filter]

lemma mem_atGap : a ∈ atGap A d ↔ a ∈ A ∧ a+d ∈ A := by simp only [atGap, mem_filter]

variable [Fact p.Prime]

def liftSum (p M n a : ℕ) [Fact p.Prime] : ZMod (period p) :=
  mark (liftMark p M a) + mark (liftMark p M (n-a))

lemma liftSum_mod (hm : M ∣ period p) (ha : a ∈ atSum (block p M) n) :
    (liftSum p M n a).val % M = n % M := by
  obtain ⟨ha,hle,hy⟩ := mem_atSum.mp ha
  have h := congrArg (ZMod.castHom hm (ZMod M)) (ZMod.natCast_zmod_val (liftSum p M n a))
  rw [map_natCast, liftSum, map_add, coord_cast, coord_cast, lift_spec ha,
    lift_spec hy, ← Nat.cast_add, Nat.add_sub_of_le (by omega : a ≤ n),
    ZMod.natCast_eq_natCast_iff] at h
  exact h

lemma block_sum (hp : 0 < M) (hm : period p = r*M) : SumCap (block p M) r := by
  intro n
  suffices (atSum (block p M) n).card ≤ (range r).card by simpa using this
  apply card_le_card_of_injOn (fun a => (liftSum p M n a).val / M)
  · intro a _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hm ▸ (liftSum p M n a).val_lt))
  intro a ha b hb hq
  dsimp at hq
  have he : liftSum p M n a = liftSum p M n b := by
    have hm' : M ∣ period p := by rw [hm]; exact dvd_mul_left _ _
    apply ZMod.val_injective
    rw [← Nat.mod_add_div (liftSum p M n a).val M,
        ← Nat.mod_add_div (liftSum p M n b).val M, hq,
        liftSum_mod hm' ha, liftSum_mod hm' hb]
  obtain ⟨ha,hle,hy⟩ := mem_atSum.mp ha
  obtain ⟨hb,hle',hz⟩ := mem_atSum.mp hb
  by_contra hab
  have hn : liftMark p M a ≠ liftMark p M b := by
    intro h
    have ht := congrArg (coord M) h
    rw [lift_spec ha, lift_spec hb] at ht
    exact hab ht
  have h' := congrArg (coord M) (mark_sidon hn (sub_eq_sub_iff_add_eq_add.mpr
    (show mark (liftMark p M a) + mark (liftMark p M (n-a)) =
       mark (liftMark p M (n-b)) + mark (liftMark p M b) by
         rw [add_comm (mark (liftMark p M (n-b)))]
         exact he))).1
  rw [lift_spec ha, lift_spec hz] at h'
  omega

theorem dense_block (hr : 0 < r) (t : ℕ) :
    ∃ p M : ℕ, ∃ B : Finset ℕ, t < p ∧ 1 < p ∧ 0 < M ∧ period p = r*M ∧
        B ⊆ range M ∧ B.card = p-1 ∧ Ruler B r ∧ SumCap B r := by
  obtain ⟨p,hprime,hp,he⟩ := Nat.exists_prime_gt_modEq_one t hr.ne'
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hprime.one_le).mp he.symm
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by
    intro h
    rw [h, Nat.mul_zero] at hw
    have := hprime.one_lt
    omega)
  have hm : period p = r*(p*w) := by unfold period; rw [hw]; ring
  have hm0 : 0 < p*w := Nat.mul_pos hprime.pos hw0
  exact ⟨p,p*w,block p (p*w),hp,hprime.one_lt,hm0,hm,
    block_span hm0,block_card (dvd_mul_right _ _),block_ruler hm0 hm,block_sum hm0 hm⟩

end InfiniteRulers
end

/-! # II. Integer representation counts and translates -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

def delta (A : Finset ℤ) (d : ℤ) := A.filter fun x => x+d ∈ A

def sigma (A : Finset ℤ) (n : ℤ) := A.filter fun x => 2*x ≤ n ∧ n-x ∈ A

lemma md : x ∈ delta A d ↔ x ∈ A ∧ x+d ∈ A := by simp only [delta,mem_filter]
lemma ms : x ∈ sigma A n ↔ x ∈ A ∧ 2*x ≤ n ∧ n-x ∈ A := by simp only [sigma,mem_filter]

lemma delta_mono (h : A ⊆ B) (d : ℤ) : delta A d ⊆ delta B d :=
  fun _ hx => md.mpr ⟨h (md.mp hx).1,h (md.mp hx).2⟩

lemma sigma_mono (h : A ⊆ B) (n : ℤ) : sigma A n ⊆ sigma B n :=
  fun _ hx => ms.mpr ⟨h (ms.mp hx).1,(ms.mp hx).2.1,h (ms.mp hx).2.2⟩

def Caps (A : Finset ℤ) (F H : ℤ → ℕ) : Prop :=
  (∀ d, 0 < d → (delta A d).card ≤ F d) ∧ (∀ n, (sigma A n).card ≤ H n)

def Tail (r : ℕ) (F H : ℤ → ℕ) (L : ℕ) : Prop :=
  (∀ d : ℤ, L < d → r+1 ≤ F d) ∧ (∀ n : ℤ, n < -(L:ℤ) ∨ L < n → r+1 ≤ H n)

def Fits (ray : Prop) (A : Finset ℤ) := ray → ∀ x ∈ A, 0 ≤ x

def Valid (ray : Prop) (F H : ℤ → ℕ) (A : Finset ℤ) := Caps A F H ∧ Fits ray A

def Inside (A : Finset ℤ) (L : ℕ) := ∀ a ∈ A, -(L:ℤ) ≤ a ∧ a ≤ L

lemma find_radius (h : ∃ k, Tail r F H k) (A : Finset ℤ) (m : ℕ) :
    ∃ L ≥ m, Tail r F H L ∧ Inside A L := by
  obtain ⟨k,hk⟩ := h
  refine ⟨m+k+A.sup Int.natAbs, by omega, ⟨?_,?_⟩,?_⟩
  · intro d hd
    exact hk.1 d (by omega)
  · intro n hn
    exact hk.2 n (by omega)
  intro x hx
  have : x.natAbs ≤ A.sup Int.natAbs := le_sup (f:=Int.natAbs) hx
  omega

def embed (D : Finset ℕ) (t : ℤ) := D.image fun x : ℕ => (x:ℤ) + t

lemma me {D : Finset ℕ} (hx : x ∈ embed D z) : z ≤ x ∧ (x-z).toNat ∈ D := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact ⟨by omega,by simpa using ha⟩

lemma me_card (D : Finset ℕ) (z : ℤ) : (embed D z).card = D.card := by
  unfold embed
  apply card_image_of_injective
  intro x y hxy
  dsimp at hxy
  omega

lemma embed_caps {D : Finset ℕ} (hd : Ruler D r) (hs : SumCap D r) (z : ℤ) :
    Caps (embed D z) (fun _ => r) (fun _ => r) := by
  constructor
  · intro d h0
    apply le_trans _ (hd d.toNat (by omega))
    apply card_le_card_of_injOn (fun x : ℤ => (x-z).toNat)
    · intro x hx
      obtain ⟨hx,hy⟩ := md.mp hx
      obtain ⟨h0,h1⟩ := me hx
      refine mem_atGap.mpr ⟨h1,?_⟩
      change (x-z).toNat + d.toNat ∈ D
      rw [show (x-z).toNat + d.toNat = (x+d-z).toNat by omega]
      exact (me hy).2
    intro x hx y hy he
    have := (me (md.mp hx).1).1
    have := (me (md.mp hy).1).1
    dsimp at he
    omega
  intro n
  apply le_trans _ (hs (n-2*z).toNat)
  apply card_le_card_of_injOn (fun x : ℤ => (x-z).toNat)
  · intro x hx
    obtain ⟨hx,hle,hy⟩ := ms.mp hx
    obtain ⟨h0,h1⟩ := me hx
    refine mem_atSum.mpr ⟨h1,by dsimp; omega,?_⟩
    change (n-2*z).toNat - (x-z).toNat ∈ D
    rw [show (n-2*z).toNat - (x-z).toNat = (n-x-z).toNat by omega]
    exact (me hy).2
  intro x hx y hy he
  have := (me (ms.mp hx).1).1
  have := (me (ms.mp hy).1).1
  dsimp at he
  omega

end InfiniteRulers
end

/-! # III. Thinning a block and adjoining it to a finite seed -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

def Clean (B : Finset ℤ) (L : ℕ) : Prop :=
  (∀ x ∈ B, x < -3*(L:ℤ) ∨ 3*(L:ℤ) < x) ∧
  (∀ x ∈ B, ∀ y ∈ B, x < y → x+2*(L:ℤ) < y) ∧
  (∀ x ∈ B, ∀ y ∈ B, x+y < -2*(L:ℤ) ∨ 2*(L:ℤ) < x+y)

def cost (L r : ℕ) := (6*L+1) + 2*L*r + (4*L+1)*r

lemma trim (h : Caps B (fun _ => r) (fun _ => r)) (L : ℕ) :
    ∃ C ⊆ B, B.card ≤ C.card + cost L r ∧ Clean C L := by
  let J := Icc (-3*(L:ℤ)) (3*(L:ℤ))
  let U := Icc (1:ℤ) (2*(L:ℤ))
  let V := Icc (-2*(L:ℤ)) (2*(L:ℤ))
  let D := U.biUnion (delta B)
  let E := V.biUnion (sigma B)
  have hj : J.card = 6*L+1 := by rw [Int.card_Icc]; omega
  have hu : U.card = 2*L := by rw [Int.card_Icc]; omega
  have hv : V.card = 4*L+1 := by rw [Int.card_Icc]; omega
  have hd : D.card ≤ 2*L*r := calc
    D.card ≤ ∑ d ∈ U, (delta B d).card := card_biUnion_le
    _ ≤ U.card • r := sum_le_card_nsmul _ _ _ (fun d hd => h.1 d (mem_Icc.mp hd).1)
    _ = 2*L*r := by rw [hu,smul_eq_mul]
  have he : E.card ≤ (4*L+1)*r := calc
    E.card ≤ ∑ n ∈ V, (sigma B n).card := card_biUnion_le
    _ ≤ V.card • r := sum_le_card_nsmul _ _ _ (fun n _ => h.2 n)
    _ = (4*L+1)*r := by rw [hv,smul_eq_mul]
  let C := B \ (J ∪ D ∪ E)
  refine ⟨C,sdiff_subset,?_,?_,?_,?_⟩
  · have h1 := card_union_le J D
    have h2 := card_union_le (J ∪ D) E
    have h3 : B.card - (J ∪ D ∪ E).card ≤ C.card := le_card_sdiff (J ∪ D ∪ E) B
    unfold cost
    omega
  · intro x hx
    by_contra! hr
    exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_left _ (mem_Icc.mpr hr)))
  · intro x hx y hy hxy
    by_contra! hle
    apply (mem_sdiff.mp hx).2
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨y-x,mem_Icc.mpr (by omega),
      md.mpr ⟨(mem_sdiff.mp hx).1,?_⟩⟩))
    rw [show x+(y-x) = y by ring]
    exact (mem_sdiff.mp hy).1
  have aux (x : ℤ) (hx : x ∈ C) (y : ℤ) (hy : y ∈ C) (hle : x ≤ y) :
      x+y < -2*(L:ℤ) ∨ 2*(L:ℤ) < x+y := by
    by_contra! h1
    apply (mem_sdiff.mp hx).2
    refine mem_union_right _ (mem_biUnion.mpr ⟨x+y,mem_Icc.mpr h1,
      ms.mpr ⟨(mem_sdiff.mp hx).1,by omega,?_⟩⟩)
    rw [add_sub_cancel_left]
    exact (mem_sdiff.mp hy).1
  intro x hx y hy
  rcases le_total x y with h1 | h1
  · exact aux x hx y hy h1
  rw [add_comm x y]
  exact aux y hy x hx h1

lemma close (h : Clean B L) (hx : x ∈ B) (hy : y ∈ B)
    (h₁ : x ≤ y + 2*(L:ℤ)) (h₂ : y ≤ x+2*(L:ℤ)) : x = y := by
  rcases lt_trichotomy x y with ht | ht | ht
  · have := h.2.1 x hx y hy ht
    omega
  · exact ht
  have := h.2.1 y hy x hx ht
  omega

end InfiniteRulers
end


noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

lemma mixed_delta (ha : Inside A L) (hb : Clean B L) (hd : 2*(L:ℤ) < d) :
    (delta (A ∪ B) d \ delta B d).card ≤ 1 := by
  have aux (x : ℤ) (hx : x ∈ delta (A ∪ B) d \ delta B d) :
      (x ∈ A ∧ x+d ∈ B) ∨ (x ∈ B ∧ x+d ∈ A) := by
    simp only [mem_sdiff,md,mem_union] at hx
    rcases hx with ⟨⟨hx|hx,hy|hy⟩,hn⟩
    · have := ha _ hx
      have := ha _ hy
      omega
    · exact .inl ⟨hx,hy⟩
    · exact .inr ⟨hx,hy⟩
    exact (hn ⟨hx,hy⟩).elim
  apply card_le_one.mpr
  intro x hx y hy
  rcases aux x hx with ⟨hx,hx'⟩|⟨hx,hx'⟩ <;> rcases aux y hy with ⟨hy,hy'⟩|⟨hy,hy'⟩
  · have := ha _ hx
    have := ha _ hy
    exact add_right_cancel (close hb hx' hy' (by omega) (by omega))
  · have := ha _ hx
    have := ha _ hy'
    have := hb.2.2 _ hx' _ hy
    omega
  · have := ha _ hx'
    have := ha _ hy
    have := hb.2.2 _ hx _ hy'
    omega
  have := ha _ hx'
  have := ha _ hy'
  exact close hb hx hy (by omega) (by omega)

lemma mixed_sigma (ha : Inside A L) (hb : Clean B L)
    (hn : n < -2*(L:ℤ) ∨ 2*(L:ℤ) < n) :
    (sigma (A ∪ B) n \ sigma B n).card ≤ 1 := by
  have aux (x : ℤ) (hx : x ∈ sigma (A ∪ B) n \ sigma B n) :
      2*x ≤ n ∧ ((x ∈ A ∧ n-x ∈ B) ∨ (x ∈ B ∧ n-x ∈ A)) := by
    simp only [mem_sdiff,ms,mem_union] at hx
    rcases hx with ⟨⟨hx|hx,hle,hy|hy⟩,hz⟩
    · have := ha _ hx
      have := ha _ hy
      omega
    · exact ⟨hle,.inl ⟨hx,hy⟩⟩
    · exact ⟨hle,.inr ⟨hx,hy⟩⟩
    exact (hz ⟨hx,hle,hy⟩).elim
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hlx,hx0⟩ := aux x hx
  obtain ⟨hly,hy0⟩ := aux y hy
  rcases hx0 with ⟨hx,hx'⟩|⟨hx,hx'⟩ <;> rcases hy0 with ⟨hy,hy'⟩|⟨hy,hy'⟩
  · have := ha _ hx
    have := ha _ hy
    have := close hb hx' hy' (by omega) (by omega)
    omega
  · have := ha _ hx
    have := ha _ hy'
    omega
  · have := ha _ hx'
    have := ha _ hy
    omega
  have := ha _ hx'
  have := ha _ hy'
  exact close hb hx hy (by omega) (by omega)

lemma total_le {U V : Finset ℤ} (h : (U \ V).card ≤ 1) (hr : V.card ≤ r) :
    U.card ≤ r+1 := by
  have := le_card_sdiff (s:=V) (t:=U)
  omega

lemma join_caps (ha : Inside A L) (hb : Clean B L) (ht : Tail r F H L)
    (hA : Caps A F H) (hB : Caps B (fun _ => r) (fun _ => r)) : Caps (A ∪ B) F H := by
  constructor
  · intro d hd
    by_cases hd' : 2*(L:ℤ) < d
    · exact le_trans (total_le (mixed_delta ha hb hd') (hB.1 d hd)) (ht.1 _ (by omega))
    apply le_trans _ (hA.1 d hd)
    apply card_le_card
    intro x hx
    simp only [md,mem_union] at hx
    rcases hx with ⟨hx|hx,hy|hy⟩
    · exact md.mpr ⟨hx,hy⟩
    · have := ha _ hx
      have := hb.1 _ hy
      omega
    · have := hb.1 _ hx
      have := ha _ hy
      omega
    have := hb.2.1 _ hx _ hy (by omega)
    omega
  intro n
  by_cases hn : n < -2*(L:ℤ) ∨ 2*(L:ℤ) < n
  · exact le_trans (total_le (mixed_sigma ha hb hn) (hB.2 n)) (ht.2 _ (by omega))
  apply le_trans _ (hA.2 n)
  apply card_le_card
  intro x hx
  simp only [ms,mem_union] at hx
  rcases hx with ⟨hx|hx,hle,hy|hy⟩
  · exact ms.mpr ⟨hx,hle,hy⟩
  · have := ha _ hx
    have := hb.1 _ hy
    omega
  · have := hb.1 _ hx
    have := ha _ hy
    omega
  have := hb.2.2 _ hx _ hy
  omega

end InfiniteRulers
end

/-! # IV. Completing prescribed counts -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

def pairUp (A : Finset ℤ) (u v : ℤ) := A ∪ {u,v}

lemma in_pairUp (ha : Inside A L) (hx : x ∈ pairUp A u v) :
    (x ∈ A ∧ -(L:ℤ) ≤ x ∧ x ≤ L) ∨ x = u ∨ x = v := by
  simp only [pairUp,mem_union,mem_insert,mem_singleton] at hx
  exact hx.imp_left fun h => ⟨h,ha x h⟩

lemma two_bound (a b : ℤ) (h : ∀ x ∈ B, x = a ∨ x = b) : B.card ≤ 2 := by
  have hh : B ⊆ {a,b} := by
    intro x hx
    simpa only [mem_insert,mem_singleton] using h x hx
  exact le_trans (card_le_card hh) (by
    have := card_insert_le a ({b} : Finset ℤ)
    simpa using this)

lemma at_most_extra {U V : Finset ℤ} (a : ℤ) (h₀ : U.card ≤ g)
    (h₁ : U.card < g ∨ ∀ x ∈ V, x ∈ U) (h₂ : ∀ x ∈ V, x ∈ U ∨ x = a) :
    V.card ≤ g := by
  rcases h₁ with ht|ht
  · have hh : V ⊆ insert a U := by
      intro x hx
      exact mem_insert.mpr (h₂ x hx).symm
    exact le_trans (card_le_card hh) ((card_insert_le _ _).trans ht)
  exact (card_le_card ht).trans h₀

lemma add_diff (ha : Inside A L) (ht : Tail r F H L) (hr : 0 < r) (hA : Caps A F H)
    (hu : 10*(L:ℤ)+10 < u) (hz : 0 < z) (hz' : z ≤ L) (hm : (delta A z).card < F z) :
    Caps (pairUp A u (u+z)) F H := by
  constructor
  · intro d hd
    by_cases hh : 2*(L:ℤ) < d
    · have := ht.1 d (by omega)
      apply le_trans _ (show 2 ≤ F d by omega)
      apply two_bound (u-d) (u+z-d)
      intro x hx
      have := in_pairUp ha (md.mp hx).1
      have := in_pairUp ha (md.mp hx).2
      omega
    have aux (x : ℤ) (hx : x ∈ delta (pairUp A u (u+z)) d) :
        x ∈ delta A d ∨ (x = u ∧ d = z) := by
      have := in_pairUp ha (md.mp hx).1
      have := in_pairUp ha (md.mp hx).2
      rw [md]
      by_cases fx : x ∈ A
      · left
        refine ⟨fx,?_⟩
        have := ha _ fx
        rcases in_pairUp ha (md.mp hx).2 with h|h
        · exact h.1
        omega
      right
      rcases in_pairUp ha (md.mp hx).1 with h|h
      · exact (fx h.1).elim
      omega
    apply at_most_extra u (hA.1 d hd)
    · by_cases hdz : d = z
      · exact .inl (hdz.symm ▸ hm)
      exact .inr fun x hx => (aux x hx).resolve_right (fun h => hdz h.2)
    exact fun x hx => (aux x hx).imp_right And.left
  intro n
  by_cases hn : n < -2*(L:ℤ) ∨ 2*(L:ℤ) < n
  · have := ht.2 n (by omega)
    apply le_trans _ (show 2 ≤ H n by omega)
    by_cases hh : n ≤ u+2*(L:ℤ)
    · apply two_bound (n-u) (n-(u+z))
      intro x hx
      have := in_pairUp ha (ms.mp hx).1
      have := in_pairUp ha (ms.mp hx).2.2
      have := (ms.mp hx).2.1
      omega
    apply two_bound u (u+z)
    intro x hx
    have := in_pairUp ha (ms.mp hx).1
    have := in_pairUp ha (ms.mp hx).2.2
    omega
  apply le_trans _ (hA.2 n)
  apply card_le_card
  intro x hx
  obtain ⟨hx,h1,hy⟩ := ms.mp hx
  rcases in_pairUp ha hx with hx|hx <;> rcases in_pairUp ha hy with hy|hy
  · exact ms.mpr ⟨hx.1,h1,hy.1⟩
  all_goals omega

end InfiniteRulers
end


noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

lemma add_sum (ha : Inside A L) (ht : Tail r F H L) (hr : 0 < r) (hA : Caps A F H)
    (hu : 10*(L:ℤ)+10 < u) (hz : -(L:ℤ) ≤ z) (hz' : z ≤ L) (hm : (sigma A z).card < H z) :
    Caps (pairUp A u (z-u)) F H := by
  constructor
  · intro d hd
    by_cases hh : 2*(L:ℤ) < d
    · have := ht.1 d (by omega)
      apply le_trans _ (show 2 ≤ F d by omega)
      apply two_bound (u-d) (z-u)
      intro x hx
      have := in_pairUp ha (md.mp hx).1
      have := in_pairUp ha (md.mp hx).2
      omega
    apply le_trans _ (hA.1 d hd)
    apply card_le_card
    intro x hx
    obtain ⟨hx,hy⟩ := md.mp hx
    rcases in_pairUp ha hx with hx|hx <;> rcases in_pairUp ha hy with hy|hy
    · exact md.mpr ⟨hx.1,hy.1⟩
    all_goals omega
  intro n
  by_cases hn : n < -2*(L:ℤ) ∨ 2*(L:ℤ) < n
  · have := ht.2 n (by omega)
    apply le_trans _ (show 2 ≤ H n by omega)
    apply two_bound (z-u) (n-u)
    intro x hx
    have := in_pairUp ha (ms.mp hx).1
    have := in_pairUp ha (ms.mp hx).2.2
    have := (ms.mp hx).2.1
    omega
  have aux (x : ℤ) (hx : x ∈ sigma (pairUp A u (z-u)) n) :
      x ∈ sigma A n ∨ (x = z-u ∧ n = z) := by
    obtain ⟨hx,h1,hy⟩ := ms.mp hx
    rcases in_pairUp ha hx with hx|hx <;> rcases in_pairUp ha hy with hy|hy
    · exact .inl (ms.mpr ⟨hx.1,h1,hy.1⟩)
    · omega
    · omega
    right
    omega
  apply at_most_extra (z-u) (hA.2 n)
  · by_cases hnz : n = z
    · exact .inl (hnz.symm ▸ hm)
    exact .inr fun x hx => (aux x hx).resolve_right (fun h => hnz h.2)
  exact fun x hx => (aux x hx).imp_right And.left

end InfiniteRulers
end


noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

lemma fill_diff (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Valid ray F H A)
    (hd : 0 < d) (t : ℕ) (ht' : t ≤ F d) :
    ∃ B, A ⊆ B ∧ Valid ray F H B ∧ t ≤ (delta B d).card := by
  induction t with
  | zero => exact ⟨A,Subset.rfl,hA,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨B,hAB,hB,hc⟩ := ih (by omega)
    by_cases h : t+1 ≤ (delta B d).card
    · exact ⟨B,hAB,hB,h⟩
    obtain ⟨L,hdL,hT,ha⟩ := find_radius ht B d.natAbs
    let u : ℤ := 10*L+11
    have hu : 10*(L:ℤ)+10 < u := by unfold u; omega
    let C := pairUp B u (u+d)
    have hBC : B ⊆ C := subset_union_left
    refine ⟨C,hAB.trans hBC,⟨add_diff ha hT hr hB.1 hu hd (by omega) (by omega),?_⟩,?_⟩
    · intro hv x hx
      rcases in_pairUp ha hx with he|he
      · exact hB.2 hv x he.1
      omega
    have hi : delta B d ⊂ delta C d := by
      refine ⟨delta_mono hBC _, fun hsub => ?_⟩
      have hh : u ∈ delta C d := md.mpr ⟨by simp [C,pairUp],by simp [C,pairUp]⟩
      have := ha u (md.mp (hsub hh)).1
      omega
    exact hc.trans_lt (card_lt_card hi)

lemma fill_sum (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Valid ray F H A)
    (hz : ¬ray) (n : ℤ) (t : ℕ) (ht' : t ≤ H n) :
    ∃ B, A ⊆ B ∧ Valid ray F H B ∧ t ≤ (sigma B n).card := by
  induction t with
  | zero => exact ⟨A,Subset.rfl,hA,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨B,hAB,hB,hc⟩ := ih (by omega)
    by_cases h : t+1 ≤ (sigma B n).card
    · exact ⟨B,hAB,hB,h⟩
    obtain ⟨L,hnL,hT,ha⟩ := find_radius ht B n.natAbs
    let u : ℤ := 10*L+11
    have hu : 10*(L:ℤ)+10 < u := by unfold u; omega
    let C := pairUp B u (n-u)
    have hBC : B ⊆ C := subset_union_left
    refine ⟨C,hAB.trans hBC,⟨add_sum ha hT hr hB.1 hu (by omega) (by omega) (by omega),
      fun hh => (hz hh).elim⟩,?_⟩
    have hi : sigma B n ⊂ sigma C n := by
      refine ⟨sigma_mono hBC _, fun hsub => ?_⟩
      have hh : n-u ∈ sigma C n := ms.mpr ⟨by simp [C,pairUp],by omega,by simp [C,pairUp]⟩
      have := ha _ (ms.mp (hsub hh)).1
      omega
    exact hc.trans_lt (card_lt_card hi)

end InfiniteRulers
end

/-! # V. Placing dense blocks -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

def win (a : ℤ) (w N : ℕ) := Ico (a*N) (a*N+((w*N:ℕ):ℤ))

def Peak (B : Finset ℤ) (r : ℕ) (a : ℤ) (w k : ℕ) :=
  ∃ N > k, ∃ D ⊆ B, D ⊆ win a w N ∧ k*(r*w*N) ≤ (k+1)*D.card^2

lemma peak_estimate {p c u q : ℕ} (h : p ≤ c+u) (hp : 2*u ≤ p)
    (hk : 4*k*(2*u+q) ≤ p) (h0 : 1 < p) (hN : q*N ≤ p*p+q) :
    k*(q*N) ≤ (k+1)*c^2 := by
  have h1 : p*p ≤ c*c + 2*u*p := by
    by_cases hc : p ≤ c
    · exact le_trans (Nat.mul_le_mul hc hc) (Nat.le_add_right _ _)
    have h2 := Nat.mul_le_mul_right p h
    have h3 := Nat.mul_le_mul_left c h
    nlinarith [Nat.mul_le_mul_left u (le_of_not_ge hc)]
  have h2 : p*p ≤ 4*(c*c) := by
    have ht : p ≤ 2*c := by omega
    nlinarith [Nat.mul_le_mul ht ht]
  have h3 : 4*(k*(2*u*p+q)) ≤ 4*(c*c) := calc
    _ ≤ 4*k*(2*u+q)*p := by nlinarith [Nat.mul_le_mul_left (4*k*q) (show 1 ≤ p by omega)]
    _ ≤ p*p := Nat.mul_le_mul_right _ hk
    _ ≤ _ := h2
  have h4 : q*N ≤ c*c + (2*u*p+q) := by omega
  nlinarith [Nat.mul_le_mul_left k h4]

lemma place (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Valid ray F H A)
    (a : ℤ) (hw : 0 < w) (ha : ray → 0 ≤ a) (k : ℕ) :
    ∃ B, A ⊆ B ∧ Valid ray F H B ∧ Peak B r a w k := by
  obtain ⟨L,_,hT,hL⟩ := find_radius ht A 0
  let u := cost L r + 1
  obtain ⟨p,M,D,hp,hp',hM,he,hD,hc,hd,hs⟩ :=
    dense_block hr (r*w*k + 2*u + 4*k*(2*u+r*w))
  let Q := M/w+1
  have hl : M < w*Q := by
    have := Nat.mod_add_div M w
    have := Nat.mod_lt M hw
    unfold Q
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hu : w*Q ≤ M+w := by
    have := Nat.mod_add_div M w
    unfold Q
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hN : k < Q := by
    by_contra! hle
    have h1 := Nat.mul_le_mul_left (r*w) hle
    have h2 : p ≤ r*M := by
      rw [← he]
      unfold period
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ p-1 by omega)
    have h3 : r*M ≤ r*w*Q := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hl.le
    omega
  have hbound : r*w*Q ≤ p*p+r*w := calc
    _ = r*(w*Q) := mul_assoc _ _ _
    _ ≤ r*(M+w) := Nat.mul_le_mul_left _ hu
    _ = p*(p-1)+r*w := by rw [Nat.mul_add,← he]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
  obtain ⟨C,hsub,hcard,hclean⟩ := trim (embed_caps hd hs (a*Q)) L
  have hwindow : C ⊆ win a w Q := by
    intro x hx
    obtain ⟨h1,h2⟩ := me (hsub hx)
    have := mem_range.mp (hD h2)
    exact mem_Ico.mpr ⟨h1,by omega⟩
  have hcc : Caps C (fun _ => r) (fun _ => r) := by
    have eb := embed_caps hd hs (a*Q)
    exact ⟨fun d h => (card_le_card (delta_mono hsub d)).trans (eb.1 d h),
      fun n => (card_le_card (sigma_mono hsub n)).trans (eb.2 n)⟩
  refine ⟨A ∪ C,subset_union_left,⟨join_caps hL hclean hT hA.1 hcc,?_⟩,
    Q,hN,C,subset_union_right,hwindow,?_⟩
  · intro hv x hx
    rcases mem_union.mp hx with hx|hx
    · exact hA.2 hv _ hx
    exact le_trans (mul_nonneg (ha hv) (Int.natCast_nonneg Q)) (mem_Ico.mp (hwindow hx)).1
  rw [me_card,hc] at hcard
  exact peak_estimate (u:=u) (by unfold u; omega) (by omega) (by omega) hp' hbound

end InfiniteRulers
end

/-! # VI. A single set meeting countably many requirements -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

abbrev Task := ℤ ⊕ ℤ ⊕ (ℤ × ℕ × ℕ)

def Done (ray : Prop) (F H : ℤ → ℕ) (r : ℕ) (B : Finset ℤ) : Task → Prop
  | .inl d => 0 < d → F d ≤ (delta B d).card
  | .inr (.inl n) => ¬ray → H n ≤ (sigma B n).card
  | .inr (.inr (a,w,k)) => 0 < w → (ray → 0 ≤ a) → Peak B r a w k

lemma one_task (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Valid ray F H A)
    (q : Task) : ∃ B, A ⊆ B ∧ Valid ray F H B ∧ Done ray F H r B q := by
  rcases q with d|n|⟨a,w,k⟩
  · by_cases hd : 0 < d
    · obtain ⟨B,hAB,hB,hc⟩ := fill_diff hr ht hA hd (F d) le_rfl
      exact ⟨B,hAB,hB,fun _ => hc⟩
    exact ⟨A,Subset.rfl,hA,fun h => (hd h).elim⟩
  · by_cases hv : ray
    · exact ⟨A,Subset.rfl,hA,fun h => (h hv).elim⟩
    obtain ⟨B,hAB,hB,hc⟩ := fill_sum hr ht hA hv n (H n) le_rfl
    exact ⟨B,hAB,hB,fun _ => hc⟩
  by_cases hw : 0 < w ∧ (ray → 0 ≤ a)
  · obtain ⟨B,hAB,hB,hc⟩ := place hr ht hA a hw.1 hw.2 k
    exact ⟨B,hAB,hB,fun _ _ => hc⟩
  exact ⟨A,Subset.rfl,hA,fun h1 h2 => (hw ⟨h1,h2⟩).elim⟩

lemma chain (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Valid ray F H A) :
    ∃ f : ℕ → Finset ℤ, f 0 = A ∧ Monotone f ∧ (∀ i, Valid ray F H (f i)) ∧
      ∀ q, ∃ i, Done ray F H r (f i) q := by
  obtain ⟨e,he⟩ := exists_surjective_nat Task
  let V := {B : Finset ℤ // Valid ray F H B}
  have step (i : ℕ) (B : V) : ∃ C : V, B.val ⊆ C.val ∧ Done ray F H r C.val (e i) := by
    obtain ⟨C,hBC,hC,hq⟩ := one_task hr ht B.property (e i)
    exact ⟨⟨C,hC⟩,hBC,hq⟩
  choose nxt hn using step
  let f : ℕ → V := Nat.rec (motive:=fun _ => V) ⟨A,hA⟩ nxt
  refine ⟨fun i => (f i).val,rfl,monotone_nat_of_le_succ ?_,fun i => (f i).property,?_⟩
  · intro i
    exact (hn i (f i)).1
  intro q
  obtain ⟨i,rfl⟩ := he q
  exact ⟨i+1,(hn i (f i)).2⟩

def unionOf (f : ℕ → Finset ℤ) : Set ℤ := {x | ∃ i, x ∈ f i}

lemma common_stage {f : ℕ → Finset ℤ} (hf : Monotone f)
    (hB : ∀ x ∈ B, x ∈ unionOf f) : ∃ i, B ⊆ f i := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert x B _ ih =>
    obtain ⟨i,hi⟩ := hB x (mem_insert_self _ _)
    obtain ⟨j,hj⟩ := ih fun y hy => hB _ (mem_insert_of_mem hy)
    refine ⟨max i j,insert_subset ?_ (hj.trans (hf (le_max_right _ _)))⟩
    exact hf (le_max_left _ _) hi

def GapAt (S : Set ℤ) (d x : ℤ) := x ∈ S ∧ x+d ∈ S
def SumAt (S : Set ℤ) (n x : ℤ) := x ∈ S ∧ 2*x ≤ n ∧ n-x ∈ S

def AtMost (P : ℤ → Prop) (m : ℕ) := ∀ B : Finset ℤ, (∀ x ∈ B, P x) → B.card ≤ m
def Exactly (P : ℤ → Prop) (m : ℕ) := ∃ B : Finset ℤ, B.card = m ∧ ∀ x, x ∈ B ↔ P x

lemma saturate {P : ℤ → Prop} (ht : AtMost P m) (hh : m ≤ B.card) (hp : ∀ x ∈ B, P x) :
    Exactly P m := by
  refine ⟨B,le_antisymm (ht B hp) hh,fun x => ⟨hp x,?_⟩⟩
  intro hx
  have hi : insert x B ⊆ B := by
    have he : B = insert x B := eq_of_subset_of_card_le (subset_insert _ _)
      ((ht _ (by
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact hx
        exact hp _ hy)).trans hh)
    exact he.symm.subset
  exact hi (mem_insert_self _ _)

lemma union_gap {f : ℕ → Finset ℤ} (hf : Monotone f) (h : ∀ i, Caps (f i) F H)
    (hd : 0 < d) : AtMost (GapAt (unionOf f) d) (F d) := by
  intro B hb
  obtain ⟨i,hi⟩ := common_stage hf (B:=B) fun x hx => (hb _ hx).1
  obtain ⟨j,hj⟩ := common_stage hf (B:=B.image (·+d)) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (hb a ha).2)
  apply le_trans _ ((h (max i j)).1 d hd)
  apply card_le_card
  intro x hx
  exact md.mpr ⟨hf (le_max_left _ _) (hi hx),
    hf (le_max_right _ _) (hj (mem_image_of_mem _ hx))⟩

lemma union_sum {f : ℕ → Finset ℤ} (hf : Monotone f) (h : ∀ i, Caps (f i) F H)
    (n : ℤ) : AtMost (SumAt (unionOf f) n) (H n) := by
  intro B hb
  obtain ⟨i,hi⟩ := common_stage hf (B:=B) fun x hx => (hb _ hx).1
  obtain ⟨j,hj⟩ := common_stage hf (B:=B.image (n-·)) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (hb a ha).2.2)
  apply le_trans _ ((h (max i j)).2 n)
  apply card_le_card
  intro x hx
  exact ms.mpr ⟨hf (le_max_left _ _) (hi hx),(hb _ hx).2.1,
    hf (le_max_right _ _) (hj (mem_image_of_mem _ hx))⟩

end InfiniteRulers
end

/-! # VII. Prescribed functions with large upper limits -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

def population (S : Set ℤ) (a : ℤ) (w N : ℕ) :=
  ((win a w N).filter (· ∈ S)).card

def Thick (S : Set ℤ) (r : ℕ) (a : ℤ) (w : ℕ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < Real.sqrt ((r:ℝ)*w) →
    ∀ t : ℕ, ∃ N > t, c * Real.sqrt N < (population S a w N : ℝ)

lemma real_peak {c : ℝ} {q b : ℕ} (hN : 0 < N)
    (hc : c^2 < (q:ℝ)) (hk : c^2/((q:ℝ)-c^2) < (k:ℝ))
    (hp : k*(q*N) ≤ (k+1)*b^2) : c*Real.sqrt N < (b:ℝ) := by
  have h1 := (div_lt_iff₀ (sub_pos.mpr hc)).mp hk
  have h2 : ((k:ℝ)+1)*c^2 < (k:ℝ)*q := by linarith
  have h3 : (k:ℝ)*((q:ℝ)*N) ≤ ((k:ℝ)+1)*(b:ℝ)^2 := by exact_mod_cast hp
  have h4 : (c*Real.sqrt N)^2 < (b:ℝ)^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℝ)+1 by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_assoc]
    exact (mul_lt_mul_of_pos_right h2 (by positivity : 0 < (N:ℝ))).trans_le
      (by rw [mul_assoc]; exact h3)
  nlinarith [Nat.cast_nonneg (α:=ℝ) b]

lemma thick_of_peaks {a : ℤ} {f : ℕ → Finset ℤ} (h : ∀ k, ∃ i, Peak (f i) r a w k) :
    Thick (unionOf f) r a w := by
  intro c h0 hc t
  have hc' := (Real.lt_sqrt h0).mp hc
  have hc'' : c^2 < ((r*w:ℕ):ℝ) := by simpa only [Nat.cast_mul] using hc'
  obtain ⟨s,hs⟩ := exists_nat_gt (c^2/(((r*w:ℕ):ℝ)-c^2))
  obtain ⟨i,N,hN,D,hD,hW,hp⟩ := h (max s t)
  refine ⟨N,by omega,?_⟩
  have hle : D.card ≤ population (unionOf f) a w N := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨hW hx,i,hD hx⟩
  exact lt_of_lt_of_le (real_peak (by omega : 0 < N) hc''
    (hs.trans_le (Nat.cast_le.mpr (le_max_left s t))) hp) (Nat.cast_le.mpr hle)

theorem complete (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Valid ray F H A) :
    ∃ S : Set ℤ, (↑A : Set ℤ) ⊆ S ∧ (ray → ∀ x ∈ S, 0 ≤ x) ∧
      (∀ d, 0 < d → Exactly (GapAt S d) (F d)) ∧
      (∀ n, AtMost (SumAt S n) (H n)) ∧
      (¬ray → ∀ n, Exactly (SumAt S n) (H n)) ∧
      ∀ a w, 0 < w → (ray → 0 ≤ a) → Thick S r a w := by
  obtain ⟨f,hf0,hf,hv,hq⟩ := chain hr ht hA
  have h : ∀ i, Caps (f i) F H := fun i => (hv i).1
  refine ⟨unionOf f,?_,?_,?_,union_sum hf h,?_,?_⟩
  · intro x hx
    exact ⟨0,hf0.symm ▸ (show x ∈ A from hx)⟩
  · rintro h0 x ⟨i,hx⟩
    exact (hv i).2 h0 _ hx
  · intro d hd
    obtain ⟨i,hi⟩ := hq (.inl d)
    apply saturate (union_gap hf h hd) (hi hd)
    intro x hx
    exact ⟨⟨i,(md.mp hx).1⟩,⟨i,(md.mp hx).2⟩⟩
  · intro hz n
    obtain ⟨i,hi⟩ := hq (.inr (.inl n))
    apply saturate (union_sum hf h n) (hi hz)
    intro x hx
    exact ⟨⟨i,(ms.mp hx).1⟩,(ms.mp hx).2.1,⟨i,(ms.mp hx).2.2⟩⟩
  intro a w hw ha
  apply thick_of_peaks
  intro k
  obtain ⟨i,hi⟩ := hq (.inr (.inr (a,w,k)))
  exact ⟨i,hi hw ha⟩

theorem prescribed (hr : 0 < r) (ht : ∃ k, Tail r F H k) (hA : Caps A F H) :
    ∃ S : Set ℤ, (↑A : Set ℤ) ⊆ S ∧
      (∀ d, 0 < d → Exactly (GapAt S d) (F d)) ∧
      (∀ n, Exactly (SumAt S n) (H n)) ∧
      ∀ a w, 0 < w → Thick S r a w := by
  obtain ⟨S,hS,_,hd,_,hs,hp⟩ := complete hr ht
    (show Valid False F H A from ⟨hA,fun hh => hh.elim⟩)
  exact ⟨S,hS,hd,hs id,fun a w hw => hp a w hw (fun hh => hh.elim)⟩

theorem positive_side (hr : 0 < r) (ht : ∃ k, Tail r F H k)
    (hA : Caps A F H) (h0 : ∀ x ∈ A, 0 ≤ x) :
    ∃ S : Set ℤ, (↑A : Set ℤ) ⊆ S ∧ (∀ x ∈ S, 0 ≤ x) ∧
      (∀ d, 0 < d → Exactly (GapAt S d) (F d)) ∧
      (∀ n, AtMost (SumAt S n) (H n)) ∧
      ∀ a w, 0 < w → 0 ≤ a → Thick S r a w := by
  obtain ⟨S,hS,hp,hd,hs,_,hm⟩ := complete hr ht
    (show Valid True F H A from ⟨hA,fun _ => h0⟩)
  exact ⟨S,hS,hp trivial,hd,hs,fun a w hw ha => hm a w hw (fun _ => ha)⟩

end InfiniteRulers
end

/-! # VIII. Symmetric intervals and infinite rulers -/

noncomputable section
namespace InfiniteRulers
open Finset
open scoped Classical

variable {A B C : Finset ℤ} {m t i j k r g M L w N : ℕ}
variable {F H : ℤ → ℕ} {d n x y z u v : ℤ} {ray : Prop}

def ExactRuler (S : Set ℕ) (g : ℕ) : Prop :=
  ∀ d, 0 < d → ∃ D : Finset ℕ, D.card = g ∧ ∀ x, x ∈ D ↔ x ∈ S ∧ x+d ∈ S

lemma transfer_count (S : Set ℤ) (N : ℕ) :
    population S 0 1 N ≤ count {x : ℕ | (x:ℤ) ∈ S} N := by
  unfold population count
  apply card_le_card_of_injOn Int.toNat
  · intro x hx
    obtain ⟨hx,hS⟩ := mem_filter.mp hx
    simp only [win,mem_Ico,zero_mul,one_mul,zero_add] at hx
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    change (x.toNat:ℤ) ∈ S
    rwa [Int.toNat_of_nonneg hx.1]
  intro x hx y hy he
  have h1 := (mem_Ico.mp (mem_filter.mp hx).1).1
  have h2 := (mem_Ico.mp (mem_filter.mp hy).1).1
  rw [zero_mul] at h1 h2
  omega

lemma transfer_gap {S : Set ℤ} (h0 : ∀ x ∈ S, 0 ≤ x)
    (hd : ∀ d, 0 < d → Exactly (GapAt S d) g) :
    ExactRuler {x : ℕ | (x:ℤ) ∈ S} g := by
  intro d hd0
  obtain ⟨B,hB,h⟩ := hd (d:ℤ) (by omega)
  have ha : ∀ x ∈ B, 0 ≤ x := fun x hx => h0 _ ((h x).mp hx).1
  refine ⟨B.image Int.toNat,?_,?_⟩
  · rw [card_image_of_injOn,hB]
    intro x hx y hy he
    have := ha x hx
    have := ha y hy
    omega
  intro x
  change x ∈ B.image Int.toNat ↔ (x:ℤ) ∈ S ∧ ((x+d:ℕ):ℤ) ∈ S
  rw [Nat.cast_add]
  change _ ↔ GapAt S (d:ℤ) (x:ℤ)
  rw [← h (x:ℤ)]
  constructor
  · intro hx
    obtain ⟨y,hy,hx⟩ := mem_image.mp hx
    have := ha y hy
    rwa [show (x:ℤ) = y by omega]
  exact fun hx => mem_image.mpr ⟨x,hx,by simp⟩

lemma exact_le {S : Set ℕ} (h : ExactRuler S g) : InfiniteRuler S g := by
  intro d hd A hA
  obtain ⟨D,hD,hm⟩ := h _ hd
  rw [← hD]
  exact card_le_card fun a ha => (hm a).mpr (hA a ha)

lemma empty_caps (F H : ℤ → ℕ) : Caps ∅ F H := by simp [Caps,delta,sigma]

theorem fang_bound (ht : ∃ k, Tail 1 F H k) :
    ∃ S : Set ℤ, (∀ d, 0 < d → Exactly (GapAt S d) (F d)) ∧
      (∀ n, Exactly (SumAt S n) (H n)) ∧
      ∀ c : ℝ, 0 ≤ c → c < Real.sqrt 2 →
        ∀ t : ℕ, ∃ N > t, c * Real.sqrt N < (population S (-1) 2 N : ℝ) := by
  obtain ⟨S,_,hd,hs,hp⟩ := prescribed Nat.one_pos ht (empty_caps F H)
  refine ⟨S,hd,hs,?_⟩
  simpa only [Thick,Nat.cast_one,Nat.cast_ofNat,one_mul] using hp (-1) 2 (by decide)

theorem perfect_rulers (g : ℕ) (hg : 2 ≤ g) :
    ∃ S : Set ℕ, ExactRuler S g ∧ InfiniteRuler S g ∧ InfiniteSumCap S g ∧
      ∀ c : ℝ, 0 ≤ c → c < Real.sqrt ((g-1:ℕ):ℝ) →
        ∀ t : ℕ, ∃ N > t, c * Real.sqrt N < (count S N : ℝ) := by
  have ht : ∃ k, Tail (g-1) (fun _ => g) (fun _ => g) k :=
    ⟨0,fun _ _ => by dsimp; omega,fun _ _ => by dsimp; omega⟩
  obtain ⟨S,_,h0,hd,hs,hp⟩ := positive_side (by omega) ht (empty_caps _ _) (by simp)
  have he := transfer_gap h0 hd
  refine ⟨_,he,exact_le he,?_,?_⟩
  · intro n D hD
    have h1 := hs (n:ℤ) (D.image (fun x : ℕ => (x:ℤ))) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨hx,hle,hy⟩ := hD a ha
      refine ⟨hx,by omega,?_⟩
      change ((n-a:ℕ):ℤ) ∈ S at hy
      rwa [Nat.cast_sub (by omega : a ≤ n)] at hy)
    rw [card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x:ℤ)) from Int.ofNat_injective)] at h1
    exact h1
  intro c hc hc' t
  obtain ⟨N,hN,hlarge⟩ := hp 0 1 (by decide) le_rfl c hc (by simpa using hc') t
  exact ⟨N,hN,hlarge.trans_le (Nat.cast_le.mpr (transfer_count S N))⟩

end InfiniteRulers
end

theorem solution :
    ∀ g : ℕ, 2 ≤ g → ∃ S : Set ℕ,
      (∀ d : ℕ, 0 < d → ∃ D : Finset ℕ, D.card = g ∧
        ∀ x, x ∈ D ↔ x ∈ S ∧ x+d ∈ S) ∧
      (∀ n : ℕ, ∀ A : Finset ℕ,
        (∀ a ∈ A, a ∈ S ∧ 2*a ≤ n ∧ n-a ∈ S) → A.card ≤ g) ∧
      ∀ c : ℝ, 0 ≤ c → c < Real.sqrt ((g-1:ℕ):ℝ) →
        ∀ t : ℕ, ∃ N > t, ∃ B : Finset ℕ,
          (∀ x, x ∈ B ↔ x < N ∧ x ∈ S) ∧ c * Real.sqrt N < (B.card : ℝ) := by
  classical
  intro g hg
  obtain ⟨S,hD,_,hS,hp⟩ := InfiniteRulers.perfect_rulers g hg
  refine ⟨S,hD,hS,?_⟩
  intro c hc hlt t
  obtain ⟨N,hN,hcount⟩ := hp c hc hlt t
  exact ⟨N,hN,(Finset.range N).filter (· ∈ S),fun x => by simp,hcount⟩
