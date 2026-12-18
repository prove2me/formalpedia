-- Prove2me | solution 1 for OpenProblems.QEDM121.claim
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T11:58:15.636978+00:00
-- url     : https://prove2.me/submissions/9ecf935a-bca7-44ff-9497-79df31b79668

import Mathlib
import Definitions.hex_8a.hex_0b.Def_QED_M121

open OpenProblems.QEDM121

/-! # A constant number of additive bases

For odd primes we use `2 * (p - 1)` labelled bases. The main intermediate
result is `BasisVanishing.annihilator`. We use the packing inequality on
each sublist rather than invoke a matroid packing theorem.

The last step works directly with Boolean finite differences. The first
missing order of a zero-sum indicator would give a common annihilator, and
at the top order translating the indicator leaves the difference unchanged.
-/

/-! The weighted annihilator argument of P. Keevash, arXiv:2612.28575.
We evaluate exterior cochains on lists of covectors. Alternation need not be
assumed: the insertion differential squares to zero on all cochains. -/
namespace BasisVanishing
noncomputable section
open Module
variable {E A R : Type} [DecidableEq E] [CommRing R]

abbrev C (E A R : Type) := List A → Finset E → R
abbrev Op (E A R : Type) [CommRing R] := End R (C E A R)
abbrev Pair (E A R : Type) := C E A R × C E A R

def X (e : E) : Op E A R where
  toFun f l I := if e ∈ I then f l (I.erase e) else 0
  map_add' f g := by funext l I; by_cases h : e ∈ I <;> simp [h]
  map_smul' r f := by funext l I; by_cases h : e ∈ I <;> simp [h]

def del (e : E) : Op E A R where
  toFun f l I := if e ∈ I then 0 else f l (insert e I)
  map_add' f g := by funext l I; by_cases h : e ∈ I <;> simp [h]
  map_smul' r f := by funext l I; by_cases h : e ∈ I <;> simp [h]

def pre (a : A) : Op E A R where
  toFun f l := f (a :: l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq E] in
lemma comm_apply {F G : Op E A R} (h : Commute F G) (f : C E A R) : F (G f) = G (F f) :=
  DFunLike.congr_fun h.eq f

lemma XX (e b : E) : Commute (X e : Op E A R) (X b) := by
  change X e * X b = (X b * X e : Op E A R)
  ext f l I
  simp only [End.mul_apply, X, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : e = b
  · subst b; rfl
  simp [Finset.mem_erase, h, Ne.symm h, Finset.erase_right_comm (a := e) (b := b)]
  split_ifs <;> rfl

lemma XX_zero (e : E) (f : C E A R) : X e (X e f) = 0 := by
  funext l I; simp [X]

lemma delX (e : E) (f : C E A R) : del e (X e f) = f - X e (del e f) := by
  funext l I; by_cases h : e ∈ I <;> simp [del, X, h, Finset.insert_erase]

lemma delX_comm {e b : E} (h : e ≠ b) : Commute (del e : Op E A R) (X b) := by
  change del e * X b = (X b * del e : Op E A R)
  ext f l I
  by_cases he : e ∈ I <;> by_cases hb : b ∈ I <;>
    simp [del, X, h, Ne.symm h, he, hb, Finset.erase_insert_of_ne]

def form (s : Finset E) (u : E → R) : Op E A R := ∑ e ∈ s, u e • X e

lemma comm_form {F : Op E A R} {s : Finset E} (u : E → R)
    (h : ∀ e ∈ s, Commute F (X e)) : Commute F (form s u) :=
  Commute.sum_right _ _ _ fun e he => (h e he).smul_right _

lemma X_form (e : E) (s : Finset E) (u : E → R) : Commute (X e : Op E A R) (form s u) :=
  comm_form _ fun b _ => XX e b

lemma del_form {e : E} {s : Finset E} (he : e ∉ s) (u : E → R) :
    Commute (del e : Op E A R) (form s u) :=
  comm_form _ fun b hb => delX_comm (by rintro rfl; contradiction)

lemma pre_form (a : A) (s : Finset E) (u : E → R) : Commute (pre a : Op E A R) (form s u) :=
  comm_form _ fun _ _ => rfl

lemma form_comm (s t : Finset E) (u v : E → R) :
    Commute (form s u : Op E A R) (form t v) :=
  comm_form _ fun _ _ => (X_form _ _ _).symm

def aux (s : Finset E) (u : A → E → R) : List A → C E A R → Finset E → R
  | [], _ => 0
  | a :: l, f => form s (u a) f l - aux s u l (pre a f)

def D (s : Finset E) (u : A → E → R) : Op E A R where
  toFun f l := aux s u l f
  map_add' f g := by
    funext l
    induction l generalizing f g with
    | nil => simp [aux]
    | cons a l ih => simp only [aux, map_add, Pi.add_apply, ih]; abel
  map_smul' r f := by
    funext l
    induction l generalizing f with
    | nil => simp [aux]
    | cons a l ih => simp only [aux, map_smul, RingHom.id_apply, Pi.smul_apply, ih, smul_sub]

variable (s : Finset E) (u : A → E → R)

@[simp] lemma D_nil (f : C E A R) : D s u f [] = 0 := rfl

lemma pre_D (a : A) (f : C E A R) : pre a (D s u f) = form s (u a) f - D s u (pre a f) := rfl

lemma D_comm (F : Op E A R) (hF : ∀ a, Commute F (form s (u a)))
    (hp : ∀ a, Commute F (pre a)) (hz : ∀ f : C E A R, f [] = 0 → F f [] = 0) :
    Commute F (D s u) := by
  change F * D s u = D s u * F
  apply LinearMap.ext
  intro f
  change F (D s u f) = D s u (F f)
  funext l
  induction l generalizing f with
  | nil => exact hz _ rfl
  | cons a l ih =>
    change pre a (F (D s u f)) l = pre a (D s u (F f)) l
    rw [comm_apply (hp a).symm, pre_D, pre_D, map_sub, comm_apply (hF a),
      comm_apply (hp a).symm, Pi.sub_apply, Pi.sub_apply, ih]

lemma X_D (e : E) : Commute (X e) (D s u) := by
  apply D_comm _ _ _ (fun _ => X_form _ _ _) (fun _ => rfl)
  intro f h; funext I; simp [X, h]

lemma del_D {e : E} (he : e ∉ s) : Commute (del e) (D s u) := by
  apply D_comm _ _ _ (fun _ => del_form he _) (fun _ => rfl)
  intro f h; funext I; simp [del, h]

lemma D_form (t : Finset E) (v : E → R) : Commute (D s u) (form t v) :=
  comm_form _ fun _ _ => (X_D _ _ _).symm

lemma DD (f : C E A R) : D s u (D s u f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change pre a (D s u (D s u f)) l = 0
    rw [pre_D, pre_D, map_sub, comm_apply (D_form s u s (u a)), sub_sub_cancel, ih]
    rfl

lemma D_union {t : Finset E} (h : Disjoint s t) : D (s ∪ t) u = D s u + D t u := by
  apply LinearMap.ext; intro f
  change D (s ∪ t) u f = D s u f + D t u f
  funext l
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    change pre a (D (s ∪ t) u f) l = pre a (D s u f + D t u f) l
    rw [map_add, pre_D, pre_D, pre_D, show (form (s ∪ t) (u a) : Op E A R) =
        form s (u a) + form t (u a) from Finset.sum_union h]
    simp only [LinearMap.add_apply, Pi.add_apply, Pi.sub_apply, ih]; abel

lemma form_pow (v : E → R) (e : E) (he : e ∉ s) (n : ℕ) (f : C E A R) :
    (form (insert e s) v ^ (n+1)) f = (form s v ^ (n+1)) f +
      (((n+1 : ℕ) : R) * v e) • X e ((form s v ^ n) f) := by
  have hs : (form (insert e s) v : Op E A R) = v e • X e + form s v :=
    Finset.sum_insert he
  rw [hs]
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ', End.mul_apply, ih, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      XX_zero, smul_zero, add_zero, map_add, map_smul, comm_apply (X_form _ _ _).symm,
      ← End.mul_apply (form s v), ← pow_succ', ← End.mul_apply (form s v), ← pow_succ']
    push_cast; module

lemma form_nil {p : ℕ} [Fact p.Prime] [CharP R p] (v : E → R) (f : C E A R) :
    (form s v ^ p) f = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [form, zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert e s he ih =>
    have hp := (Fact.out : p.Prime).pos
    have h := form_pow s v e he (p-1) f
    rw [Nat.sub_add_cancel hp, CharP.cast_eq_zero R p, ih, zero_mul, zero_smul, add_zero] at h
    exact h

end

/-! ## Weight projections and the differential

The primary weight of `(l,I)` is `2 |I| + (p-2) length(l)`. The second
component of a pair has an extra shift of `p-2`, so `T` for exponents
`1,p-1` raises weight by `p`. -/

noncomputable section
open Module
variable {E A R : Type} [CommRing R]

def cut (a : ℤ) (u : Finset E → ℤ) (w : ℤ) : Op E A R where
  toFun f l I := if a * l.length + u I = w then f l I else 0
  map_add' _ _ := by funext l I; split <;> simp_all
  map_smul' _ _ := by funext l I; split <;> simp_all

def slice (a : ℤ) (u : Finset E → ℤ) (q w : ℤ) : End R (Pair E A R) :=
  (cut a u w).prodMap (cut a u (w-q))

def Shifts (F : Op E A R) (a : ℤ) (u : Finset E → ℤ) (d : ℤ) : Prop :=
  ∀ (w : ℤ) f, cut a u (w+d) (F f) = F (cut a u w f)

def wt (I : Finset E) : ℤ := 2 * I.card

def H (p : ℕ) (w : ℤ) (f : C E A R) : Prop := cut (p-2 : ℤ) wt w f = f

def HW (p : ℕ) (w : ℤ) (z : Pair E A R) : Prop := slice (p-2 : ℤ) wt (p-2) w z = z

lemma hw_iff {p : ℕ} {w : ℤ} {z : Pair E A R} : HW p w z ↔ H p w z.1 ∧ H p (w-(p-2)) z.2 :=
  Prod.ext_iff

lemma h_iff {p : ℕ} {w : ℤ} {f : C E A R} : H p w f ↔
    ∀ l I, f l I ≠ 0 → (p-2 : ℤ) * l.length + wt I = w := by
  constructor
  · intro h l I hn
    have he := congr_fun (congr_fun h l) I
    by_contra hne
    simp [cut, hne, Ne.symm hn] at he
  · intro h; funext l I
    by_cases he : f l I = 0
    · simp [cut, he]
    · simp [cut, h l I he]

lemma H.add {p : ℕ} {w : ℤ} {f g : C E A R} (hf : H p w f) (hg : H p w g) : H p w (f+g) := by
  unfold H at *; rw [map_add, hf, hg]

lemma H.sub {p : ℕ} {w : ℤ} {f g : C E A R} (hf : H p w f) (hg : H p w g) : H p w (f-g) := by
  unfold H at *; rw [map_sub, hf, hg]

lemma H.smul {p : ℕ} {w : ℤ} {f : C E A R} (hf : H p w f) (r : R) : H p w (r • f) := by
  unfold H at *; rw [map_smul, hf]

lemma HW.sub {p : ℕ} {w : ℤ} {f g : Pair E A R} (hf : HW p w f) (hg : HW p w g) : HW p w (f-g) := by
  unfold HW at *; rw [map_sub, hf, hg]

lemma HW.smul {p : ℕ} {w : ℤ} {f : Pair E A R} (hf : HW p w f) (r : R) : HW p w (r • f) := by
  unfold HW at *; rw [map_smul, hf]

lemma slice_idem (a : ℤ) (u : Finset E → ℤ) (q w : ℤ) (z : Pair E A R) :
    slice a u q w (slice a u q w z) = slice a u q w z := by
  ext <;> simp [slice, cut] <;> tauto

lemma slice_comm (a b : ℤ) (u v : Finset E → ℤ) (q r w k : ℤ) (z : Pair E A R) :
    slice a u q w (slice b v r k z) = slice b v r k (slice a u q w z) := by
  ext <;> simp [slice, cut] <;> split_ifs <;> rfl

lemma cut_pre (a : ℤ) (u : Finset E → ℤ) (w : ℤ) (b : A) (f : C E A R) :
    pre b (cut a u w f) = cut a u (w-a) (pre b f) := by
  funext l I
  simp only [pre, cut, LinearMap.coe_mk, AddHom.coe_mk, List.length_cons, Nat.cast_add,
    Nat.cast_one, mul_add, mul_one]
  split_ifs <;> first | rfl | omega

lemma Shifts.pow {F : Op E A R} {a d : ℤ} {u : Finset E → ℤ} (h : Shifts F a u d) (n : ℕ) :
    Shifts (F ^ n) a u (n*d) := by
  intro w f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply, End.mul_apply, show w + ((n+1 : ℕ) : ℤ) * d = w + n*d + d by
      push_cast; ring, h, ih]

variable [DecidableEq E]

def Adds (s : Finset E) (u : Finset E → ℤ) (d : ℤ) : Prop :=
  ∀ e ∈ s, ∀ I : Finset E, e ∈ I → u I = u (I.erase e) + d

lemma adds_wt (s : Finset E) : Adds s wt 2 := by
  intro e _ I he; unfold wt; have := Finset.card_erase_add_one he; omega

lemma shifts_form {s : Finset E} {u : Finset E → ℤ} {d : ℤ} (h : Adds s u d)
    (a : ℤ) (v : E → R) : Shifts (form s v : Op E A R) a u d := by
  intro w f
  simp only [form, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun e he => congrArg (v e • ·) ?_
  funext l I
  by_cases hI : e ∈ I
  · simp [cut, X, hI, h e he I hI, ← add_assoc]
  · simp [cut, X, hI]

lemma shifts_D {s : Finset E} {u : Finset E → ℤ} {d : ℤ} (h : Adds s u d)
    (a : ℤ) (v : A → E → R) : Shifts (D s v) a u (a+d) := by
  intro w f; funext l
  induction l generalizing w f with
  | nil => funext I; simp [cut]
  | cons b l ih =>
    change pre b (cut a u (w+(a+d)) (D s v f)) l = pre b (D s v (cut a u w f)) l
    rw [cut_pre, pre_D, pre_D, map_sub, show w+(a+d)-a = w+d by omega,
      shifts_form h a, cut_pre, Pi.sub_apply, Pi.sub_apply,
      show cut a u (w+d) (D s v (pre b f)) l = D s v (cut a u (w-a) (pre b f)) l by
        simpa only [show w-a+(a+d) = w+d by omega] using ih (w-a) (pre b f)]

lemma H.del {p : ℕ} {w : ℤ} {f : C E A R} (hf : H p w f) (e : E) :
    H p (w-2) (BasisVanishing.del e f) := by
  rw [h_iff] at hf ⊢
  intro l I hn
  by_cases he : e ∈ I
  · simp [BasisVanishing.del, he] at hn
  · have h := hf l (insert e I) (by simpa [BasisVanishing.del, he] using hn)
    simp only [wt, Finset.card_insert_of_notMem he] at *; omega

lemma H.X {p : ℕ} {w : ℤ} {f : C E A R} (hf : H p w f) (e : E) :
    H p (w+2) (BasisVanishing.X e f) := by
  rw [h_iff] at hf ⊢
  intro l I hn
  by_cases he : e ∈ I
  · have h := hf l (I.erase e) (by simpa [BasisVanishing.X, he] using hn)
    have := Finset.card_erase_add_one he
    unfold wt at *; omega
  · simp [BasisVanishing.X, he] at hn

lemma H.form {p : ℕ} {w : ℤ} {f : C E A R} (hf : H p w f) (s : Finset E) (v : E → R) :
    H p (w+2) (BasisVanishing.form s v f) := by
  unfold H at *; rw [shifts_form (adds_wt s), hf]

section
omit [DecidableEq E]

def T (F L : Op E A R) (j k : ℕ) : End R (Pair E A R) where
  toFun z := (F z.1 + (L ^ k) z.2, (L ^ j) z.1 - F z.2)
  map_add' := by intros; ext <;> simp <;> abel
  map_smul' := by intros; ext <;> simp [smul_add, smul_sub]

lemma T_apply (F L : Op E A R) (j k : ℕ) (z : Pair E A R) :
    T F L j k z = (F z.1 + (L ^ k) z.2, (L ^ j) z.1 - F z.2) := rfl

lemma slice_T {F L : Op E A R} {a q d b : ℤ} {u : Finset E → ℤ} {k : ℕ}
    (hF : Shifts F a u d) (hL : Shifts L a u b) (h₁ : b+q=d) (h₂ : k*b=d+q)
    (w : ℤ) (z : Pair E A R) :
    slice a u q (w+d) (T F L 1 k z) = T F L 1 k (slice a u q w z) := by
  simp only [T_apply, slice, LinearMap.prodMap_apply, pow_one, map_add, map_sub]
  rw [hF w, show w+d-q = w-q+d by omega, hF (w-q), show w-q+d = w+b by omega, hL,
    show w+d = w-q+k*b by omega, hL.pow]

lemma wt_T {p : ℕ} (hp : 2 ≤ p) {F L : Op E A R}
    (hF : Shifts F (p-2) wt p) (hL : Shifts L (p-2) wt 2) (w : ℤ) (z : Pair E A R) :
    slice (p-2) wt (p-2) (w+p) (T F L 1 (p-1) z) = T F L 1 (p-1) (slice (p-2) wt (p-2) w z) :=
  slice_T hF hL (by omega) (by omega) w z

end

lemma D_wt (p : ℕ) (s : Finset E) (u : A → E → R) : Shifts (D s u) (p-2) wt p := by
  simpa only [sub_add_cancel] using shifts_D (adds_wt s) (p-2) u

lemma TT {p : ℕ} [Fact p.Prime] [CharP R p] (s t : Finset E) (u : A → E → R) (v : E → R)
    (z : Pair E A R) : T (D s u) (form t v) 1 (p-1) (T (D s u) (form t v) 1 (p-1) z) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  simp only [T_apply, pow_one, map_add, map_sub, DD, zero_add, sub_zero]
  rw [comm_apply ((D_form s u t v).pow_right _), comm_apply (D_form s u t v),
    ← End.mul_apply (form t v ^ (p-1)) (form t v), ← pow_succ,
    ← End.mul_apply (form t v) (form t v ^ (p-1)),
    ← pow_succ', Nat.sub_add_cancel hp, form_nil t v, form_nil t v]
  simp

end

/-! ## Eliminating an active squarefree variable

We work up to scalar factors from a submonoid. Allowing both complementary
exponents `j,k` to vary closes the elimination induction. -/

noncomputable section
open Module
variable {E A R : Type} [CommRing R]

def Clears (S : Submonoid R) (F : End R (Pair E A R)) (z : Pair E A R) : Prop :=
  ∃ r ∈ S, ∃ b, F b = r • z

lemma Clears.of_eq {S : Submonoid R} {F : End R (Pair E A R)} {z b : Pair E A R}
    (h : F b = z) : Clears S F z := ⟨1, S.one_mem, b, by rwa [one_smul]⟩

/-- Splitting off a variable `x` in the two-periodic complex. The maps back
from the two smaller complexes are diag(1,N) and diag(M,1), where
`N = L + t x`, `M = L - t x`, `t = (j+1) α`. -/
lemma combine {S : Submonoid R} {F B L M N : Op E A R} {t : R} (ht : t ∈ S)
    {j k : ℕ} (hJ : B^(j+1) = L^j * N) (hK : B^(k+1) = L^k * M)
    (hMN : M*N = L^2) (hNM : N*M = L^2) (hFN : Commute F N) (hFM : Commute F M)
    (hLN : Commute L N) (hLM : Commute L M)
    (f g b d : C E A R)
    (hc : Clears S (T F L j (k+2)) (t • f + M b, d))
    (hd : Clears S (T F L (j+2) k) (b, N d - t • g)) :
    Clears S (T F B (j+1) (k+1)) (f,g) := by
  obtain ⟨r, hr, ⟨u,v⟩, h⟩ := hc
  obtain ⟨s, hs, ⟨x,y⟩, h'⟩ := hd
  have h₁ : T F B (j+1) (k+1) (u, N v) = (r • (t • f + M b), r • N d) := by
    have e := congrArg (fun z : Pair E A R => (z.1, N z.2)) h
    simp only [T_apply, Prod.smul_fst, Prod.smul_snd, map_smul, map_sub] at e ⊢
    rw [hJ, hK, ← End.mul_apply (L^k * M) N, mul_assoc, hMN, ← pow_add, End.mul_apply, comm_apply hFN,
      comm_apply (hLN.pow_left j)]
    exact e
  have h₂ : T F B (j+1) (k+1) (M x, y) = (s • M b, s • (N d - t • g)) := by
    have e := congrArg (fun z : Pair E A R => (M z.1, z.2)) h'
    simp only [T_apply, Prod.smul_fst, Prod.smul_snd, map_smul, map_add] at e ⊢
    rw [hJ, hK, ← End.mul_apply (L^j * N) M, mul_assoc, hNM, ← pow_add, End.mul_apply, comm_apply hFM,
      comm_apply (hLM.pow_left k)]
    exact e
  refine ⟨s*r*t, S.mul_mem (S.mul_mem hs hr) ht, s • (u, N v) - r • (M x, y), ?_⟩
  rw [map_sub, map_smul, map_smul, h₁, h₂]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub] <;> module

lemma split_cycle {F B L M N δ : Op E A R} {t : R} {j k : ℕ}
    (hJ : B^(j+1) = L^j * N) (hK : B^(k+1) = L^k * M)
    (hMN : M*N = L^2) (hNM : N*M = L^2) (hFN : Commute F N) (hFM : Commute F M)
    (hLN : Commute L N) (hLM : Commute L M) (hδF : Commute F δ) (hδL : Commute δ L)
    (hδN : ∀ x, δ (N x) = t • x + M (δ x)) (hδM : ∀ x, δ (M x) = N (δ x) - t • x)
    (f g : C E A R) (hz : T F B (j+1) (k+1) (f,g) = 0) :
    T F L j (k+2) (t • f + M (δ f), δ g) = 0 ∧
    T F L (j+2) k (δ f, N (δ g) - t • g) = 0 := by
  simp only [T_apply, Prod.mk_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, hJ, hK,
    End.mul_apply] at hz
  have hf : F (δ f) = -(L^k) (N (δ g) - t • g) := by
    rw [comm_apply hδF, hz.1, map_neg, comm_apply (hδL.pow_right k), hδM]
  have hg : F (δ g) = (L^j) (t • f + M (δ f)) := by
    rw [comm_apply hδF, ← hz.2, comm_apply (hδL.pow_right j), hδN]
  simp only [T_apply, Prod.mk_eq_zero, map_add F, map_sub F, map_smul F, comm_apply hFM,
    comm_apply hFN, hf, hg, hz.1, ← hz.2, sub_self, neg_add_cancel, and_true, true_and]
  constructor
  · rw [map_neg, comm_apply (hLM.pow_left k).symm, map_sub M, map_smul M,
      ← End.mul_apply M N, hMN, pow_add, End.mul_apply]
    simp only [map_sub, map_smul, smul_neg]; abel
  · rw [comm_apply (hLN.pow_left j).symm, map_add N, map_smul N,
      ← End.mul_apply N M, hNM, pow_add, End.mul_apply]
    simp only [map_add, map_smul]; abel

variable [DecidableEq E]

lemma pert_pow {e : E} {s : Finset E} (he : e ∉ s) (v : E → R) (n : ℕ) :
    (form (insert e s) v : Op E A R)^(n+1) =
      form s v ^ n * (form s v + (((n+1 : ℕ) : R) * v e) • X e) := by
  apply LinearMap.ext; intro f
  rw [form_pow s v e he, pow_succ, End.mul_apply, End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, comm_apply ((X_form e s v).pow_right n).symm]

set_option maxHeartbeats 1200000 in
lemma peel {p : ℕ} [CharP R p] (S : Submonoid R) (i : Finset E) (u : A → E → R)
    (v : E → R) (b : ℤ)
    (base : ∀ w < b, ∀ f, H p w f → D i u f = 0 → ∃ a, D i u a = f)
    (s : Finset E) (hi : Disjoint s i)
    (hs : ∀ e ∈ s, ∀ j : ℕ, 0 < j → j < p → (j : R) * v e ∈ S)
    (j k : ℕ) (hjk : j+k = p) (w : ℤ) (hw : w+j-1 < s.card+b)
    (f g : C E A R) (hf : H p w f) (hg : H p (w+j-k) g)
    (hz : T (D i u) (form s v) j k (f,g) = 0) :
    Clears S (T (D i u) (form s v) j k) (f,g) := by
  induction s using Finset.induction_on generalizing j k w f g
  all_goals
    cases j
    · simp only [T_apply, Prod.mk_eq_zero, pow_zero, End.one_apply, sub_eq_zero] at hz
      apply Clears.of_eq (b := (g,0))
      simp [T_apply, hz.2]
    cases k
    · simp only [T_apply, Prod.mk_eq_zero, pow_zero, End.one_apply, add_eq_zero_iff_eq_neg] at hz
      apply Clears.of_eq (b := (0,f))
      simp [T_apply, hz.1]
  case empty.succ.succ j k =>
    simp only [Finset.card_empty, Nat.cast_zero] at hw
    simp [T_apply, form] at hz
    obtain ⟨a, ha⟩ := base w (by omega) f hf hz.1
    obtain ⟨c, hc⟩ := base _ (by omega) g hg hz.2
    apply Clears.of_eq (b := (a,-c))
    simp [T_apply, form, ha, hc]
  case insert.succ.succ e s he ih j k =>
    let L : Op E A R := form s v
    let t := ((j.succ : ℕ) : R) * v e
    let N := L + t • X e
    let M := L - t • X e
    have ht : t ∈ S := hs e (Finset.mem_insert_self _ _) j.succ (by omega) (by omega)
    have hk : ((k.succ : ℕ) : R) * v e = -t := by
      have h : (k.succ : R) + (j.succ : R) = 0 := by
        rw [← Nat.cast_add, add_comm, hjk, CharP.cast_eq_zero R p]
      rw [eq_neg_of_add_eq_zero_left h, neg_mul]
    have hJ : (form (insert e s) v : Op E A R) ^ j.succ = L^j * N := pert_pow he v j
    have hK : (form (insert e s) v : Op E A R) ^ k.succ = L^k * M := by
      rw [pert_pow he v k, hk]
      apply LinearMap.ext; intro x
      simp [M, L, sub_eq_add_neg]
    have hie : e ∉ i := Finset.disjoint_left.mp hi (Finset.mem_insert_self _ _)
    have hsi : Disjoint s i := Disjoint.mono_left (Finset.subset_insert _ _) hi
    have hX : Commute L (X e) := (X_form e s v).symm
    have hLN : Commute L N := (Commute.refl _).add_right (hX.smul_right _)
    have hLM : Commute L M := (Commute.refl _).sub_right (hX.smul_right _)
    have hFN : Commute (D i u) N := (D_form i u s v).add_right ((X_D i u e).symm.smul_right _)
    have hFM : Commute (D i u) M := (D_form i u s v).sub_right ((X_D i u e).symm.smul_right _)
    have hMN : M*N = L^2 := by
      apply LinearMap.ext; intro x
      simp only [M, N, End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_smul, XX_zero, smul_zero, sub_zero, comm_apply hX, sq, sub_add_cancel]
    have hNM : N*M = L^2 := by
      apply LinearMap.ext; intro x
      simp only [M, N, End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_sub, map_smul, XX_zero, smul_zero, add_zero, comm_apply hX, sq, add_sub_cancel_right]
    have hδN : ∀ x, del e (N x) = t • x + M (del e x) := by
      intro x
      simp only [M, N, L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_smul, delX, comm_apply (del_form he v), smul_sub]; abel
    have hδM : ∀ x, del e (M x) = N (del e x) - t • x := by
      intro x
      simp only [M, N, L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_sub, map_smul, delX, comm_apply (del_form he v), smul_sub]; abel
    obtain ⟨hc,hd⟩ := split_cycle hJ hK hMN hNM hFN hFM hLN hLM (del_D i u hie).symm
      (del_form he v) hδN hδM f g hz
    rw [Finset.card_insert_of_notMem he] at hw
    specialize ih hsi (fun a ha => hs a (Finset.mem_insert_of_mem ha))
    apply combine ht hJ hK hMN hNM hFN hFM hLN hLM f g (del e f) (del e g)
    · refine ih j (k+2) (by omega) w (by omega) _ _ ?_ ?_ hc
      · have h₁ := ((hf.del e).form s v).sub (((hf.del e).X e).smul t)
        rw [sub_add_cancel] at h₁
        exact (hf.smul t).add h₁
      · convert hg.del e using 1; omega
    · refine ih (j+2) k (by omega) (w-2) (by omega) _ _ (hf.del e) ?_ hd
      have h₁ := ((hg.del e).form s v).add (((hg.del e).X e).smul t)
      rw [sub_add_cancel] at h₁
      rw [show w - 2 + ((j+2 : ℕ) : ℤ) - k = w + ((j+1 : ℕ) : ℤ) - ((k+1 : ℕ) : ℤ) by omega]
      exact h₁.sub (hg.smul t)

end

/-! ## Restoring the omitted terms of the differential

Filter by exterior length minus inactive degree. The omitted part increases
this filtration by one, so cancellation of the lowest component terminates. -/

noncomputable section
open Module
variable {E A R : Type} [CommRing R] [DecidableEq E]

/-- Exterior length minus degree in the inactive variables. -/
def negDeg (i I : Finset E) : ℤ := -(I ∩ i).card

lemma inactive (i : Finset E) : Adds i (negDeg i) (-1) := by
  intro e he I hI
  have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hI,he⟩)
  unfold negDeg; rw [Finset.erase_inter]; omega

lemma active {s i : Finset E} (hi : Disjoint s i) : Adds s (negDeg i) 0 := by
  intro e he I _
  have h : e ∉ I ∩ i := fun h => Finset.disjoint_left.mp hi he (Finset.mem_inter.mp h).2
  simp [negDeg, Finset.erase_inter, Finset.erase_eq_of_notMem h]

abbrev part (i : Finset E) (k : ℤ) : End R (Pair E A R) := slice 1 (negDeg i) 0 k

def diag (F : Op E A R) : End R (Pair E A R) := F.prodMap (-F)

lemma part_T (i s : Finset E) (hi : Disjoint s i) (u : A → E → R) (v : E → R)
    (r : ℕ) (k : ℤ) (z : Pair E A R) :
    part i k (T (D (i ∪ s) u) (form s v) 1 r z) =
      T (D i u) (form s v) 1 r (part i k z) + diag (D s u) (part i (k-1) z) := by
  have h : T (D (i ∪ s) u) (form s v) 1 r z =
      T (D i u) (form s v) 1 r z + diag (D s u) z := by
    rw [D_union i u hi.symm]; apply Prod.ext <;> simp [T_apply, diag] <;> abel
  have h₁ : Shifts (D i u) 1 (negDeg i) 0 := by simpa using shifts_D (inactive i) 1 u
  have h₂ := slice_T (k := r) (q := 0) h₁ (shifts_form (active hi) 1 v) rfl (by simp) k z
  have h₃ := shifts_D (active hi) 1 u (k-1)
  simp only [add_zero, sub_add_cancel] at h₂ h₃
  rw [h, map_add, h₂]
  simp only [part, slice, LinearMap.prodMap_apply, diag, LinearMap.neg_apply, sub_zero, map_neg, h₃]

lemma part_part (i : Finset E) (k l : ℤ) (z : Pair E A R) :
    part i l (part i k z) = if l = k then part i k z else 0 := by
  by_cases h : l = k
  · subst l; rw [if_pos rfl]; exact slice_idem _ _ _ _ _
  rw [if_neg h]; ext <;> simp [part, slice, cut] <;> grind

lemma part_low (i : Finset E) (z : Pair E A R) (k : ℤ) (hk : k < -(i.card : ℤ)) : part i k z = 0 := by
  have h : ∀ (l : List A) (I : Finset E), (l.length : ℤ) + negDeg i I ≠ k := by
    intro l I; have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := i))
    unfold negDeg; omega
  ext <;> simp [part, slice, cut, h]

lemma zero_of_parts {p : ℕ} (hp : 3 ≤ p) (i : Finset E) {w : ℤ} (z : Pair E A R)
    (hw : HW p w z) (h : ∀ k ≤ w, part i k z = 0) : z = 0 := by
  have bound (l : List A) (I : Finset E) (hle : (p-2 : ℤ)*l.length + wt I ≤ w) :
      z.1 l I = 0 ∧ z.2 l I = 0 := by
    have h₁ : (1 : ℤ) * l.length ≤ (p-2 : ℤ)*l.length :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have h₂ := h ((l.length : ℤ) + negDeg i I) (by unfold negDeg; unfold wt at hle; omega)
    have a := congrArg (fun x : Pair E A R => (x.1 l I, x.2 l I)) h₂
    simpa [part, slice, cut] using a
  rw [hw_iff, h_iff, h_iff] at hw
  apply Prod.ext <;> funext l I
  · by_contra hn; exact hn (bound l I (hw.1 l I hn).le).1
  · by_contra hn; exact hn (bound l I (by have := hw.2 l I hn; omega)).2

lemma part_weight {p : ℕ} {w : ℤ} {z : Pair E A R} (hw : HW p w z) (i : Finset E) (k : ℤ) :
    HW p w (part i k z) := by unfold HW part at *; rw [slice_comm, hw]

set_option maxHeartbeats 800000 in
lemma filtered {p : ℕ} [Fact p.Prime] [CharP R p] (hp : 3 ≤ p)
    (S : Submonoid R) (i s : Finset E) (hi : Disjoint s i) (u : A → E → R) (v : E → R)
    (hs : ∀ e ∈ s, ∀ j : ℕ, 0 < j → j < p → (j : R) * v e ∈ S)
    (b w : ℤ) (hw : w < s.card + b)
    (base : ∀ x < b, ∀ f, H p x f → D i u f = 0 → ∃ a, D i u a = f)
    (z : Pair E A R) (hwz : HW p w z) (hz : T (D (i ∪ s) u) (form s v) 1 (p-1) z = 0) :
    Clears S (T (D (i ∪ s) u) (form s v) 1 (p-1)) z := by
  let F := T (D (i ∪ s) u) (form s v) 1 (p-1)
  let G := T (D i u) (form s v) 1 (p-1)
  suffices aux : ∀ n : ℕ, ∀ k : ℤ, w < k+n → ∀ z, HW p w z → F z = 0 →
      (∀ l < k, part i l z = 0) → Clears S F z by
    exact aux (w+i.card+1).toNat (-i.card) (by omega) z hwz hz (part_low i z)
  intro n; induction n with
  | zero =>
    intro k hk z hzw _ hl
    rw [zero_of_parts hp i z hzw (fun l h => hl l (by omega))]
    exact Clears.of_eq (map_zero F)
  | succ n ih =>
    intro k hk z hzw hz hl
    have hc := part_T i s hi u v (p-1) k z
    change part i k (F z) = G _ + _ at hc
    rw [hz, map_zero, hl (k-1) (by omega), map_zero, add_zero] at hc
    have ht := hw_iff.mp (part_weight hzw i k)
    obtain ⟨r,hr,c,hc'⟩ := peel S i u v b base s hi hs 1 (p-1) (by omega) w (by omega)
      (part i k z).1 (part i k z).2 ht.1 (by convert ht.2 using 1; omega) hc.symm
    change T (D i u) (form s v) 1 (p-1) c = r • slice 1 (negDeg i) 0 k z at hc'
    let a := slice (p-2) wt (p-2) (w-p) (part i k c)
    have ha : part i k a = a := by
      unfold a part; rw [slice_comm, slice_idem]
    have ha' : HW p (w-p) a := slice_idem _ _ _ _ _
    have hdeg (t : Finset E) (x : Pair E A R) :
        slice (p-2) wt (p-2) w (T (D t u) (form s v) 1 (p-1) x) =
          T (D t u) (form s v) 1 (p-1) (slice (p-2) wt (p-2) (w-p) x) := by
      simpa only [sub_add_cancel] using wt_T (p := p) (by omega) (D_wt p t u)
        (shifts_form (adds_wt s) _ v) (w-p) x
    have hGa : G a = r • part i k z := by
      have h₁ : Shifts (D i u) 1 (negDeg i) 0 := by simpa using shifts_D (inactive i) 1 u
      have h₂ := slice_T (k := p-1) (q := 0) h₁ (shifts_form (active hi) 1 v) rfl (by simp) k c
      rw [add_zero] at h₂
      unfold G a part
      rw [← hdeg, ← h₂, hc', map_smul, slice_idem, map_smul, slice_comm, show
        slice (p-2) wt (p-2) w z = z from hzw]
    have hFa : HW p w (F a) := by
      unfold HW F; rw [hdeg, show slice (p-2) wt (p-2) (w-p) a = a from ha']
    have ht' : F (r • z - F a) = 0 := by
      rw [map_sub, map_smul, hz, TT, smul_zero, sub_zero]
    have hlow : ∀ l < k+1, part i l (r • z - F a) = 0 := by
      intro l h
      have hsupp (j : ℤ) (hj : j < k) : part i j a = 0 := by
        rw [← ha, part_part, if_neg hj.ne]
      rw [map_sub, map_smul, part_T _ _ hi, hsupp (l-1) (by omega), map_zero, add_zero]
      rcases (show l ≤ k by omega).eq_or_lt with rfl | hlt
      · rw [ha, hGa, sub_self]
      · rw [hsupp _ hlt, hl _ hlt, map_zero, smul_zero, sub_zero]
    obtain ⟨t, ht, d, hd⟩ := ih (k+1) (by omega) _ ((hzw.smul r).sub hFa) ht' hlow
    refine ⟨t*r, S.mul_mem ht hr, d + t • a, ?_⟩
    rw [map_add, hd, map_smul, smul_sub, sub_add_cancel, mul_smul]

end

/-! ## Change of coefficients and cancellation of a parameter -/

noncomputable section
open Module
variable {E A R R' : Type} [CommRing R] [CommRing R']

def pushC (φ : R →+* R') : C E A R →+ C E A R' where
  toFun f l I := φ (f l I)
  map_add' _ _ := by funext l I; simp
  map_zero' := by funext l I; simp

def pushP (φ : R →+* R') : Pair E A R →+ Pair E A R' :=
  (pushC φ).prodMap (pushC φ)

lemma push_smul (φ : R →+* R') (r : R) (z : Pair E A R) :
    pushP φ (r • z) = φ r • pushP φ z := by ext <;> simp [pushP, pushC]

lemma HW.push {p : ℕ} {w : ℤ} {z : Pair E A R} (h : HW p w z) (φ : R →+* R') :
    HW p w (pushP φ z) := by
  unfold HW at *
  conv => rhs; rw [← h]
  ext <;> simp [slice, cut, pushP, pushC, apply_ite φ]

lemma factorC {φ : R →+* R} {y : R} (h : ∀ x, y ∣ x - φ x) (f : C E A R) :
    ∃ g, f - pushC φ f = y • g := by
  choose g hg using fun l I => h (f l I)
  exact ⟨g, by funext l I; exact hg l I⟩

lemma factorP {φ : R →+* R} {y : R} (h : ∀ x, y ∣ x - φ x) (z : Pair E A R) :
    ∃ b, z - pushP φ z = y • b := by
  obtain ⟨f,hf⟩ := factorC h z.1
  obtain ⟨g,hg⟩ := factorC h z.2
  exact ⟨(f,g), Prod.ext hf hg⟩

variable [DecidableEq E] (φ : R →+* R') (s : Finset E)

lemma push_form {v : E → R} {v' : E → R'} (hv : ∀ e, φ (v e) = v' e) (f : C E A R) :
    pushC φ (form s v f) = form s v' (pushC φ f) := by
  simp only [form, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  funext l I; by_cases h : e ∈ I <;> simp [X, pushC, h, hv]

lemma push_pow {v : E → R} {v' : E → R'} (hv : ∀ e, φ (v e) = v' e) (k : ℕ) (f : C E A R) :
    pushC φ ((form s v ^ k) f) = (form s v' ^ k) (pushC φ f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ' (form s v'), End.mul_apply, End.mul_apply, push_form φ s hv, ih]

lemma push_D {u : A → E → R} {u' : A → E → R'} (hu : ∀ a e, φ (u a e) = u' a e) (f : C E A R) :
    pushC φ (D s u f) = D s u' (pushC φ f) := by
  funext l
  induction l generalizing f with
  | nil => funext I; simp [pushC]
  | cons a l ih =>
    change pushC φ (pre a (D s u f)) l = pre a (D s u' (pushC φ f)) l
    rw [pre_D, pre_D, map_sub, push_form φ s (hu a), Pi.sub_apply, Pi.sub_apply, ih]
    rfl

abbrev differential (p : ℕ) (t : Finset E) (u : A → E → R) (v : E → R) :=
  T (D t u) (form t v) 1 (p-1)

lemma push_T {u : A → E → R} {u' : A → E → R'} (hu : ∀ a e, φ (u a e) = u' a e)
    {v : E → R} {v' : E → R'} (hv : ∀ e, φ (v e) = v' e) (p : ℕ) (z : Pair E A R) :
    pushP φ (differential p s u v z) = differential p s u' v' (pushP φ z) := by
  have he (x : Pair E A R) : pushP φ x = (pushC φ x.1, pushC φ x.2) := rfl
  simp only [differential, T_apply, he, map_add, map_sub, push_D φ s hu, push_pow φ s hv]

omit [DecidableEq E] in
def ExactAt (p : ℕ) (w : ℤ) (F : End R (Pair E A R)) : Prop :=
  ∀ z, HW p w z → F z = 0 → ∃ b, F b = z

lemma cancel_parameter {p : ℕ} [Fact p.Prime] [CharP R p] [IsDomain R]
    (ρ : R →+* R) {y : R} (hy : y ≠ 0) (hρ : ρ y = 0) (hdiv : ∀ x, y ∣ x - ρ x)
    {u : A → E → R} (hu : ∀ a e, ρ (u a e) = u a e)
    {v v' : E → R} (hv : ∀ e, ρ (v e) = v' e) {w : ℤ}
    (hex : ExactAt p (w-p) (differential p s u v'))
    (z : Pair E A R) (hw : HW p w z) (b : Pair E A R) (hb : differential p s u v b = y • z) :
    ∃ a, differential p s u v a = z := by
  let F := differential p s u v
  let G := differential p s u v'
  let c := slice (p-2) wt (p-2) (w-p) b
  have hc : F c = y • z := by
    unfold F differential c
    rw [← wt_T (Fact.out : p.Prime).two_le (D_wt p s u) (shifts_form (adds_wt s) _ v),
      sub_add_cancel, hb, map_smul, show slice (p-2) wt (p-2) w z = z from hw]
  have hpush (x) : pushP ρ (F x) = G (pushP ρ x) := push_T ρ s hu hv p x
  have hzero : G (pushP ρ c) = 0 := by rw [← hpush, hc, push_smul, hρ, zero_smul]
  have hwc : HW p (w-p) c := slice_idem _ _ _ _ _
  obtain ⟨a, ha⟩ := hex _ (hwc.push ρ) hzero
  obtain ⟨d, hd⟩ := factorP hdiv (c - F a)
  have idem (x : Pair E A R) : pushP ρ (pushP ρ x) = pushP ρ x := by
    obtain ⟨l, hl⟩ := factorP hdiv x
    have he := congrArg (pushP ρ) hl
    rw [map_sub, push_smul, hρ, zero_smul, sub_eq_zero] at he; exact he.symm
  have hv' : ∀ e, ρ (v' e) = v' e := by
    intro e
    obtain ⟨l,hl⟩ := hdiv (v e)
    have h := congrArg ρ hl
    rw [map_sub, map_mul, hρ, zero_mul, sub_eq_zero, hv] at h; exact h.symm
  have ha' := congrArg (pushP ρ) ha
  rw [push_T ρ s hu hv', idem] at ha'
  rw [map_sub, hpush, ha', sub_self, sub_zero] at hd
  have h := congrArg F hd
  rw [map_sub, hc, TT, sub_zero, map_smul] at h
  exact ⟨d, smul_right_injective _ hy h.symm⟩

end

/-! ## Restoring a parameter and decreasing exterior length -/

noncomputable section
open Module
variable {E A R R' : Type} [CommRing R] [CommRing R']

def Short (m : ℕ) (z : Pair E A R) : Prop :=
  (∀ l : List A, m ≤ l.length → z.1 l = 0) ∧ (∀ l : List A, m ≤ l.length+1 → z.2 l = 0)

lemma Short.zero {z : Pair E A R} (h : Short 0 z) : z = 0 :=
  Prod.ext (funext fun l => h.1 l (Nat.zero_le _)) (funext fun l => h.2 l (Nat.zero_le _))

lemma Short.push {m : ℕ} {z : Pair E A R} (h : Short m z) (φ : R →+* R') : Short m (pushP φ z) := by
  constructor
  · intro l hl; funext I; change φ (z.1 l I) = 0; simp [h.1 l hl]
  · intro l hl; funext I; change φ (z.2 l I) = 0; simp [h.2 l hl]

lemma HW.short {p m : ℕ} {w : ℤ} (hp : 2 ≤ p) (hw : w < (p-2 : ℤ)*m)
    {z : Pair E A R} (hz : HW p w z) : Short m z := by
  rw [hw_iff, h_iff, h_iff] at hz
  constructor
  · intro l hl; funext I; by_contra hn
    have h := hz.1 l I hn
    have : (p-2 : ℤ)*m ≤ (p-2 : ℤ)*l.length := mul_le_mul_of_nonneg_left (by omega) (by omega)
    unfold wt at h; omega
  · intro l hl; funext I; by_contra hn
    have h := hz.2 l I hn
    have h₁ : (p-2 : ℤ)*m ≤ (p-2 : ℤ)*(l.length+1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_add, mul_one] at h₁
    unfold wt at h; omega

lemma HW.negative {p : ℕ} {w : ℤ} (hp : 2 ≤ p) (hw : w < 0) {z : Pair E A R}
    (hz : HW p w z) : z = 0 := (hz.short (m := 0) hp (by simpa)).zero

lemma divide_pow (L B U : Op E A R) (y : R) (h : B = L + y • U) (k : ℕ) (f : C E A R) :
    ∃ a, (B^k) f - (L^k) f = y • a := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨L a + U ((B^k) f), ?_⟩
    rw [pow_succ', pow_succ' L, End.mul_apply, End.mul_apply, smul_add, ← map_smul, ← ha, map_sub]
    have he (x) : B x = L x + y • U x := by rw [h]; rfl
    rw [he ((B^k) f)]; abel

variable [DecidableEq E]

lemma pow_zero_at (s : Finset E) (v : E → R) {f : C E A R} {l : List A} (h : f l = 0) (k : ℕ) :
    (form s v ^ k) f l = 0 := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', End.mul_apply]
    simp only [form, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    funext I; simp [X, form] at ih ⊢; simp [ih]

/-- A cycle on the hyperplane lifts after adding a contraction to its
second component. The connecting cycle loses one unit of exterior length. -/
lemma connect {p m : ℕ} [Fact p.Prime] [CharP R p] [IsDomain R]
    (s : Finset E) (u : A → E → R) (a : A) (v v' : E → R) (y : R) (hy : y ≠ 0)
    (hv : ∀ e, v' e = v e + y * u a e) {w : ℤ} (f g : C E A R)
    (hw : HW p w (f,g)) (hs : Short (m+1) (f,g)) (hz : differential p s u v (f,g) = 0) :
    ∃ b, differential p s u v' (f,g + y • pre a f) = y • b ∧
      HW p (w+p) b ∧ Short m b ∧ differential p s u v' b = 0 := by
  let L : Op E A R := form s v
  let B : Op E A R := form s v'
  let U : Op E A R := form s (u a)
  let F := differential p s u v'
  let c := (f,g + y • pre a f)
  have hL : B = L + y • U := by
    unfold B L U form
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [hv, add_smul, mul_smul]
  have he : D s u f = -(L^(p-1)) g ∧ L f = D s u g := by
    simpa only [differential, T_apply, pow_one, Prod.mk_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero] using hz
  have eqn : F c = ((B^(p-1)) g - (L^(p-1)) g + y • (B^(p-1)) (pre a f),
      -(y • pre a ((L^(p-1)) g))) := by
    change (D s u f + (B^(p-1)) (g + y • pre a f), (B^1) f - D s u (g + y • pre a f)) = _
    have hp : U f - D s u (pre a f) = -pre a ((L^(p-1)) g) := by
      rw [← pre_D, he.1, map_neg]
    have hb : B f = L f + y • U f := by rw [hL]; rfl
    rw [pow_one, hb, he.1, he.2, map_add, map_smul, map_add, map_smul]
    apply Prod.ext
    · dsimp; abel
    · dsimp; rw [← smul_neg, ← hp, smul_sub]; abel
  obtain ⟨r,hr⟩ := divide_pow L B U y hL (p-1) g
  let b := (r + (B^(p-1)) (pre a f), -pre a ((L^(p-1)) g))
  have hb : F c = y • b := by rw [eqn, hr]; simp [b, smul_add]
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · have hc : HW p w c := by
      obtain ⟨hf,hg⟩ := hw_iff.mp hw
      refine hw_iff.mpr ⟨hf,hg.add (H.smul ?_ _)⟩
      change cut (p-2) wt (w-(p-2)) (pre a f) = pre a f
      rw [← cut_pre, show cut (p-2) wt w f = f from hf]
    have h := wt_T (Fact.out : p.Prime).two_le (D_wt p s u)
      (shifts_form (adds_wt s) _ v') w c
    change slice (p-2) wt (p-2) (w+p) (F c) = F (slice (p-2) wt (p-2) w c) at h
    rw [hc, hb, map_smul] at h
    exact smul_right_injective _ hy h
  · have h := hb.symm.trans eqn
    constructor
    · intro l hl
      have h₁ : g l = 0 := hs.2 l (by omega)
      have h₂ : pre a f l = 0 := hs.1 (a::l) (by simp; omega)
      have h₃ := congrArg (fun z : Pair E A R => z.1 l) h
      change y • b.1 l = (B^(p-1)) g l - (L^(p-1)) g l + y • (B^(p-1)) (pre a f) l at h₃
      rw [pow_zero_at _ _ h₁, pow_zero_at _ _ h₁, pow_zero_at _ _ h₂, sub_zero, smul_zero, add_zero] at h₃
      exact (smul_eq_zero.mp h₃).resolve_left hy
    · intro l hl
      change -((form s v ^ (p-1)) g (a::l)) = 0
      rw [pow_zero_at s v (show g (a::l) = 0 from hs.2 (a::l) (by simp; omega)), neg_zero]
  · have h := congrArg F hb
    rw [TT, map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hy

lemma restore {p m : ℕ} [Fact p.Prime] [CharP R' p] [IsDomain R'] (s : Finset E)
    (σ : R →+* R') (ρ : R' →+* R) (hρ : ∀ x, ρ (σ x) = x) (y : R') (hy : y ≠ 0) (h0 : ρ y = 0)
    (u : A → E → R) (u' : A → E → R') (hu : ∀ a e, σ (u a e) = u' a e)
    (v : E → R) (v' : E → R') (a : A) (hv : ∀ e, v' e = σ (v e) + y * u' a e)
    {w : ℤ} (hsmall : ExactAt p w (differential p s u' v'))
    (hshort : ∀ b, HW p (w+p) b → Short m b → differential p s u' v' b = 0 →
      ∃ d, differential p s u' v' d = b)
    (z : Pair E A R) (hw : HW p w z) (hs : Short (m+1) z) (hz : differential p s u v z = 0) :
    ∃ d, differential p s u v d = z := by
  let x := pushP σ z
  have hx : differential p s u' (fun e => σ (v e)) x = 0 := by
    rw [← push_T σ s hu (v := v) (fun _ => rfl), hz, map_zero]
  obtain ⟨b,hb,hw',hs',hz'⟩ := connect s u' a _ v' y hy hv x.1 x.2 (hw.push σ) (hs.push σ) hx
  obtain ⟨d,hd⟩ := hshort b hw' hs' hz'
  let c := (x.1, x.2 + y • pre a x.1) - y • slice (p-2) wt (p-2) w d
  have hc : differential p s u' v' c = 0 := by
    unfold c differential
    rw [map_sub, hb, map_smul, ← wt_T (Fact.out : p.Prime).two_le (D_wt p s u')
      (shifts_form (adds_wt s) _ v'), hd, hw', sub_self]
  have hwc : HW p w c := by
    obtain ⟨hf,hg⟩ := hw_iff.mp (hw.push σ)
    refine HW.sub (hw_iff.mpr ⟨hf, hg.add (H.smul ?_ _)⟩) (HW.smul (slice_idem _ _ _ _ _) y)
    change cut (p-2) wt (w-(p-2)) (pre a x.1) = pre a x.1
    rw [← cut_pre, show cut (p-2) wt w x.1 = x.1 from hf]
  obtain ⟨e,he⟩ := hsmall c hwc hc
  have hu' : ∀ a e, ρ (u' a e) = u a e := by intro a e; rw [← hu, hρ]
  have hv' : ∀ e, ρ (v' e) = v e := by intro e; rw [hv, map_add, map_mul, h0, zero_mul, add_zero, hρ]
  refine ⟨pushP ρ e, ?_⟩
  rw [← push_T ρ s hu' hv', he]
  unfold c
  rw [map_sub, push_smul, h0, zero_smul, sub_zero]
  ext <;> simp [pushP, pushC, x, hρ, h0]

end

/-! ## Generic coefficients in a symmetric algebra

For `P : V →ₗ[K] W` the parameter at column `v` is the linear polynomial
`ι (P v)`. To restore a parameter use `W × K`; the new variable is then
independent even of the coefficients of the cycle being lifted. -/

noncomputable section
open Module SymmetricAlgebra
variable {E K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

abbrev Coeff (K W : Type) [Field K] [AddCommGroup W] [Module K W] := SymmetricAlgebra K W

def coord (W : Type) [AddCommGroup W] [Module K W] (B : E → V) (a : Dual K V) (e : E) : Coeff K W :=
  algebraMap K _ (a (B e))

def par (B : E → V) (P : V →ₗ[K] W) (e : E) : Coeff K W := ι K W (P (B e))

lemma var_ne {x : W} (hx : x ≠ 0) : ι K W x ≠ 0 := by
  obtain ⟨a,ha⟩ := Projective.exists_dual_eq_one K hx
  intro h
  have he := congrArg (lift a) h
  simp [ha] at he

/-- Setting the generic value of `x` to zero loses at most one rank. -/
lemma restrict_parameter (P : V →ₗ[K] W) (x : V) (hx : P x ≠ 0) :
    ∃ (Q : V →ₗ[K] W) (ρ : Coeff K W →ₐ[K] Coeff K W),
      finrank K (LinearMap.ker Q) ≤ finrank K (LinearMap.ker P) + 1 ∧
      ρ (ι K W (P x)) = 0 ∧ (∀ r, ι K W (P x) ∣ r - ρ r) ∧
      ∀ z, ρ (ι K W (P z)) = ι K W (Q z) := by
  obtain ⟨a,ha⟩ := Projective.exists_dual_eq_one K hx
  let L := (LinearMap.id : W →ₗ[K] W) - a.smulRight (P x)
  let ρ := lift (ι K W ∘ₗ L)
  have hρ (z : W) : ρ (ι K W z) = ι K W (L z) := lift_ι_apply _ _
  refine ⟨L ∘ₗ P, ρ, ?_, ?_, ?_, fun z => hρ (P z)⟩
  · have hle : LinearMap.ker (L ∘ₗ P) ≤ LinearMap.ker P ⊔ K ∙ x := by
      intro z hz
      change P z - a (P z) • P x = 0 at hz
      refine Submodule.mem_sup.mpr ⟨z - a (P z) • x, ?_, a (P z) • x,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, map_smul]; exact hz
    exact (Submodule.finrank_mono hle).trans_eq (Submodule.finrank_sup_span_singleton hx)
  · rw [hρ]; simp [L, ha]
  · intro r
    induction r using SymmetricAlgebra.induction with
    | algebraMap k => simp
    | ι z =>
      rw [hρ]
      change ι K W (P x) ∣ ι K W z - ι K W (z - a z • P x)
      rw [map_sub, sub_sub_cancel, map_smul, Algebra.smul_def]
      exact dvd_mul_left _ _
    | mul r t hr ht =>
      rw [map_mul, show r*t - ρ r * ρ t = (r-ρ r)*t + ρ r*(t-ρ t) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right ht _)
    | add r t hr ht =>
      rw [map_add, add_sub_add_comm]; exact dvd_add hr ht

lemma rank_step (P : V →ₗ[K] W) {m : ℕ} (hm : finrank K (LinearMap.ker P) ≤ m+1) :
    ∃ a : Dual K V, finrank K (LinearMap.ker (P.prod a)) ≤ m := by
  by_cases h : LinearMap.ker P = ⊥
  · refine ⟨0, ?_⟩
    have hle : LinearMap.ker (P.prod (0 : Dual K V)) ≤ LinearMap.ker P :=
      fun _ hx => congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have hdim : finrank K (LinearMap.ker P) ≤ m := by rw [h]; simp
    exact (Submodule.finrank_mono hle).trans hdim
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a,ha⟩ := Projective.exists_dual_eq_one K hn
  have hlt : LinearMap.ker (P.prod a) < LinearMap.ker P := by
    refine ⟨fun _ hz => congrArg Prod.fst (LinearMap.mem_ker.mp hz), fun hle => ?_⟩
    have h0 : a x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp (hle hx))
    exact one_ne_zero (ha.symm.trans h0)
  exact ⟨a, by have := Submodule.finrank_lt_finrank_of_lt hlt; omega⟩

variable [DecidableEq E]

abbrev complex (p : ℕ) (B : E → V) (s : Finset E) (P : V →ₗ[K] W) :=
  differential p s (coord W B) (par B P)

def Below (p : ℕ) (K : Type) [Field K] [Module K V] (B : E → V) (s : Finset E) (b : ℤ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module K W] (P : V →ₗ[K] W) (m : ℕ) (w : ℤ),
    finrank K (LinearMap.ker P) ≤ m → w + p*m < b → ExactAt p w (complex p B s P)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

set_option maxHeartbeats 1000000 in
lemma short_exact (B : E → V) (s : Finset E) (b : ℤ) (ih : Below p K B s b)
    (m : ℕ) (P : V →ₗ[K] W) (hm : finrank K (LinearMap.ker P) ≤ m)
    (w : ℤ) (hw : w + p*m ≤ b) (z : Pair E (Dual K V) (Coeff K W)) (hz : HW p w z)
    (hshort : Short m z) (hcycle : complex p B s P z = 0) : ∃ d, complex p B s P d = z := by
  induction m generalizing W w with
  | zero => exact ⟨0, (map_zero _).trans hshort.zero.symm⟩
  | succ m rec =>
    obtain ⟨a,ha⟩ := rank_step P hm
    let σ : Coeff K W →ₐ[K] Coeff K (W × K) := lift (ι K (W × K) ∘ₗ LinearMap.inl K W K)
    let ρ : Coeff K (W × K) →ₐ[K] Coeff K W := lift (ι K W ∘ₗ LinearMap.fst K W K)
    let y := ι K (W × K) (0,1)
    have hρ (x : Coeff K W) : ρ (σ x) = x := by
      have he : ρ.comp σ = AlgHom.id K _ := by
        ext z; simp [σ, ρ]
      exact DFunLike.congr_fun he x
    have hσ (l : Dual K V) (e : E) : σ (coord W B l e) = coord (W × K) B l e := σ.commutes _
    have he (e : E) : par B (P.prod a) e = σ (par B P e) + y * coord (W × K) B a e := by
      have eq : P.prod a (B e) = (P (B e),0) + a (B e) • ((0,1) : W × K) := by ext <;> simp
      unfold par y coord
      rw [eq, map_add, map_smul, Algebra.smul_def, mul_comm (algebraMap K _ _)]
      simp [σ]
    have hy : y ≠ 0 := var_ne (by simp)
    have h0 : ρ y = 0 := by simp [ρ,y]
    have hp := (Fact.out : p.Prime).pos
    push_cast at hw
    rw [mul_add, mul_one] at hw
    let _ : CharP (Coeff K (W × K)) p := (Algebra.charP_iff K _ p).mp inferInstance
    refine restore s σ.toRingHom ρ.toRingHom hρ y hy h0 (coord W B) (coord (W × K) B) hσ
      (par B P) (par B (P.prod a)) a he (ih _ _ m w ha (by omega)) ?_ z hz hshort hcycle
    exact rec (P.prod a) ha (w+p) (by omega)

end

/-! ## Weighted vanishing

Induct first on weight plus `p` times the kernel dimension bound, then
on weight. For a nonempty active list the inactive subproblem decreases
the first index. Cancelling a linear factor decreases the second index. -/

noncomputable section
open Module SymmetricAlgebra
variable {E A R : Type} [CommRing R] {p : ℕ}

/-- Scalars cancellable on classes of a fixed weight. -/
def sat (p : ℕ) (w : ℤ) (F : End R (Pair E A R)) : Submonoid R where
  carrier := {r | ∀ z, HW p w z → ∀ b, F b = r • z → ∃ a, F a = z}
  one_mem' := fun _ _ b hb => ⟨b, by rwa [one_smul] at hb⟩
  mul_mem' := by
    intro r t hr ht z hz b hb
    rw [mul_smul] at hb
    obtain ⟨d, hd⟩ := hr _ (hz.smul t) b hb
    exact ht z hz d hd

lemma sat_unit (w : ℤ) (F : End R (Pair E A R)) {r : R} (hr : IsUnit r) : r ∈ sat p w F := by
  obtain ⟨u,rfl⟩ := hr
  intro z _ b hb
  exact ⟨(↑u⁻¹ : R) • b, by rw [map_smul, hb, ← mul_smul, Units.inv_mul, one_smul]⟩

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [DecidableEq E]

def Packed (p : ℕ) (K : Type) [Field K] [Module K V] (B : E → V) : Prop :=
  ∀ (s : Finset E) (U : Submodule K V), (∀ e ∈ s, B e ∈ U) →
    (s.card : ℤ) ≤ 2 * (p-1 : ℤ) * finrank K U

variable [Fact p.Prime] [CharP K p]

lemma sat_par (s : Finset E) (B : E → V) (P : V →ₗ[K] W) (w : ℤ)
    (ih : ∀ Q : V →ₗ[K] W, finrank K (LinearMap.ker Q) ≤ finrank K (LinearMap.ker P) + 1 →
      ExactAt p (w-p) (complex p B s Q)) (e : E) (he : P (B e) ≠ 0)
    (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    (j : Coeff K W) * par B P e ∈ sat p w (complex p B s P) := by
  let _ : CharP (Coeff K W) p := (Algebra.charP_iff K _ p).mp inferInstance
  apply Submonoid.mul_mem
  · apply sat_unit
    have hn : (j : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]; exact Nat.not_dvd_of_pos_of_lt hj hjp
    simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap K (Coeff K W))
  · obtain ⟨Q,ρ,hQ,hρ,hdiv,hpar⟩ := restrict_parameter P (B e) he
    have hu (a : Dual K V) (x : E) : ρ (coord W B a x) = coord W B a x := ρ.commutes _
    exact cancel_parameter s ρ.toRingHom (var_ne he) hρ hdiv hu (fun x => hpar (B x)) (ih Q hQ)

omit [FiniteDimensional K V] [Fact p.Prime] [CharP K p] in
lemma inactive_exact (hp : 3 ≤ p) (B : E → V) (P : V →ₗ[K] W) (s : Finset E)
    (hs : ∀ e ∈ s, P (B e) = 0)
    (w : ℤ) (hex : ExactAt p w (complex p B s P)) (f : C E (Dual K V) (Coeff K W))
    (hf : H p w f) (hz : D s (coord W B) f = 0) : ∃ a, D s (coord W B) a = f := by
  have he : (form s (par B P) : Op E (Dual K V) (Coeff K W)) = 0 :=
    Finset.sum_eq_zero fun e he => by simp [par, hs e he]
  have hc : complex p B s P (f,0) = 0 := by simp [complex, differential, T_apply, he, hz]
  obtain ⟨a,ha⟩ := hex (f,0) (hw_iff.mpr ⟨hf, map_zero _⟩) hc
  refine ⟨a.1, ?_⟩
  simpa [complex, differential, T_apply, he, zero_pow (show p-1 ≠ 0 by omega)] using congrArg Prod.fst ha

set_option maxHeartbeats 1400000 in
lemma step (hp : 3 ≤ p) (B : E → V) (hB : Packed p K B) (b : ℕ)
    (ih : ∀ t, Below p K B t (min (b : ℤ) t.card))
    (s : Finset E) (hb : (b : ℤ) < s.card) (n : ℕ)
    (W : Type) [AddCommGroup W] [Module K W] (P : V →ₗ[K] W) (m : ℕ) (w : ℤ)
    (hm : finrank K (LinearMap.ker P) ≤ m) (hw : w + p*m = b) (hn : w ≤ n) :
    ExactAt p w (complex p B s P) := by
  classical
  induction n using Nat.strong_induction_on generalizing W m w with
  | h n rec =>
    intro z hwz hz
    by_cases hneg : w < 0
    · exact ⟨0, (map_zero _).trans (hwz.negative (by omega) hneg).symm⟩
    let i := s.filter fun e => P (B e) = 0
    let t := s.filter fun e => ¬P (B e) = 0
    have hdis : Disjoint t i := (Finset.disjoint_filter_filter_not s s (fun e => P (B e) = 0)).symm
    have hut : i ∪ t = s := Finset.filter_union_filter_not_eq _ _
    have hcard : i.card + t.card = s.card := Finset.card_filter_add_card_filter_not _
    have hi (e) (he : e ∈ i) : P (B e) = 0 := (Finset.mem_filter.mp he).2
    by_cases ht : t = ∅
    · have his : i = s := by simpa [ht] using hut
      have hle := hB s (LinearMap.ker P) fun e he => hi e (his.symm ▸ he)
      have hdim : 2 * (p-1 : ℤ) * finrank K (LinearMap.ker P) ≤ 2 * (p-1 : ℤ) * m :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hh : w < (p-2 : ℤ) * m := by nlinarith
      have hh' : Below p K B s b := by simpa [min_eq_left hb.le] using ih s
      exact short_exact B s b hh' m P hm w hw.le z hwz (hwz.short (by omega) hh) hz
    have htpos : 0 < t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    let _ : CharP (Coeff K W) p := (Algebra.charP_iff K _ p).mp inferInstance
    let S := sat p w (complex p B s P)
    have hs (e) (he : e ∈ t) (j : ℕ) (hj : 0 < j) (hj' : j < p) :
        (j : Coeff K W) * par B P e ∈ S := by
      refine sat_par s B P w ?_ e (Finset.mem_filter.mp he).2 j hj hj'
      intro Q hQ
      by_cases hwp : w-p < 0
      · exact fun x hx _ => ⟨0, (map_zero _).trans (hx.negative (by omega) hwp).symm⟩
      refine rec (w-p).toNat (by omega) W Q (m+1) (w-p) (by omega) ?_ (by omega)
      push_cast at hw ⊢; ring_nf at hw ⊢; omega
    have hbase : ∀ x < w - t.card + 1, ∀ f : C E (Dual K V) (Coeff K W),
        H p x f → D i (coord W B) f = 0 →
        ∃ a, D i (coord W B) a = f := by
      intro x hx
      exact inactive_exact hp B P i hi x (ih i W P m x hm (by omega))
    have hform : (form s (par B P) : Op E (Dual K V) (Coeff K W)) = form t (par B P) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e he hne
      have h0 : P (B e) = 0 := by by_contra h; exact hne (Finset.mem_filter.mpr ⟨he,h⟩)
      simp [par, h0]
    have hF : complex p B s P = T (D (i ∪ t) (coord W B)) (form t (par B P)) 1 (p-1) := by
      unfold complex differential; rw [hut, hform]
    have hclear : Clears S (complex p B s P) z := by
      rw [hF] at hz ⊢
      exact filtered hp S i t hdis _ _ hs (w - t.card + 1) w (by omega) hbase z hwz hz
    obtain ⟨r, hr, c, hc⟩ := hclear
    exact hr z hwz c hc

lemma vanish (hp : 3 ≤ p) (B : E → V) (hB : Packed p K B) (b : ℕ) :
    ∀ s, Below p K B s (min (b : ℤ) s.card) := by
  induction b with
  | zero =>
    intro s W _ _ P m w hm hw z hz _
    have hn : 0 ≤ (p : ℤ)*m := by positivity
    exact ⟨0, (map_zero _).trans (hz.negative (by omega) (by omega)).symm⟩
  | succ b ih =>
    intro s W _ _ P m w hm hw
    by_cases h : w + p*m < b
    · exact ih s W P m w hm (by omega)
    exact step hp B hB b ih s (by omega) w.toNat W P m w hm (by omega) (by omega)

end

/-! ## Specialization at the origin -/

noncomputable section
open Module SymmetricAlgebra
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [DecidableEq E] [Fintype E] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Coefficient form of the common annihilator theorem. -/
lemma annihilator (hp : 3 ≤ p) (B : E → V) (hB : Packed p K B) (d : ℕ)
    (hd : 2*d < Fintype.card E) (f : Finset E → K)
    (hf : ∀ I, f I ≠ 0 → I.card = d)
    (hz : ∀ I : Finset E, ∑ e ∈ I, f (I.erase e) • B e = 0) : f = 0 := by
  let z : C E (Dual K V) (Coeff K V) := fun l I =>
    match l with
    | [] => algebraMap K _ (f I)
    | _ :: _ => 0
  have hform (a : V →ₗ[K] Coeff K V) : form Finset.univ (fun e => a (B e)) z = 0 := by
    funext l I
    simp only [form, LinearMap.sum_apply, Finset.sum_apply]
    cases l with
    | cons b l => simp [X, z]
    | nil =>
      have he := congrArg a (hz I)
      simp only [map_sum, map_smul, Algebra.smul_def, map_zero] at he
      refine Eq.trans ?_ he
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ I) (f := fun e =>
        ((a (B e) • (X e : Op E (Dual K V) (Coeff K V))) z) [] I) ?_).symm ?_
      · intro e _ he; simp [X,he]
      · refine Finset.sum_congr rfl fun e he => ?_
        simp [X,z,he,mul_comm]
  have hD : D Finset.univ (coord V B) z = 0 := by
    funext l
    cases l with
    | nil => rfl
    | cons a l =>
      change pre a (D Finset.univ (coord V B) z) l = 0
      have hpre : pre a z = 0 := rfl
      have h := hform ((Algebra.linearMap K (Coeff K V)) ∘ₗ a)
      change form Finset.univ (coord V B a) z = 0 at h
      rw [pre_D, h, hpre, map_zero, sub_zero]; rfl
  let P := (LinearMap.id : V →ₗ[K] V)
  have hL : form Finset.univ (par B P) z = 0 := hform (ι K V)
  have hc : complex p B Finset.univ P (z,0) = 0 := by
    simp [complex, differential, T_apply, hD, hL]
  have hw : HW p (2*d) (z,0) := by
    refine hw_iff.mpr ⟨h_iff.mpr ?_, map_zero _⟩
    intro l I h
    cases l with
    | cons => simp [z] at h
    | nil =>
      have hi := hf I (by intro he; simp [z,he] at h)
      simp [wt,hi]
  have hv := vanish hp B hB (Fintype.card E) Finset.univ V P 0 (2*d)
    (by unfold P; rw [LinearMap.ker_id, finrank_bot]) (by rw [Finset.card_univ, min_self]; omega)
  obtain ⟨c,hc'⟩ := hv _ hw hc
  let ρ := (algebraMapInv (R := K) (M := V)).toRingHom
  have hu (a : Dual K V) (e : E) : ρ (coord V B a e) = a (B e) := algebraMapInv.commutes _
  have hpar (e : E) : ρ (par B P e) = 0 := algebraMapInv_ι _
  have he := congrArg (pushP ρ) hc'
  rw [push_T ρ _ hu hpar] at he
  funext I
  have h := congrArg (fun x : Pair E (Dual K V) K => x.1 [] I) he
  simpa [differential, T_apply, form, zero_pow (show p-1 ≠ 0 by omega), pushP, pushC,
    z, ρ] using h.symm

end

/-! ## Boolean finite differences -/

noncomputable section
variable {E J K V : Type} [DecidableEq E] [Field K] [AddCommGroup V] [Module K V]

/-- Boolean finite difference, with the sign of a term depending only on its subset. -/
def alt (s : Finset E) (f : Finset E → K) : K :=
  ∑ t ∈ s.powerset, (-1 : K)^t.card * f t

lemma alt_erase (s : Finset E) (f : Finset E → K) (e : E) :
    alt (s.erase e) f = ∑ t ∈ s.powerset, if e ∉ t then (-1 : K)^t.card * f t else 0 := by
  have h : (s.erase e).powerset = s.powerset.filter (fun t => e ∉ t) := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_erase]
  rw [alt, h, Finset.sum_filter]

lemma sum_alt (s : Finset E) (f : Finset E → K) (B : E → V) :
    ∑ e ∈ s, alt (s.erase e) f • B e =
      alt s f • (∑ e ∈ s, B e) -
        ∑ t ∈ s.powerset, ((-1 : K)^t.card * f t) • ∑ e ∈ t, B e := by
  simp_rw [alt_erase, Finset.sum_smul]
  rw [Finset.sum_comm, alt, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Finset.mem_powerset.mp ht
  rw [← smul_sub, ← Finset.sum_sdiff_eq_sub h, Finset.smul_sum]
  simp only [Finset.sdiff_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro e _; split <;> simp

lemma alt_linear (s : Finset E) (f : Finset E → K) (c : K) (u : E → K) :
    alt s (fun t => (c + ∑ e ∈ t, u e) * f t) =
      (c + ∑ e ∈ s, u e) * alt s f - ∑ e ∈ s, alt (s.erase e) f * u e := by
  have h := sum_alt s f u
  simp only [smul_eq_mul] at h
  rw [h, add_mul, mul_comm (∑ e ∈ s, u e), add_sub_assoc, sub_sub_cancel, alt, alt, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_; ring

/-- A top difference of a product of affine forms ignores the constant terms.
Below the order of the difference it is identically zero. -/
lemma leading [DecidableEq J] (j : Finset J) (u : J → E → K) (s : Finset E)
    (hs : j.card ≤ s.card) (c c' : J → K) :
    let P := fun (b : J → K) (t : Finset E) => ∏ a ∈ j, (b a + ∑ e ∈ t, u a e)
    alt s (P c) = alt s (P c') ∧ (j.card < s.card → alt s (P c) = 0) := by
  induction j using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, true_and]
    intro h
    obtain ⟨e,he⟩ := Finset.card_pos.mp h
    unfold alt
    rw [← Finset.insert_erase he, Finset.sum_powerset_insert (Finset.notMem_erase _ _),
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro t ht
    have hn : e ∉ t := fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.mp ht h)
    rw [Finset.card_insert_of_notMem hn, pow_succ]; ring
  | @insert a j ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs
    have hlt : j.card < s.card := hs
    let P := fun (b : J → K) (t : Finset E) => ∏ i ∈ j, (b i + ∑ e ∈ t, u i e)
    have h₁ : alt s (P c) = 0 := (ih s hlt.le).2 hlt
    have h₂ : alt s (P c') = 0 := (ih s hlt.le).1.symm.trans h₁
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    change alt s (fun t => (c a + ∑ e ∈ t, u a e) * P c t) =
      alt s (fun t => (c' a + ∑ e ∈ t, u a e) * P c' t) ∧ _
    rw [alt_linear, alt_linear, h₁, h₂, mul_zero, mul_zero]
    constructor
    · congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(ih (s.erase e) (by have := Finset.card_erase_add_one he; omega)).1]
    · intro h
      rw [Finset.sum_eq_zero, sub_zero]
      intro e he
      have hh : j.card < (s.erase e).card := by have := Finset.card_erase_add_one he; omega
      rw [(ih (s.erase e) hh.le).2 hh, zero_mul]

end

/-! ## The zero-sum indicator and the packing inequality -/

noncomputable section
open Module
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [DecidableEq E] [Fintype E] {p : ℕ} [Fact p.Prime]

/-- If `f` is supported on zero sums, its first missing order of differences
would give a common annihilator one degree lower. -/
lemma reach [CharP K p] (hp : 3 ≤ p) (B : E → V) (hB : Packed p K B)
    (f : Finset E → K) (h0 : f ∅ ≠ 0) (hs : ∀ t, f t ≠ 0 → ∑ e ∈ t, B e = 0)
    (d : ℕ) (hd : 2*d ≤ Fintype.card E) : ∃ s : Finset E, s.card = d ∧ alt s f ≠ 0 := by
  induction d with
  | zero => exact ⟨∅, rfl, by simpa [alt]⟩
  | succ d ih =>
    obtain ⟨t,ht,hn⟩ := ih (by omega)
    by_contra h
    push Not at h
    let g : Finset E → K := fun I => if I.card = d then alt I f else 0
    have hg (I) (hne : g I ≠ 0) : I.card = d := by
      by_contra h'; simp [g,h'] at hne
    have hz (I : Finset E) : ∑ e ∈ I, g (I.erase e) • B e = 0 := by
      by_cases hI : I.card = d+1
      · have h₁ (e) (he : e ∈ I) : g (I.erase e) = alt (I.erase e) f := by
          have he' : (I.erase e).card = d := by have := Finset.card_erase_add_one he; omega
          simp [g,he']
        rw [Finset.sum_congr rfl (fun e he => by rw [h₁ e he]), sum_alt, h I hI, zero_smul,
          Finset.sum_eq_zero, sub_zero]
        intro J _
        by_cases hj : f J = 0
        · simp [hj]
        · rw [hs J hj, smul_zero]
      · apply Finset.sum_eq_zero
        intro e he
        have he' : (I.erase e).card ≠ d := by have := Finset.card_erase_add_one he; omega
        simp [g,he']
    have he := congr_fun (annihilator hp B hB d (by omega) g hg hz) t
    exact hn (by simpa [g,ht] using he)

variable {n : ℕ}

lemma bases_packed (B : Fin (2*(p-1)) → Fin n → Fin n → ZMod p)
    (hB : ∀ a, LinearIndependent (ZMod p) (B a)) :
    Packed p (ZMod p) (fun e : Fin (2*(p-1)) × Fin n => B e.1 e.2) := by
  intro s U hs
  have hcard : s.card ≤ 2*(p-1) * finrank (ZMod p) U := by
    have hmaps : Set.MapsTo Prod.fst (↑s : Set (Fin (2*(p-1)) × Fin n))
        (↑(Finset.univ : Finset (Fin (2*(p-1)))) : Set _) := fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      _ ≤ ∑ _a : Fin (2*(p-1)), finrank (ZMod p) U := by
        apply Finset.sum_le_sum; intro a _
        let I := s.filter fun e => e.1 = a
        have hfst (x : I) : x.val.1 = a := (Finset.mem_filter.mp x.property).2
        have hinj : Function.Injective (fun x : I => x.val.2) := by
          intro x y hxy
          exact Subtype.ext (Prod.ext ((hfst x).trans (hfst y).symm) hxy)
        have hin (x : I) : B a x.val.2 ∈ U := by
          rw [← hfst x]; exact hs _ (Finset.mem_filter.mp x.property).1
        let v : I → U := fun x => ⟨B a x.val.2,hin x⟩
        have hv : LinearIndependent (ZMod p) v := LinearIndependent.of_comp U.subtype
          ((hB a).comp (fun x : I => x.val.2) hinj)
        simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank
      _ = _ := by simp
  have hp := (Fact.out : p.Prime).pos
  have h := Int.ofNat_le.mpr hcard
  push_cast [Nat.cast_sub hp] at h
  exact h

lemma additive (hp : 3 ≤ p) (B : E → Fin n → ZMod p) (hB : Packed p (ZMod p) B)
    (hcard : Fintype.card E = 2 * (n * (p-1))) (v : Fin n → ZMod p) :
    ∃ t : Finset E, ∑ e ∈ t, B e = v := by
  let J := Fin n × (ZMod p)ˣ
  let u (j : J) (e : E) := B e j.1
  let c (x : Fin n → ZMod p) (j : J) := (j.2 : ZMod p) - x j.1
  let f (x : Fin n → ZMod p) (t : Finset E) := ∏ j : J, (c x j + ∑ e ∈ t, u j e)
  have hs (x) (t : Finset E) (h : f x t ≠ 0) : ∑ e ∈ t, B e = x := by
    funext i
    rw [Finset.sum_apply]
    by_contra hn
    let a := Units.mk0 (x i - ∑ e ∈ t, B e i) (sub_ne_zero.mpr (Ne.symm hn))
    apply h
    apply Finset.prod_eq_zero (Finset.mem_univ ((i,a) : J))
    change x i - (∑ e ∈ t, B e i) - x i + (∑ e ∈ t, B e i) = 0
    abel
  have h0 : f 0 ∅ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _; simp [c]
  obtain ⟨s,hs',hn⟩ := reach hp B hB (f 0) h0 (hs 0) (n*(p-1)) hcard.ge
  have hj : (Finset.univ : Finset J).card ≤ s.card := by
    unfold J
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card_units, hs']
  have he : alt s (f 0) = alt s (f v) := (leading Finset.univ u s hj (c 0) (c v)).1
  rw [he] at hn
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨t, hs v t (right_ne_zero_of_mul ht)⟩

end
end BasisVanishing

theorem solution: Claim := by
  intro p hp
  by_cases hp₂ : p = 2
  · subst p
    refine ⟨1, ?_⟩
    intro n _ B hB v
    have h := LinearMap.surjective_of_injective (hB 0).fintypeLinearCombination_injective
    obtain ⟨x,hx⟩ := h v
    refine ⟨fun _ i => x i != 0, ?_⟩
    rw [← hx, Fintype.linearCombination_apply, Fin.sum_univ_one]
    apply Finset.sum_congr rfl
    intro i _
    have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hall (x i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨2*(p-1), ?_⟩
  intro n _ B hB v
  obtain ⟨t,ht⟩ := BasisVanishing.additive (by have := hp.two_le; omega : 3 ≤ p)
    _ (BasisVanishing.bases_packed B hB) (by simp; ring) v
  refine ⟨fun a i => decide ((a,i) ∈ t), ?_⟩
  rw [← Fintype.sum_prod_type']
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact ht.symm
