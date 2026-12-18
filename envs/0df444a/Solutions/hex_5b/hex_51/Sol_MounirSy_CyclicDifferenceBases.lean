-- Prove2me | solution 1 for MounirSy.CyclicDifferenceBases
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T20:15:35.83377+00:00
-- url     : https://prove2.me/submissions/2f7dd9cf-d8da-4bd3-93a6-8654847f71c2

/-
Difference bases in cyclic groups of arbitrary order
Mounir Sy, 17 December 2026
Mounir Sy directed this work with OpenAI Codex.
Banakh and Gavrylkiv, arXiv:1702.02631v6, Problems 4.20 to 4.23.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

Start with CyclicBasis.delta and CyclicBasis.problem420.
The modulus transfer is Digit.transfer. The repairs enter finite_bound.
The finite-field construction is proved here using Mathlib.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup

open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-! ## 1. Integer marks and signed division -/

namespace CyclicBasis

/-- Integer marks whose differences meet every class. -/
def Full (m : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x : ℤ, ∃ a ∈ A, ∃ b ∈ A, x ≡ a - b [ZMOD (m : ℤ)]

def box (m : ℕ) := Ico (0 : ℤ) (m : ℤ)

@[simp] lemma mem_box {m : ℕ} {x : ℤ} : x ∈ box m ↔ 0 ≤ x ∧ x < (m : ℤ) :=
  mem_Ico

@[simp] lemma card_box (m : ℕ) : (box m).card = m := by simp [box]

def joinMarks (m : ℕ) (A B : Finset ℤ) :=
  (A ×ˢ B).image (fun p => p.1 + (m : ℤ) * p.2)

lemma size_join (m) (A B) : (joinMarks m A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product _ _)

lemma pair_join {A B : Finset ℤ} {x y : ℤ} (m : ℕ)
    (h : ∃ a ∈ A, ∃ b ∈ A, x = a-b) (j : ∃ a ∈ B, ∃ b ∈ B, y = a-b) :
    ∃ a ∈ joinMarks m A B, ∃ b ∈ joinMarks m A B, x + m*y = a-b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨c,hc,d,hd,rfl⟩ := j
  refine ⟨_,mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩,
    _,mem_image.mpr ⟨(b,d),mem_product.mpr ⟨hb,hd⟩,rfl⟩, ?_⟩
  dsimp
  ring

structure Digit (m : ℕ) where
  pos : 0 < m
  A : Finset ℤ
  T : ℤ → ℤ
  step : ∀ x : ℤ, ∃ a ∈ A, ∃ b ∈ A, x - m*T x = a-b
  small : ∀ x, -(m : ℤ) < x - m*T x ∧ x - m*T x < m
  shift : ∀ x j, T (x + m*j) = T x + j

namespace Digit
variable {m : ℕ} (d : Digit m)

lemma stable {x y : ℤ} (h : |x-y| ≤ 2) : |d.T x - d.T y| ≤ 2 := by
  rw [abs_le] at *
  have hm : (0 : ℤ) < m := by exact_mod_cast d.pos
  obtain ⟨h1,h2⟩ := d.small x
  obtain ⟨h3,h4⟩ := d.small y
  constructor
  · apply le_of_mul_le_mul_left _ hm
    linarith
  · apply le_of_mul_le_mul_left _ hm
    linarith

lemma maps {a x : ℤ} (h : 0 ≤ x ∧ x ≤ m*a) : 0 ≤ d.T x ∧ d.T x ≤ a := by
  have hm : (0 : ℤ) < m := by exact_mod_cast d.pos
  obtain ⟨l,r⟩ := d.small x
  constructor
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show d.T x ≤ -1 by omega) hm.le
    linarith
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show a+1 ≤ d.T x by omega) hm.le
    linarith

def tower (d : Digit m) : ℕ → Finset ℤ
  | 0 => {0}
  | k+1 => joinMarks m d.A (tower d k)

lemma tower_size (k) : (d.tower k).card ≤ d.A.card ^ k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower, pow_succ']
    exact (size_join ..).trans (Nat.mul_le_mul_left _ ih)

lemma expand (k : ℕ) (x : ℤ) (h : d.T^[k] x = 0) :
    ∃ a ∈ d.tower k, ∃ b ∈ d.tower k, x = a-b := by
  induction k generalizing x with
  | zero => simp_all [tower]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    simpa [tower] using pair_join m (d.step x) (ih _ h)

lemma shift_iter (k : ℕ) (x j : ℤ) :
    d.T^[k] (x + (m : ℤ)^k*j) = d.T^[k] x + j := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, Function.iterate_succ_apply,
      d.shift, ih, Function.iterate_succ_apply]

lemma last (k : ℕ) {z : ℤ} (hz : 0 ≤ z ∧ z ≤ (m : ℤ)^k) :
    0 ≤ d.T^[k] z ∧ d.T^[k] z ≤ 1 := by
  induction k generalizing z with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ'] at hz
    rw [Function.iterate_succ_apply]
    exact ih (d.maps hz)

end Digit
end CyclicBasis

/-! ## 2. Absorbing errors and changing the modulus -/

namespace CyclicBasis

namespace Digit
variable {m : ℕ} (d : Digit m)

def Locks (G : Finset ℤ) : Prop :=
  ∀ x y : ℤ, x % (m : ℤ) ∈ G → |y-x| ≤ 2 → d.T y = d.T x

theorem absorb (G : Finset ℤ) (lock : d.Locks G) (k : ℕ) :
    ∃ E : Finset ℤ, E.card ≤ ((box m \ G).card)^k ∧
    ∀ z : ℤ, z % ((m : ℤ)^k) ∉ E → ∀ x : ℤ, |x-z| ≤ 2 →
      d.T^[k] x = d.T^[k] z := by
  induction k with
  | zero => exact ⟨{0},by simp,by simp⟩
  | succ k ih =>
    obtain ⟨E,hE,he⟩ := ih
    let F := fun p : ℤ × ℤ =>
      (p.1 - m*d.T p.1 + m*p.2) % ((m : ℤ)^(k+1))
    refine ⟨((box m \ G) ×ˢ E).image F, card_image_le.trans ?_, ?_⟩
    · rw [card_product,pow_succ']
      exact Nat.mul_le_mul_left _ hE
    intro z hz x hx
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    by_cases hg : z % (m : ℤ) ∈ G
    · rw [lock _ _ hg hx]
    refine he (d.T z) (fun h => hz ?_) _ (d.stable hx)
    have hm : (0:ℤ) < m := by exact_mod_cast d.pos
    have hr : z % (m : ℤ) ∈ box m :=
      mem_box.mpr ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩
    refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨mem_sdiff.mpr ⟨hr,hg⟩, h⟩, ?_⟩
    have hs : d.T z = d.T (z % m) + z / m := by
      simpa only [Int.emod_add_mul_ediv] using d.shift (z % m) (z / m)
    dsimp [F]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine ⟨-(d.T z / (m:ℤ)^k), ?_⟩
    rw [Int.emod_def (d.T z),hs,Int.emod_def z]
    ring

theorem transfer {B : ℕ} (b : Digit B) (k : ℕ) (N : ℕ)
    (lo : (m:ℤ)^k*B - N < B) (hi : (N:ℤ) ≤ (m:ℤ)^k*B)
    (z t : ℤ) (hz : 0 ≤ z ∧ z < (m:ℤ)^k) (ht : t ∈ box B)
    (sync : ∀ x, |x-z| ≤ 2 → d.T^[k] x = d.T^[k] z) :
    ∃ a ∈ joinMarks B b.A (d.tower k), ∃ c ∈ joinMarks B b.A (d.tower k),
      t+B*z ≡ a-c [ZMOD (N:ℤ)] := by
  let R := (m:ℤ)^k*B - N
  have hr : 0 ≤ R := sub_nonneg.mpr hi
  obtain ⟨t0,t1⟩ := mem_box.mp ht
  have u := b.maps (a:=1) (x:=t) ⟨t0,by linarith⟩
  have v := b.maps (a:=2) (x:=t+R) ⟨by linarith,by unfold R; linarith⟩
  have hu := sync (b.T t+z) (by rw [abs_le]; omega)
  have hv := sync (b.T (t+R)+z) (by rw [abs_le]; omega)
  have hl := d.last k ⟨hz.1,hz.2.le⟩
  have key (x : ℤ) (hx : d.T^[k] (b.T x) = 0) :
      ∃ a ∈ joinMarks B b.A (d.tower k), ∃ c ∈ joinMarks B b.A (d.tower k), x = a-c := by
    simpa using pair_join B (b.step x) (d.expand k _ hx)
  by_cases h : d.T^[k] z = 0
  · obtain ⟨a,ha,c,hc,eq⟩ := key (t+B*z) (by rw [b.shift,hu,h])
    exact ⟨_,ha,_,hc,eq ▸ Int.ModEq.refl _⟩
  · have e : t+B*z-N = t+R + B*(z + (m:ℤ)^k*(-1)) := by unfold R; ring
    obtain ⟨a,ha,c,hc,eq⟩ := key (t+B*z-N) (by
      rw [e,b.shift,← add_assoc,d.shift_iter,hv]
      omega)
    refine ⟨_,ha,_,hc,Int.modEq_iff_dvd.mpr ⟨-1,?_⟩⟩
    linarith
end Digit
end CyclicBasis

/-! ## 3. Choosing a translate by averaging -/

namespace CyclicBasis

variable {m : ℕ}

def residue (m : ℕ) (x : ℤ) := x % (m:ℤ)

lemma in_box (hm : 0 < m) (x : ℤ) : residue m x ∈ box m := by
  have h : (0:ℤ) < m := by exact_mod_cast hm
  exact mem_box.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

lemma perm_shift (_hm : 0 < m) (a : ℤ) :
    Set.InjOn (fun s => residue m (a+s)) ↑(box m) := by
  intro x hx y hy eq
  have he : x ≡ y [ZMOD (m:ℤ)] := Int.ModEq.add_left_cancel' a eq
  obtain ⟨l,u⟩ := mem_box.mp hx
  obtain ⟨l',u'⟩ := mem_box.mp hy
  change x % (m:ℤ) = y % (m:ℤ) at he
  rwa [Int.emod_eq_of_lt l u,Int.emod_eq_of_lt l' u'] at he

def safe (m : ℕ) (a : ℤ → ℤ) (s r : ℤ) : Prop :=
  ∀ e ∈ Icc (-2:ℤ) 2, r+e ≤ residue m (a (r+e)+s)

lemma rotation (hm : 256 ≤ m) (a : ℤ → ℤ) :
    ∃ (s : ℤ) (G : Finset ℤ), G ⊆ box m ∧ m ≤ 32*G.card ∧
      ∀ r ∈ G, 2 ≤ r ∧ r+2 < (m:ℤ) ∧ safe m a s r := by
  classical
  let R := Ico (2:ℤ) ((m:ℤ)/8-2)
  let S := box m
  let W := Icc (-2:ℤ) 2
  have nr : R.card = m/8-4 := by simp [R]; omega
  have ns : S.card = m := card_box m
  have nw : W.card = 5 := by decide
  have hpos : S.Nonempty := card_pos.mp (by omega)
  have row (r : ℤ) (hr : r ∈ R) :
      8 * (S.filter fun s => safe m a s r).card ≥ 3*m := by
    let bad (e : ℤ) := S.filter fun s => residue m (a (r+e)+s) < r+e
    have bound (e : ℤ) (he : e ∈ W) : (bad e).card ≤ m/8 := by
      rw [← card_box (m/8)]
      apply card_le_card_of_injOn (fun s => residue m (a (r+e)+s))
      · intro s hs
        have h := (mem_filter.mp hs).2
        have l := (mem_box.mp (in_box (show 0 < m by omega) (a (r+e)+s))).1
        have ha := mem_Ico.mp hr
        have hb := mem_Icc.mp he
        exact mem_box.mpr ⟨l, by change residue m (a (r+e)+s) < ((m/8:ℕ):ℤ); omega⟩
      · exact (perm_shift (by omega : 0 < m) _).mono (filter_subset _ _)
    have sub : S ⊆ (S.filter fun s => safe m a s r) ∪ W.biUnion bad := by
      intro s hs
      by_cases h : safe m a s r
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
      unfold safe at h
      push Not at h
      obtain ⟨e,he,h⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hs,h⟩⟩)
    have h1 := (card_le_card sub).trans (card_union_le _ _)
    have h2 := (card_biUnion_le (s:=W) (t:=bad)).trans (sum_le_sum bound)
    rw [sum_const, smul_eq_mul,nw] at h2
    omega
  let G (s : ℤ) := R.filter fun r => safe m a s r
  have tot : ∑ s ∈ S, m ≤ ∑ s ∈ S, 32*(G s).card := by
    have h := sum_le_sum row
    simp only [sum_const,smul_eq_mul,← mul_sum] at h
    have he : (∑ s ∈ S, (G s).card) =
        ∑ r ∈ R, (S.filter fun s => safe m a s r).card := by
      simp only [G, card_filter]
      rw [sum_comm]
    rw [sum_const,smul_eq_mul,← mul_sum,he,ns]
    have rr : m ≤ 12*R.card := by omega
    nlinarith
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le hpos tot
  refine ⟨s,G s,?_,hs,?_⟩
  · intro x hx
    have h := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_box.mpr (by omega)
  intro r hr
  obtain ⟨h,e⟩ := mem_filter.mp hr
  have := mem_Ico.mp h
  exact ⟨by omega,by omega,e⟩


lemma build_digit (hm : 256 ≤ m) {A : Finset ℤ} (ha : Full m A) :
    ∃ (d : Digit m) (G : Finset ℤ), d.A.card ≤ A.card ∧
      32*(box m \ G).card ≤ 31*m ∧ d.Locks G := by
  classical
  unfold Full at ha
  choose a ha b hb he using ha
  obtain ⟨s,G,sub,sz,safeG⟩ := rotation hm a
  have hp : (0:ℤ) < m := by omega
  let w := fun t => residue m (t+s)
  let f := fun r => w (a r) - w (b r)
  have hw (t) : w t ∈ box m := in_box (by omega) _
  have hw' (t) : w t ≡ t+s [ZMOD (m:ℤ)] := Int.emod_emod _ _
  have hf (r) : f r ≡ r [ZMOD (m:ℤ)] := by
    apply ((hw' (a r)).sub (hw' (b r))).trans
    simpa using (he r).symm
  let T := fun x => (x - f (x % (m:ℤ))) / (m:ℤ)
  have spec (x : ℤ) : x - (m:ℤ)*T x = f (x % (m:ℤ)) := by
    have h : f (x % (m:ℤ)) ≡ x [ZMOD (m:ℤ)] :=
      (hf _).trans (Int.emod_emod _ _)
    have := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h)
    unfold T
    linarith
  have sh (x j : ℤ) : T (x+m*j) = T x+j := by
    have h := spec (x+m*j)
    rw [Int.add_mul_emod_self_left] at h
    apply mul_left_cancel₀ hp.ne'
    linarith [spec x]
  let d : Digit m := {
    pos := by omega
    A := A.image w
    T := T
    step := by
      intro x
      exact ⟨_,mem_image_of_mem _ (ha (x % m)),_,mem_image_of_mem _ (hb (x % m)),spec x⟩
    small := by
      intro x
      rw [spec]
      unfold f
      have := mem_box.mp (hw (a (x%m)))
      have := mem_box.mp (hw (b (x%m)))
      omega
    shift := sh }
  refine ⟨d,G,card_image_le,?_,?_⟩
  · rw [card_sdiff_of_subset sub,card_box]
    omega
  intro x y hx hy
  obtain ⟨l,u,h⟩ := safeG _ hx
  have zero (e : ℤ) (he : |e| ≤ 2) : T (x%m + e) = 0 := by
    rw [abs_le] at he
    let r := x%m + e
    have hr : 0 ≤ r ∧ r < (m:ℤ) := by unfold r; omega
    have hl : r ≤ w (a r) := h e (mem_Icc.mpr he)
    have hb' : w (a r)-r ≡ w (b r) [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      convert Int.modEq_iff_dvd.mp (hf r) using 1
      unfold f
      ring
    have hu := mem_box.mp (hw (a r))
    have hv := mem_box.mp (hw (b r))
    change (w (a r)-r) % (m:ℤ) = w (b r) % m at hb'
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt hv.1 hv.2] at hb'
    have hh := spec r
    rw [Int.emod_eq_of_lt hr.1 hr.2] at hh
    unfold f at hh
    change T r = 0
    apply mul_left_cancel₀ hp.ne'
    linarith
  change T y = T x
  have h1 := sh (x%m+(y-x)) (x/m)
  have h2 := sh (x%m+0) (x/m)
  rw [zero _ hy, show x%m+(y-x)+m*(x/m) = y by linarith [Int.emod_add_mul_ediv x (m:ℤ)]] at h1
  rw [zero 0 (by norm_num),add_zero,Int.emod_add_mul_ediv] at h2
  exact h1.trans h2.symm

end CyclicBasis

/-! ## 4. Singer sets from the cubic finite field -/

namespace CyclicBasis

open Polynomial

def period (q : ℕ) := q^2+q+1

lemma period_pos (q) : 0 < period q := Nat.succ_pos _

/-- The equation for a trace-zero element after division by that element. -/
lemma trace_root {K : Type} [Field K] {q : ℕ} (hq : 2 ≤ q) {x : K} (hx : x ≠ 0)
    (h : x+x^q+(x^q)^q = 0) : 1+x^(q-1)+(x^(q-1))^(q+1) = 0 := by
  apply mul_right_cancel₀ hx
  rw [add_mul, add_mul, one_mul,zero_mul,← pow_succ,← pow_mul,← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ q),show (q-1)*(q+1)+1=q*q by
      have he : q-1+1=q := by omega
      nlinarith, pow_mul]
  exact h

lemma root_bound {K : Type} [Field K] [DecidableEq K] (w : Kˣ) {m q : ℕ}
    (hw : orderOf w = m) :
    ((range m).filter fun i =>
      (1 : K) + (w : K)^i + ((w : K)^i)^(q+1) = 0).card ≤ q+1 := by
  classical
  let P : K[X] := 1+X+X^(q+1)
  have hp : P ≠ 0 := by
    intro he
    have := congrArg (eval (0:K)) he
    simp [P] at this
  have deg : P.natDegree ≤ q+1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      simp
    · simp
  apply le_trans _ ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans deg))
  refine card_le_card_of_injOn (fun i => (w:K)^i) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp]
    simpa [P] using (mem_filter.mp hi).2
  · intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have he : w^i = w^j := Units.ext (by simpa using e)
    rwa [pow_inj_mod,hw,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] at he

theorem singer (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) :
    ∃ A : Finset ℤ, Full (period (p^k)) A ∧ A.card ≤ p^k+1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p (3*k)
  let q := p^k
  let m := period q
  have hm : 1 < m := by
    have : 0 < q := pow_pos hp.pos _
    unfold m period
    omega
  have hq : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow hk.ne' p)
  have hK : Nat.card K = q^3 := by
    rw [GaloisField.card _ _ (by omega),Nat.mul_comm,pow_mul]
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Kˣ)
  have ord : orderOf g = (q-1)*m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,hK]
    unfold m period
    have := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have e : q^3 = (q-1)*(q^2+q+1)+1 := by
      have a := congrArg (fun x : ℕ => x*(q^2+q+1)) this
      nlinarith
    omega
  let w := g^(q-1)
  have hw : orderOf w = m := by
    have h : orderOf g ≠ 0 := by rw [ord]; exact (Nat.mul_pos (by omega) (by omega)).ne'
    have hd : m ∣ orderOf g := by rw [ord]; exact dvd_mul_left _ _
    simpa only [ord,Nat.mul_div_cancel _ (by omega : 0 < m)] using orderOf_pow_orderOf_div h hd
  let S := (range m).filter fun i =>
    (1:K)+(w:K)^i+((w:K)^i)^(q+1)=0
  let A := S.image (fun n : ℕ => (n:ℤ))
  have memA (j : ℕ) (h : (g:K)^j + ((g:K)^j)^q + (((g:K)^j)^q)^q = 0) :
      ((j % m : ℕ):ℤ) ∈ A := by
    have e : w^(j%m) = w^j := by rw [pow_inj_mod,hw,Nat.mod_mod]
    have v : (w:K)^(j%m) = ((g:K)^j)^(q-1) := by
      rw [← Units.val_pow_eq_pow_val,e]
      simp only [w,Units.val_pow_eq_pow_val,← pow_mul,mul_comm]
    refine mem_image.mpr ⟨j%m,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩,rfl⟩
    rw [v]
    exact trace_root hq (pow_ne_zero _ (Units.ne_zero _)) h
  let : Fintype K := Fintype.ofFinite K
  let F := iterateFrobenius K p k
  have F3 (x : K) : F (F (F x)) = x := by
    change ((x^q)^q)^q = x
    rw [← pow_mul,← pow_mul,show q*(q*q)=q^3 by ring,← hK,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have cover (d : ℕ) (ld : 0 < d) (ud : d < m) :
      ∃ a ∈ A, ∃ b ∈ A, (d:ℤ) ≡ a-b [ZMOD (m:ℤ)] := by
    let c : K := (g:K)^d
    have hc : F c ≠ c := by
      intro eq
      change c^q = c at eq
      have he : c^(q-1) = 1 := by
        apply mul_right_cancel₀ (show c ≠ 0 from pow_ne_zero _ (Units.ne_zero _))
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q),eq,one_mul]
      have hu : w^d = 1 := by
        apply Units.ext
        simp only [w,Units.val_pow_eq_pow_val,Units.val_one,← pow_mul]
        rw [mul_comm (q-1) d,pow_mul]
        exact he
      have := orderOf_dvd_iff_pow_eq_one.mpr hu
      rw [hw] at this
      exact (not_le_of_gt ud) (Nat.le_of_dvd ld this)
    let y := F c - F (F c)
    have hy : y ≠ 0 := sub_ne_zero.mpr (fun e => hc (F.injective e.symm))
    obtain ⟨j,hj⟩ : Units.mk0 y hy ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      apply hg
    have e : (g:K)^j = y := by simpa using congrArg Units.val hj
    have h1 : F (F y) + F y + y = 0 := by
      simp only [y,map_sub,F3]
      ring
    have h2 : c*y + F (c*y) + F (F (c*y)) = 0 := by
      simp only [y,map_mul,map_sub,F3]
      ring
    have a := memA (d+j) (by rw [pow_add,e]; exact h2)
    have b := memA j (by rw [e]; change y+F y+F (F y)=0; linear_combination h1)
    refine ⟨_,a,_,b,?_⟩
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_add]
    have hleft : ((d:ℤ)+j)%m ≡ (d:ℤ)+j [ZMOD (m:ℤ)] := Int.emod_emod _ _
    have hright : (j:ℤ)%m ≡ j [ZMOD (m:ℤ)] := Int.emod_emod _ _
    simpa using (hleft.sub hright).symm
  refine ⟨A,?_,card_image_le.trans (root_bound w (q:=q) hw)⟩
  intro x
  let d := (x%(m:ℤ)).toNat
  have hp' : 0 < (m:ℤ) := by omega
  have ed : (d:ℤ) = x%m := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hd : d < m := by have := Int.emod_lt_of_pos x hp'; omega
  have eq : x ≡ (d:ℤ) [ZMOD (m:ℤ)] := by rw [ed]; exact (Int.emod_emod _ _).symm
  by_cases h : d = 0
  · obtain ⟨a,ha,_⟩ := cover 1 (by decide) hm
    exact ⟨a,ha,a,ha,by simpa [h] using eq⟩
  obtain ⟨a,ha,b,hb,hc⟩ := cover d (by omega) hd
  exact ⟨_,ha,_,hb,eq.trans hc⟩
end CyclicBasis

/-! ## 5. Approximating every large scale -/

namespace CyclicBasis

def scale (a b : ℕ) : ℝ := 2^a*3^b

lemma scale_pos (a b : ℕ) : 0 < scale a b := by unfold scale; positivity

lemma uneven {i j : ℕ} (hij : i < j) (u v : ℕ) :
    scale i u ≠ scale j v := by
  unfold scale
  intro e
  have e' : 2^i*3^u = 2^j*3^v := by exact_mod_cast e
  rw [show j=i+(j-i) by omega, pow_add, mul_assoc] at e'
  have hh := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) e'
  have h : 2 ∣ 3^u := by
    rw [hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j-i ≠ 0)) _
  have h3 := (by decide : Nat.Prime 2).dvd_of_dvd_pow h
  exact (by decide : ¬ 2 ∣ 3) h3

lemma ratio_close {c : ℝ} (hc : 1 < c) :
    ∃ a b i j, 1 < scale a b / scale i j ∧ scale a b / scale i j < c := by
  have cp : 0 < c := by linarith
  choose f hf using fun i : ℕ =>
    exists_nat_pow_near (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i))
      (by norm_num : (1:ℝ) < 3)
  let r (i : ℕ) := (2:ℝ)^i/3^f i
  have lo (i) : 1 ≤ r i := (one_le_div (by positivity)).mpr (hf i).1
  have hi (i) : r i < 3 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 3^f i)).mpr
    simpa [pow_succ'] using (hf i).2
  choose g hg using fun i => exists_nat_pow_near (lo i) hc
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3:ℝ) hc
  have maps : Set.MapsTo g ↑(range (n+1)) ↑(range n) := by
    intro i _
    exact mem_range.mpr ((pow_lt_pow_iff_right₀ hc).mp ((hg i).1.trans_lt ((hi i).trans hn)))
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  have lt (a b : ℕ) (e : g a = g b) : scale a (f b) < c*scale b (f a) := by
    have hh : r a < c*r b := by
      apply (hg a).2.trans_le
      rw [e,pow_succ']
      exact mul_le_mul_of_nonneg_left (hg b).1 cp.le
    unfold r at hh
    rw [← mul_div_assoc] at hh
    have hh' := (div_lt_div_iff₀ (by positivity : 0 < (3:ℝ)^f a)
      (by positivity : 0 < (3:ℝ)^f b)).mp hh
    simpa only [scale,mul_assoc] using hh'
  have he : scale i (f j) ≠ scale j (f i) :=
    (lt_or_gt_of_ne ne).elim (fun h => uneven h _ _) (fun h => (uneven h _ _).symm)
  rcases lt_or_gt_of_ne he with h|h
  · exact ⟨j,f i,i,f j,(one_lt_div (scale_pos _ _)).mpr h,
      (div_lt_iff₀ (scale_pos _ _)).mpr (lt _ _ eq.symm)⟩
  · exact ⟨i,f j,j,f i,(one_lt_div (scale_pos _ _)).mpr h,
      (div_lt_iff₀ (scale_pos _ _)).mpr (lt _ _ eq)⟩

theorem dense_scale (K : ℕ) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ a b, K ≤ a ∧ K ≤ b ∧ x ≤ scale a b ∧ scale a b ≤ c*x := by
  obtain ⟨a,b,i,j,l,u⟩ := ratio_close hc
  let r := scale a b / scale i j
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2:ℝ) l
  let z := scale K K * scale i j ^ n
  have zp : 0 < z := mul_pos (scale_pos ..) (pow_pos (scale_pos ..) _)
  filter_upwards [eventually_ge_atTop z] with x hx
  obtain ⟨h,lh,uh⟩ := exists_nat_pow_near ((one_le_div zp).mpr hx) (by norm_num : (1:ℝ) < 2)
  let y := (2:ℝ)^h*z
  have yp : 0 < y := mul_pos (by positivity) zp
  have low : y ≤ x := (le_div_iff₀ zp).mp lh
  have high : x < 2*y := by
    simpa only [pow_succ',mul_assoc,y] using (div_lt_iff₀ zp).mp uh
  obtain ⟨k,lk,uk⟩ := exists_nat_pow_near ((one_le_div yp).mpr low) l
  have kn : k+1 ≤ n := by
    have : r^k < r^n := lk.trans_lt (((div_lt_iff₀ yp).mpr high).trans hn)
    exact (pow_lt_pow_iff_right₀ l).mp this
  let t := k+1
  have e : scale (h+K+a*t+i*(n-t)) (K+b*t+j*(n-t)) = r^t*y := by
    have p := (pow_ne_zero t (scale_pos i j).ne')
    unfold r y z
    rw [div_pow,show n = t+(n-t) from (Nat.add_sub_of_le kn).symm,pow_add (scale i j) t (n-t)]
    rw [show t + (n-t) - t = n-t by omega]
    have eq : scale a b ^ t / scale i j ^ t *
        (2^h * (scale K K * (scale i j ^ t * scale i j ^ (n-t)))) =
        2^h * scale K K * scale a b ^ t * scale i j ^ (n-t) := by
      field_simp
    rw [eq]
    simp only [scale,pow_add,pow_mul,mul_pow]
    ring
  refine ⟨h+K+a*t+i*(n-t),K+b*t+j*(n-t),by omega,
    by omega, ?_,?_⟩
  · rw [e]
    exact ((div_lt_iff₀ yp).mp uk).le
  rw [e,show t=k+1 from rfl,pow_succ',mul_assoc]
  exact mul_le_mul u.le ((le_div_iff₀ yp).mp lk)
    (mul_pos (pow_pos (by linarith : 0 < r) _) yp).le (by linarith)
end CyclicBasis

/-! ## 6. Cyclic minimum and the finite repair bound -/

namespace CyclicBasis

/-- Minimum number of marks covering every cyclic displacement. -/
def delta (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (ZMod n), A.card = k ∧
    ∀ x : ZMod n, ∃ a ∈ A, ∃ b ∈ A, x = a - b}

lemma lower {N : ℕ} (hn : 0 < N) : N ≤ delta N * delta N := by
  classical
  let : NeZero N := ⟨hn.ne'⟩
  have h : Set.Nonempty {k : ℕ | ∃ A : Finset (ZMod N), A.card = k ∧
      ∀ x : ZMod N, ∃ a ∈ A, ∃ b ∈ A, x = a - b} :=
    ⟨_,univ,rfl,fun x => ⟨x,mem_univ _,0,mem_univ _,(sub_zero _).symm⟩⟩
  obtain ⟨A,eq,ha⟩ := Nat.sInf_mem h
  have sub : (univ : Finset (ZMod N)) ⊆ (A ×ˢ A).image (fun p => p.1-p.2) := by
    intro x _
    obtain ⟨a,ha,b,hb,he⟩ := ha x
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he.symm⟩
  have he := (card_le_card sub).trans card_image_le
  rw [card_product,card_univ,ZMod.card,eq] at he
  exact he

lemma delta_le {N : ℕ} (hn : 0 < N) (A : Finset ℤ)
    (cov : ∀ d ∈ box N, ∃ a ∈ A, ∃ b ∈ A, d ≡ a-b [ZMOD (N:ℤ)]) :
    delta N ≤ A.card := by
  classical
  let : NeZero N := ⟨hn.ne'⟩
  let f : ℤ → ZMod N := fun x => x
  refine le_trans (b := (A.image f).card) (Nat.sInf_le ?_) card_image_le
  refine ⟨_,rfl,?_⟩
  intro x
  have h : (x.val:ℤ) ∈ box N := mem_box.mpr ⟨by positivity, by exact_mod_cast x.val_lt⟩
  obtain ⟨a,ha,b,hb,e⟩ := cov _ h
  refine ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,?_⟩
  simpa [f] using (ZMod.intCast_eq_intCast_iff _ _ N).mpr e

lemma repair (B : ℕ) (E : Finset ℤ) :
    ∃ A : Finset ℤ, (A.card:ℝ) ≤ 2*Real.sqrt (E.card*B)+E.card+1 ∧
      ∀ z ∈ E, ∀ t ∈ box B, ∃ a ∈ A, ∃ b ∈ A, t+B*z = a-b := by
  let L := Nat.sqrt (E.card*B) + 1
  let Q := B/L+1
  let U := (box L).image (fun u => -u)
  let V := (E ×ˢ box Q).image (fun p => (B:ℤ)*p.1+L*p.2)
  have lp : 0 < L := Nat.succ_pos _
  refine ⟨U ∪ V,?_,?_⟩
  · have su : U.card ≤ L := card_image_le.trans_eq (card_box _)
    have sv : V.card ≤ E.card*Q := by
      apply card_image_le.trans
      rw [card_product,card_box]
    have h : E.card*(B/L) ≤ L-1 := by
      have x : E.card*B < L*L := by
        simpa only [L,pow_two] using Nat.lt_succ_sqrt (E.card*B)
      have hh := Nat.mul_le_mul_left E.card (Nat.div_mul_le_self B L)
      rw [← mul_assoc] at hh
      have h' := Nat.lt_of_mul_lt_mul_right (hh.trans_lt x)
      omega
    have ca : (U ∪ V).card ≤ 2*Nat.sqrt (E.card*B)+E.card+1 := by
      have := card_union_le U V
      rw [show Q=B/L+1 by rfl, mul_add, mul_one] at sv
      unfold L at *
      omega
    have ss : (Nat.sqrt (E.card*B):ℝ) ≤ Real.sqrt ((E.card:ℝ)*B) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' (E.card*B)
    have cb : ((U ∪ V).card:ℝ) ≤ 2*(Nat.sqrt (E.card*B):ℝ)+E.card+1 := by exact_mod_cast ca
    linarith
  intro z hz t ht
  obtain ⟨l,u⟩ := mem_box.mp ht
  have l' : (0:ℤ) < L := by exact_mod_cast lp
  have hq : t/L ∈ box Q := by
    apply mem_box.mpr
    unfold Q
    rw [Int.natCast_add (B/L) 1, Int.natCast_one,Int.natCast_ediv B L]
    exact ⟨Int.ediv_nonneg l l'.le,by
      rw [Int.ediv_lt_iff_lt_mul l']
      have := Int.emod_lt_of_pos (B:ℤ) l'
      linarith [Int.emod_add_mul_ediv (B:ℤ) (L:ℤ)]⟩
  refine ⟨_,mem_union_right _ (mem_image.mpr ⟨(z,t/L),mem_product.mpr ⟨hz,hq⟩,rfl⟩),
    _,mem_union_left _ (mem_image_of_mem _ (in_box lp t)),?_⟩
  dsimp [residue]
  linarith [Int.emod_add_mul_ediv t (L:ℤ)]

theorem finite_bound {B m N : ℕ} (d : Digit m) (b : Digit B) (k : ℕ)
    (G : Finset ℤ) (lock : d.Locks G) (hn : 0 < N)
    (lo : (m:ℤ)^k*B - N < B) (hi : (N:ℤ) ≤ (m:ℤ)^k*B) :
    (delta N : ℝ) ≤ b.A.card * (d.A.card:ℝ)^k +
      (2*Real.sqrt ((((box m \ G).card:ℝ)^k)*B) + ((box m \ G).card:ℝ)^k + 1) := by
  obtain ⟨E,hE,he⟩ := d.absorb G lock k
  obtain ⟨A,sz,cov⟩ := repair B E
  let U := joinMarks B b.A (d.tower k)
  have us : U.card ≤ b.A.card*d.A.card^k :=
    (size_join ..).trans (Nat.mul_le_mul_left _ (d.tower_size k))
  have h : delta N ≤ (U ∪ A).card := by
    apply delta_le hn
    intro x hx
    obtain ⟨h0,h1⟩ := mem_box.mp hx
    have bp : (0:ℤ) < B := by exact_mod_cast b.pos
    have hz : 0 ≤ x/B ∧ x/B < (m:ℤ)^k :=
      ⟨Int.ediv_nonneg h0 bp.le,(Int.ediv_lt_iff_lt_mul bp).mpr (h1.trans_le hi)⟩
    have e := Int.emod_add_mul_ediv x (B:ℤ)
    by_cases hj : x/B ∈ E
    · obtain ⟨a,ha,c,hc,hac⟩ := cov _ hj _ (in_box b.pos x)
      exact ⟨_,mem_union_right _ ha,_,mem_union_right _ hc,
        congrArg (fun y => y%(N:ℤ)) (e.symm.trans hac)⟩
    have hsync := he (x/B) (by rw [Int.emod_eq_of_lt hz.1 hz.2]; exact hj)
    obtain ⟨a,ha,c,hc,hac⟩ := d.transfer b k N lo hi _ _ hz (in_box b.pos x) hsync
    exact ⟨_,mem_union_left _ ha,_,mem_union_left _ hc,(show x ≡ residue B x + B*(x/B) [ZMOD (N:ℤ)] from congrArg (fun y => y%(N:ℤ)) e.symm).trans hac⟩
  have hr : (E.card:ℝ) ≤ ((box m \ G).card:ℝ)^k := by exact_mod_cast hE
  have h' : (delta N:ℝ) ≤ b.A.card * (d.A.card:ℝ)^k + (A.card:ℝ) := by
    exact_mod_cast h.trans ((card_union_le _ _).trans (Nat.add_le_add us le_rfl))
  refine h'.trans (add_le_add le_rfl (sz.trans ?_))
  gcongr
end CyclicBasis

/-! ## 7. Choosing the two digit sizes -/

namespace CyclicBasis


lemma Full.join {m n : ℕ} {A B : Finset ℤ} (a : Full m A) (b : Full n B) :
    Full (m*n) (joinMarks m A B) := by
  intro x
  obtain ⟨u,hu,v,hv,h⟩ := a x
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h.symm
  obtain ⟨r,hr,s,hs,e⟩ := b t
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp e.symm
  obtain ⟨i,hi,j,hj,eq⟩ := pair_join m
    (show ∃ a ∈ A, ∃ c ∈ A, u-v = a-c from ⟨_,hu,_,hv,rfl⟩)
    (show ∃ a ∈ B, ∃ c ∈ B, r-s = a-c from ⟨_,hr,_,hs,rfl⟩)
  refine ⟨i,hi,j,hj,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨w,?_⟩)⟩
  rw [Int.natCast_mul,← eq]
  linear_combination ht + (m:ℤ)*hw

lemma seed_size (q : ℕ) : (q:ℝ) ≤ Real.sqrt (period q) ∧
    Real.sqrt (period q) ≤ (q:ℝ)+1 := by
  have he : (period q:ℝ) = (q:ℝ)^2+q+1 := by simp [period]
  rw [he]
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith [(Nat.cast_nonneg (α:=ℝ) q)])
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith [(Nat.cast_nonneg (α:=ℝ) q)]⟩

lemma threshold {c : ℝ} (hc : 1 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ p a : ℕ, 2 ≤ p → K ≤ a →
      256 ≤ period (p^a) ∧ (p:ℝ)^a+1 ≤ c*(p:ℝ)^a := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max 256 (1/(c-1))) (by norm_num : (1:ℝ)<2)
  refine ⟨k+1,by omega,?_⟩
  intro p a hp ha
  have hh := hk.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show k ≤ a by omega)).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp : (2:ℝ) ≤ p) a))
  obtain ⟨l,u⟩ := max_lt_iff.mp hh
  have ho : 256 < p^a := by exact_mod_cast l
  exact ⟨by unfold period; omega,by linarith [(div_lt_iff₀ (by linarith : 0 < c-1)).mp u]⟩

theorem bottom {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ (B : ℕ) (b : Digit B), x ≤ Real.sqrt B ∧
      Real.sqrt B ≤ c^3*x ∧ (b.A.card:ℝ) ≤ c^3*x := by
  obtain ⟨K,hk,h⟩ := threshold hc
  filter_upwards [dense_scale K hc] with x hx
  obtain ⟨i,j,hi,hj,lo,up⟩ := hx
  obtain ⟨A,ha,sa⟩ := singer 2 i (by decide) (by omega)
  obtain ⟨B,hb,sb⟩ := singer 3 j (by decide) (by omega)
  obtain ⟨l1,u1⟩ := h 2 i le_rfl hi
  obtain ⟨l2,u2⟩ := h 3 j (by decide) hj
  norm_num at u1 u2
  have large : 256 ≤ period (2^i) * period (3^j) :=
    l1.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨b,_,hs,_,_⟩ := build_digit large (ha.join hb)
  have e : (((2:ℕ)^i+1:ℕ):ℝ)*(((3:ℕ)^j+1:ℕ):ℝ) ≤ c^3*x := by
    push_cast
    calc
      _ ≤ c*2^i * (c*3^j) := mul_le_mul u1 u2 (by positivity) (mul_nonneg (by linarith) (by positivity))
      _ = c^2 * scale i j := by unfold scale; ring
      _ ≤ c^2 * (c*x) := mul_le_mul_of_nonneg_left up (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨l,r⟩ := seed_size (2^i)
  obtain ⟨l',r'⟩ := seed_size (3^j)
  refine ⟨_,b,?_,?_,?_⟩
  · rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
    apply lo.trans
    unfold scale
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_le_mul l l' (by positivity) (by positivity)
  · rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
    refine le_trans ?_ e
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul r r' (by positivity) (by positivity)
  · apply le_trans _ e
    exact_mod_cast hs.trans ((size_join ..).trans (Nat.mul_le_mul sa sb))

lemma near_one {f : ℝ → ℝ} {y : ℝ} (hf : ContinuousAt f 1) (hy : f 1 < y) :
    ∃ t, 1 < t ∧ f t < y := by
  have h : ∀ᶠ t in 𝓝[>] (1:ℝ), f t < y :=
    (hf.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  have u : ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  exact (u.and h).exists

theorem top_digit {s : ℝ} (hs : 0 < s) :
    ∃ (m k : ℕ) (d : Digit m) (G : Finset ℤ), d.Locks G ∧
      (d.A.card:ℝ)^k + 2*Real.sqrt (((box m \ G).card:ℝ)^k) ≤
        (1+3*s)*Real.sqrt ((m^k:ℕ):ℝ) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < s^2 by positivity)
    (by norm_num : (31:ℝ)/32 < 1)
  obtain ⟨t,ht,tu⟩ := near_one (f:=fun t => t^k) (y:=1+s)
    (by fun_prop) (by simp [hs])
  obtain ⟨K,lk,h⟩ := threshold ht
  obtain ⟨lm,um⟩ := h 2 K le_rfl le_rfl
  obtain ⟨A,ha,sa⟩ := singer 2 K (by decide) lk
  let m := period (2^K)
  obtain ⟨d,G,sd,sg,lock⟩ := build_digit lm ha
  refine ⟨m,k,d,G,lock,?_⟩
  have price : (d.A.card:ℝ) ≤ t * Real.sqrt m := by
    have hA : (d.A.card:ℝ) ≤ ((2:ℕ):ℝ)^K + 1 := by exact_mod_cast sd.trans sa
    exact hA.trans (um.trans (mul_le_mul_of_nonneg_left
      (by simpa using (seed_size (2^K)).1) (by linarith)))
  have main : (d.A.card:ℝ)^k ≤ (1+s)*Real.sqrt ((m^k:ℕ):ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) price k).trans
    have sq : Real.sqrt ((m:ℝ)^k) = (Real.sqrt m)^k := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,
        Nat.mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [mul_pow,Nat.cast_pow,sq]
    exact mul_le_mul_of_nonneg_right tu.le (by positivity)
  have aux : ((box m \ G).card:ℝ) ≤ 31/32*m := by
    have gg : 32*(((box m \ G).card):ℝ) ≤ 31*(m:ℝ) := by exact_mod_cast sg
    linarith
  have err : Real.sqrt (((box m \ G).card:ℝ)^k) ≤ s*Real.sqrt ((m^k:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) aux k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hk.le (by positivity)
  linarith
end CyclicBasis

/-! ## 8. The asymptotic formula -/

namespace CyclicBasis

lemma fit {M B N : ℕ} {t : ℝ} (hm : 1 ≤ M) (hn : 0 < N)
    (ht : ((M:ℝ)-1)*t^6 < M)
    (hl : Real.sqrt N / Real.sqrt M ≤ Real.sqrt B)
    (hu : Real.sqrt B ≤ t^3 * (Real.sqrt N / Real.sqrt M)) :
    (M:ℤ)*B-N < B ∧ (N:ℤ) ≤ (M:ℤ)*B := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have ms : 0 < Real.sqrt M := by positivity
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl' := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((div_le_iff₀ ms).mp hl) 2
  rw [mul_pow,Real.sq_sqrt np.le,Real.sq_sqrt mp.le, Real.sq_sqrt (by positivity)] at hl'
  rw [← mul_div_assoc] at hu
  have hu' := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ms).mp hu) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt np.le,Real.sq_sqrt mp.le,
    Real.sq_sqrt (by positivity),← pow_mul] at hu'
  have h : ((M:ℝ)-1)*B < N := by
    apply lt_of_mul_lt_mul_right _ mp.le
    have h1 : 0 ≤ (M:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm)
    calc
      _ = ((M:ℝ)-1)*(B*M) := by ring
      _ ≤ ((M:ℝ)-1)*(t^6*N) := mul_le_mul_of_nonneg_left hu' h1
      _ = ((M:ℝ)-1)*t^6*N := by ring
      _ < M*N := mul_lt_mul_of_pos_right ht np
      _ = _ := by ring
  have hr : (M:ℝ)*B-N < B ∧ (N:ℝ) ≤ (M:ℝ)*B := ⟨by linarith,by linarith⟩
  exact_mod_cast hr

lemma sqrt_large : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem upper (c : ℝ) (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop, (delta N:ℝ)/Real.sqrt N < c := by
  let s := (c-1)/4
  have hs : 0 < s := by unfold s; linarith
  obtain ⟨m,k,d,G,lock,price⟩ := top_digit hs
  let M := m^k
  have hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ d.pos.ne')
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have ms : 0 < Real.sqrt M := by positivity
  let H := ((box m \ G).card:ℝ)^k
  have hp : 0 ≤ H := by unfold H; positivity
  let f := fun t : ℝ => max ((1+3*s)*t^3-c) (((M:ℝ)-1)*t^6-M)
  have hf : ContinuousAt f 1 := by unfold f; fun_prop
  obtain ⟨t,ht,th⟩ := near_one (y:=0) hf (by
    unfold f s
    simp only [one_pow,mul_one,max_lt_iff]
    constructor <;> linarith)
  obtain ⟨ta,tb⟩ := max_lt_iff.mp th
  have tp : 0 < t := by linarith
  have gap : 0 < c-(1+3*s)*t^3 := by linarith
  have growing : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)/Real.sqrt M) atTop atTop :=
    sqrt_large.atTop_div_const ms
  filter_upwards [eventually_gt_atTop 0, growing.eventually (bottom ht),
    sqrt_large.eventually (eventually_gt_atTop ((H+1)/(c-(1+3*s)*t^3)))] with N hn seeds hn'
  obtain ⟨B,b,l,u,sz⟩ := seeds
  have hm' : ((M:ℝ)-1)*t^6 < M := by linarith
  obtain ⟨lo,hi⟩ := fit hm hn hm' l u
  unfold M at lo hi
  rw [Int.natCast_pow] at lo hi
  have h := finite_bound d b k G lock hn lo hi
  rw [Real.sqrt_mul hp] at h
  apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt N)).mpr
  let x := t^3 * (Real.sqrt N / Real.sqrt M)
  have hx : 0 ≤ x := by unfold x; positivity
  have hprice : (d.A.card:ℝ)^k + 2*Real.sqrt H ≤ (1+3*s)*Real.sqrt M := price
  calc
    (delta N:ℝ) ≤ b.A.card * (d.A.card:ℝ)^k +
        (2*(Real.sqrt H*Real.sqrt B) + H + 1) := h
    _ ≤ x * (d.A.card:ℝ)^k + (2*(Real.sqrt H*x)+H+1) := by
      have h1 := mul_le_mul_of_nonneg_right sz (show 0 ≤ (d.A.card:ℝ)^k by positivity)
      have h2 := mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg H)
      unfold x
      linarith
    _ = ((d.A.card:ℝ)^k + 2*Real.sqrt H)*x + (H+1) := by ring
    _ ≤ (1+3*s)*Real.sqrt M*x + (H+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hprice hx) le_rfl
    _ = (1+3*s)*t^3*Real.sqrt N + (H+1) := by
      unfold x
      field_simp
    _ < c*Real.sqrt N := by linarith [(div_lt_iff₀ gap).mp hn']

/-- Banakh and Gavrylkiv, Problem 4.20. -/
theorem problem420 :
    Tendsto (fun N : ℕ => (delta N:ℝ) / Real.sqrt N) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,upper⟩
  intro a ha
  filter_upwards [eventually_gt_atTop 0] with N hn
  have h : Real.sqrt N ≤ (delta N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [pow_two]
    exact_mod_cast lower hn
  exact ha.trans_le ((one_le_div (by positivity : 0 < Real.sqrt N)).mpr h)
end CyclicBasis

/-! ## 9. Prime and prime-power consequences -/

namespace CyclicBasis

theorem problem421 :
    Tendsto (fun i : ℕ => (delta (Nat.nth Nat.Prime i):ℝ) /
      Real.sqrt (Nat.nth Nat.Prime i)) atTop (𝓝 1) :=
  problem420.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

theorem problem422 (p : ℕ) (hp : p.Prime) :
    Tendsto (fun k : ℕ => (delta (p^k):ℝ) / Real.sqrt ((p^k:ℕ):ℝ)) atTop (𝓝 1) :=
  problem420.comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)

theorem problem423 :
    limsup (fun n : ℕ => (delta n:ℝ) / Real.sqrt n) atTop =
    limsup (fun i : ℕ => (delta (Nat.nth Nat.Prime i):ℝ) /
      Real.sqrt (Nat.nth Nat.Prime i)) atTop :=
  problem420.limsup_eq.trans problem421.limsup_eq.symm
end CyclicBasis

/- Axiom reports for the definitions and results above. -/

theorem solution :
    Tendsto (fun n : ℕ =>
    ((sInf {k : ℕ | ∃ A : Finset (ZMod n), A.card = k ∧
      ∀ x : ZMod n, ∃ a ∈ A, ∃ b ∈ A, x = a - b} : ℕ) : ℝ) /
      Real.sqrt n) atTop (𝓝 1) := CyclicBasis.problem420
