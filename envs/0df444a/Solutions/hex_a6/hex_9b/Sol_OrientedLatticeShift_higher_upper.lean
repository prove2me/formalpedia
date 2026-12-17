-- Prove2me | solution 1 for OrientedLatticeShift.higher_upper
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T07:47:06.40194+00:00
-- url     : https://prove2.me/submissions/1878f40f-a2e3-4883-8fd9-a8631a3576be

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Affine
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Topology.Homotopy.Product
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

/-- The integer sup metric. -/
def δ (g h : Lattice d) : ℕ := Finset.univ.sup fun i => (g i - h i).natAbs

theorem δ_le {g h : Lattice d} {r : ℕ} :
    δ g h ≤ r ↔ ∀ i, (g i - h i).natAbs ≤ r := by
  simp [δ, Finset.sup_le_iff]

@[simp] theorem δ_self (g : Lattice d) : δ g g = 0 := by simp [δ]
theorem δ_comm (g h : Lattice d) : δ g h = δ h g := by
  unfold δ
  congr 1
  funext i
  omega

theorem δ_triangle (g h k : Lattice d) : δ g k ≤ δ g h + δ h k := by
  apply δ_le.mpr
  intro i
  have e := δ_le.mp (le_refl (δ g h)) i
  have f := δ_le.mp (le_refl (δ h k)) i
  omega

@[simp] theorem δ_add (g h k : Lattice d) : δ (g + k) (h + k) = δ g h := by
  simp [δ]

@[simp] theorem δ_sub (g h : Lattice d) : δ (g - h) 0 = δ g h := by
  simp [δ]

@[simp] theorem δ_zero_sub (g h : Lattice d) : δ 0 (g - h) = δ g h := by
  rw [δ_comm,δ_sub]

abbrev Ball (d r : ℕ) := {g : Lattice d // δ g 0 ≤ r}

instance ballFinite (r : ℕ) : Finite (Ball d r) := by
  let f : Ball d r → Fin d → Fin (2*r+1) := fun v i =>
    ⟨(v.val i + r).toNat, by
      have hi := δ_le.mp v.property i
      rw [Pi.zero_apply] at hi
      omega⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  funext i
  have hg := δ_le.mp g.property i
  have hh := δ_le.mp h.property i
  have e : (g.val i + r).toNat = (h.val i + r).toNat := congrArg Fin.val (congrFun he i)
  rw [Pi.zero_apply] at hg hh
  omega

theorem δ_neg (g : Lattice d) : δ (-g) 0 = δ g 0 := by simp [δ]

theorem δ_plus (g h : Lattice d) : δ (g+h) 0 ≤ δ g 0 + δ h 0 := by
  have e := δ_triangle (g+h) h 0
  rw [show δ (g+h) h = δ g 0 by simpa using δ_add g 0 h] at e
  exact e

end Grid
end OrientedLatticeShift

open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

@[simp] theorem tr_zero (x : FreePart d) : translate 0 x = x := by
  apply Subtype.ext
  funext t
  simp [translate, shift]

theorem tr_add (g h : Lattice d) (x : FreePart d) :
    translate g (translate h x) = translate (g + h) x := by
  apply Subtype.ext
  funext t
  simp [translate, shift, add_assoc]

theorem tr_inj (x : FreePart d) : Function.Injective (fun g => translate g x) := by
  intro g h e
  have he : translate (g - h) x = x := by
    rw [show g - h = -h + g by abel, ← tr_add,show translate g x = translate h x from e,
      tr_add, neg_add_cancel,tr_zero]
  exact sub_eq_zero.mp (x.property _ (congrArg Subtype.val he))

theorem tr_cont (g : Lattice d) : Continuous (@translate d g) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun h => (continuous_apply (h + g)).comp continuous_subtype_val

/-- Separation is measured along each orbit. -/
def Apart (r : ℕ) (A : Set (FreePart d)) : Prop :=
  ∀ x ∈ A, ∀ g : Lattice d, δ g 0 ≤ r → translate g x ∈ A → g = 0

theorem apart_pair {A : Set (FreePart d)} {r : ℕ} (ha : Apart r A) {x : FreePart d}
    {g h : Lattice d} (hg : translate g x ∈ A) (hh : translate h x ∈ A)
    (hne : δ g h ≤ r) : g = h := by
  apply sub_eq_zero.mp
  exact ha _ hh (g - h) (by rw [δ_sub]; exact hne)
    (by rw [tr_add,sub_add_cancel]; exact hg)

theorem apart_neighborhood (x : FreePart d) (r : ℕ) :
    ∃ A : Set (FreePart d), IsClopen A ∧ x ∈ A ∧ Apart r A := by
  have spot (g : Ball d r) : ∃ j, g.val ≠ 0 → x.val j ≠ x.val (j + g.val) := by
    by_cases he : g.val = 0
    · exact ⟨0,fun h => (h he).elim⟩
    by_contra! h
    exact he (x.property g.val (funext fun j => (h j).2.symm))
  choose j hj using spot
  let A (g : Lattice d) : Set (FreePart d) := {y | y.val g = x.val g}
  have ha (g : Lattice d) : IsClopen (A g) :=
    (isClopen_discrete {x.val g}).preimage
       (show Continuous (fun y : FreePart d => y.val g) from
         (continuous_apply g).comp continuous_subtype_val)
  refine ⟨⋂ g : Ball d r, A (j g) ∩ A (j g + g.val),
    isClopen_iInter_of_finite fun g => (ha _).inter (ha _),
    mem_iInter.mpr (fun _ => ⟨rfl,rfl⟩),?_⟩
  intro y hy g hg hit
  by_contra ne
  let v : Ball d r := ⟨g,hg⟩
  have hy₁ : y.val (j v + g) = x.val (j v + g) := (mem_iInter.mp hy v).2
  have hy₂ : y.val (j v + g) = x.val (j v) := (mem_iInter.mp hit v).1
  exact hj v ne (hy₂.symm.trans hy₁)

theorem apart_cover (d r : ℕ) :
    ∃ U : ℕ → Set (FreePart d), (∀ n, IsClopen (U n) ∧ Apart r (U n)) ∧
      ∀ x, ∃ n, x ∈ U n := by
  classical
  choose A ho hi ha using fun x : FreePart d => apart_neighborhood x r
  have cover : (univ : Set (FreePart d)) ⊆ ⋃ x, A x :=
    fun x _ => mem_iUnion.mpr ⟨x,hi x⟩
  obtain ⟨s,hs,hc⟩ := isLindelof_univ.elim_countable_subcover A (fun x => (ho x).2) cover
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    refine ⟨fun _ => ∅, fun _ => ⟨isClopen_empty,fun _ h => h.elim⟩,?_⟩
    intro x
    simpa using hc (mem_univ x)
  obtain ⟨e,he⟩ := Set.Countable.exists_surjective h hs
  refine ⟨fun n => A (e n),fun n => ⟨ho _, ha _⟩,?_⟩
  intro x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hc (mem_univ x))
  obtain ⟨hy,hxy⟩ := mem_iUnion.mp hy
  obtain ⟨n,hn⟩ := he ⟨y,hy⟩
  exact ⟨n, by change x ∈ A (e n); rw [hn]; exact hxy⟩

def near (r : ℕ) (A : Set (FreePart d)) : Set (FreePart d) :=
  ⋃ g : Ball d r, translate g.val ⁻¹' A

theorem near_iff {r : ℕ} {A : Set (FreePart d)} {x : FreePart d} :
    x ∈ near r A ↔ ∃ g : Lattice d, δ g 0 ≤ r ∧ translate g x ∈ A := by
  simp [near, Ball]

theorem clopen_near {A : Set (FreePart d)} (ha : IsClopen A) (r : ℕ) :
    IsClopen (near r A) :=
  isClopen_iUnion_of_finite fun _ => ha.preimage (tr_cont _)

def greedy (r : ℕ) (U : ℕ → Set (FreePart d)) : ℕ → Set (FreePart d)
  | 0 => ∅
  | n + 1 => greedy r U n ∪ (U n \ near r (greedy r U n))

theorem greedy_mono (r : ℕ) (U : ℕ → Set (FreePart d)) : Monotone (greedy r U) :=
  monotone_nat_of_le_succ fun n => by rw [greedy]; exact subset_union_left

theorem greedy_ok (r : ℕ) {U : ℕ → Set (FreePart d)}
    (hs : ∀ n, IsClopen (U n) ∧ Apart r (U n)) (n : ℕ) :
    IsClopen (greedy r U n) ∧ Apart r (greedy r U n) := by
  induction n with
  | zero => exact ⟨isClopen_empty,fun _ h => h.elim⟩
  | succ n ih =>
    rw [greedy]
    refine ⟨ih.1.union ((hs n).1.diff (clopen_near ih.1 _)),?_⟩
    intro x hx g hg hy
    rcases hx with hx|⟨hx,ex⟩ <;> rcases hy with hy|⟨hy,ey⟩
    · exact ih.2 x hx g hg hy
    · exfalso
      apply ey
      apply near_iff.mpr
      have hneg : δ (-g) 0 = δ g 0 := by simp [δ]
      exact ⟨-g,hneg ▸ hg,by rw [tr_add,neg_add_cancel,tr_zero]; exact hx⟩
    · exact (ex (near_iff.mpr ⟨g,hg,hy⟩)).elim
    · exact (hs n).2 _ hx _ hg hy

/-- A clopen maximal separated set, constructed by countably many greedy rounds.
Its complement is open because every omitted point has a nonzero witness. -/
theorem net (d r : ℕ) : ∃ A : Set (FreePart d), IsClopen A ∧ Apart r A ∧
    ∀ x, x ∈ near r A := by
  obtain ⟨U,hs,hc⟩ := apart_cover d r
  let A := ⋃ n, greedy r U n
  have ho : IsOpen A := isOpen_iUnion fun n => (greedy_ok r hs n).1.2
  have ha : Apart r A := by
    intro x hx g hg hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    exact (greedy_ok r hs (max n m)).2 _ (greedy_mono r U (le_max_left _ _) hn)
      _ hg (greedy_mono r U (le_max_right _ _) hm)
  have cover (x) : x ∈ near r A := by
    obtain ⟨n,hn⟩ := hc x
    by_cases he : x ∈ near r (greedy r U n)
    · obtain ⟨g,hg,hx⟩ := near_iff.mp he
      exact near_iff.mpr ⟨g,hg,mem_iUnion.mpr ⟨n,hx⟩⟩
    · have hx : x ∈ greedy r U (n+1) := by rw [greedy]; exact Or.inr ⟨hn,he⟩
      exact near_iff.mpr ⟨0,by simp,by rw [tr_zero]; exact mem_iUnion.mpr ⟨n+1,hx⟩⟩
  refine ⟨A,⟨isOpen_compl_iff.mp ?_,ho⟩,ha,cover⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨g,hg,hx'⟩ := near_iff.mp (cover x)
  refine ⟨translate g ⁻¹' A,?_,ho.preimage (tr_cont _),hx'⟩
  intro y hy hy'
  have he := ha _ hy' g hg hy
  rw [he,tr_zero] at hx'
  exact hx hx'

/-- A bounded palette of translates of a separated set covers at a smaller
radius. Its size is independent of the scale. -/
theorem palette (d r : ℕ) (hr : 0 < r) :
    ∃ M : Ball d 10 → Set (FreePart d),
      (∀ i, IsClopen (M i) ∧ Apart (10*r) (M i)) ∧ ∀ x, ∃ i, x ∈ near r (M i) := by
  obtain ⟨A,ho,ha,hc⟩ := net d (10*r)
  let v (i : Ball d 10) : Lattice d := fun j => r * i.val j
  refine ⟨fun i => translate (v i) ⁻¹' A,fun i => ⟨ho.preimage (tr_cont _),?_⟩,?_⟩
  · intro x hx g hg hy
    apply ha _ hx _ hg
    rw [tr_add,add_comm,← tr_add]
    exact hy
  intro x
  obtain ⟨g,hg,hx⟩ := near_iff.mp (hc x)
  have hr' : (0 : ℤ) < r := by omega
  let a : Lattice d := fun j => g j / (r : ℤ)
  have small : δ a 0 ≤ 10 := by
    apply δ_le.mpr
    intro j
    have hh := δ_le.mp hg j
    rw [Pi.zero_apply] at hh ⊢
    have hlo : (-10 : ℤ) ≤ g j / r := (Int.le_ediv_iff_mul_le hr').mpr (by omega)
    have hhi : g j / (r : ℤ) < 11 := (Int.ediv_lt_iff_lt_mul hr').mpr (by omega)
    unfold a
    omega
  let i : Ball d 10 := ⟨a,small⟩
  refine ⟨i,near_iff.mpr ⟨g - v i,?_,?_⟩⟩
  · rw [δ_sub]
    apply δ_le.mpr
    intro j
    change (g j - r * (g j / (r : ℤ))).natAbs ≤ r
    rw [← Int.emod_def]
    have h1 := Int.emod_nonneg (g j) (ne_of_gt hr')
    have h2 := Int.emod_lt_of_pos (g j) hr'
    omega
  · change translate (v i) (translate (g - v i) x) ∈ A
    rw [tr_add,add_sub_cancel]
    exact hx

end Grid
end OrientedLatticeShift

/-! Endpoint bookkeeping for paths modulo homotopy relative to the endpoints.
We use left-to-right concatenation. All product laws below have the
corresponding endpoint hypotheses. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev ClassOf {W : Type} [TopologicalSpace W] (a b : W) := Path.Homotopic.Quotient a b

structure Leg (X : Type) [TopologicalSpace X] where
  src : X
  dst : X
  cl : ClassOf src dst

namespace Leg

open Path.Homotopic.Quotient

def stop (x : X) : Leg X := ⟨x,x,Path.Homotopic.Quotient.refl x⟩

def seg {x y : X} (p : Path x y) : Leg X := ⟨x,y,Path.Homotopic.Quotient.mk p⟩

def run (p : C(I,X)) : Leg X := seg (show Path (p 0) (p 1) from ⟨p,rfl,rfl⟩)

def push (f : C(X,Y)) (p : Leg X) : Leg Y := ⟨f p.src,f p.dst,p.cl.map f⟩

instance : Inv (Leg X) where
  inv p := ⟨p.dst,p.src,p.cl.symm⟩

open Classical in
def product (p q : Leg X) : Leg X := if e : p.dst = q.src then
    ⟨p.src,q.dst,p.cl.trans (q.cl.cast e rfl)⟩ else p

instance : Mul (Leg X) := ⟨product⟩

variable {u v w x y z : X} {p q r s : Leg X}

theorem repr (p : Leg X) : ∃ a : Path p.src p.dst, seg a = p := by
  obtain ⟨a,h⟩ := Path.Homotopic.Quotient.mk_surjective p.cl
  exact ⟨a,by simp [seg,h]⟩

theorem seg_eq {a b : Path x y} : seg a = seg b ↔ a.Homotopic b := by
  simp only [seg,Leg.mk.injEq,heq_eq_eq,Path.Homotopic.Quotient.eq,true_and]

@[simp] theorem src_stop (x : X) : (stop x).src = x := rfl
@[simp] theorem dst_stop (x : X) : (stop x).dst = x := rfl
@[simp] theorem src_seg (p : Path x y) : (seg p).src = x := rfl
@[simp] theorem dst_seg (p : Path x y) : (seg p).dst = y := rfl
@[simp] theorem src_run (p : C(I,X)) : (run p).src = p 0 := rfl
@[simp] theorem dst_run (p : C(I,X)) : (run p).dst = p 1 := rfl
@[simp] theorem src_inv (p : Leg X) : (p⁻¹).src = p.dst := rfl
@[simp] theorem dst_inv (p : Leg X) : (p⁻¹).dst = p.src := rfl
@[simp] theorem src_push (f : C(X,Y)) (p : Leg X) : (push f p).src = f p.src := rfl
@[simp] theorem dst_push (f : C(X,Y)) (p : Leg X) : (push f p).dst = f p.dst := rfl

@[simp] theorem src_mul (p q : Leg X) : (p*q).src = p.src := by
  change (product p q).src = _
  unfold product
  split <;> rfl

theorem dst_mul (e : p.dst = q.src) : (p*q).dst = q.dst := by
  change (product p q).dst = _
  rw [product,dif_pos e]

theorem join (a : ClassOf u v) (b : ClassOf v w) :
    (⟨u,v,a⟩ : Leg X) * ⟨v,w,b⟩ = ⟨u,w,a.trans b⟩ := by
  change product _ _ = _
  simp only [product, dif_pos,cast_rfl_rfl]

theorem assoc (e : p.dst = q.src) (f : q.dst = r.src) : p*q*r = p*(q*r) := by
  obtain ⟨a,b,p⟩ := p
  obtain ⟨c,d,q⟩ := q
  obtain ⟨g,h,r⟩ := r
  change b = c at e
  change d = g at f
  subst c g
  rw [join,join,join,join,trans_assoc]

@[simp] theorem self_stop (p : Leg X) : p * stop p.dst = p := by
  cases p
  simp [stop,join]

@[simp] theorem stop_self (p : Leg X) : stop p.src * p = p := by
  cases p
  simp [stop,join]

theorem stop_left (e : x = p.src) : stop x * p = p := by rw [e,stop_self]

theorem stop_right (e : p.dst = x) : p * stop x = p := by rw [← e,self_stop]

@[simp] theorem inv_stop (x : X) : (stop x)⁻¹ = stop x := rfl

@[simp] theorem inv_inv (p : Leg X) : p⁻¹⁻¹ = p := by
  obtain ⟨a,b,p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    change (⟨a,b,Path.Homotopic.Quotient.mk p.symm.symm⟩ : Leg X) = _
    rw [Path.symm_symm]

theorem inv_eq (p : Leg X) : p⁻¹ = ⟨p.dst,p.src,p.cl.symm⟩ := rfl

@[simp] theorem mul_inv (p : Leg X) : p*p⁻¹ = stop p.src := by
  cases p; simp [inv_eq,join,stop]

@[simp] theorem inv_mul (p : Leg X) : p⁻¹*p = stop p.dst := by
  cases p; simp [inv_eq,join,stop]

theorem cancel_left (e : p.dst = q.src) : p⁻¹ * (p*q) = q := by
  rw [← assoc (dst_inv p) e,inv_mul,stop_left e]

theorem cancel_right (e : p.dst = q.src) : p*q*q⁻¹ = p := by
  rw [assoc e (src_inv q).symm,mul_inv,stop_right e]

theorem cancel (e : p.dst = q.src) (f : p.dst = r.src) (h : p*q = p*r) : q = r :=
  (cancel_left e).symm.trans ((congrArg (p⁻¹ * ·) h).trans (cancel_left f))

theorem right_cancel (e : q.dst = p.src) (f : r.dst = p.src) (h : q*p = r*p) : q = r :=
  (cancel_right e).symm.trans ((congrArg (· * p⁻¹) h).trans (cancel_right f))

theorem inv_product (e : p.dst = q.src) : (p*q)⁻¹ = q⁻¹*p⁻¹ := by
  apply cancel (p := p*q) (r := q⁻¹*p⁻¹) (src_inv _).symm (by rw [src_mul,src_inv,dst_mul e])
  rw [mul_inv,← assoc ((dst_mul e).trans (src_inv q).symm) (show (q⁻¹).dst = (p⁻¹).src from e.symm),
    cancel_right e,mul_inv,src_mul]

@[simp] theorem seg_const (x : X) : seg (Path.refl x) = stop x := rfl

@[simp] theorem seg_rev (p : Path x y) : seg p.symm = (seg p)⁻¹ := rfl

@[simp] theorem seg_trans (p : Path x y) (q : Path y z) :
    seg (p.trans q) = seg p * seg q := by
  simp only [seg,join,mk_trans]

@[simp] theorem seg_cast (p : Path x y) (hx : u = x) (hy : v = y) :
    seg (p.cast hx hy) = seg p := by subst u v; rfl

@[simp] theorem seg_map (f : C(X,Y)) (p : Path x y) :
    seg (p.map f.continuous) = push f (seg p) := rfl

@[simp] theorem run_const (x : X) : run (ContinuousMap.const I x) = stop x := rfl

theorem run_path (p : Path x y) : run p.toContinuousMap = seg p := by
  change seg (p.cast p.source p.target) = _
  exact seg_cast _ _ _

theorem of_eq {p : Path x y} {q : Path u v} (h : ∀ t, p t = q t) : seg p = seg q := by
  have he : x = u := p.source.symm.trans ((h 0).trans q.source)
  have hf : y = v := p.target.symm.trans ((h 1).trans q.target)
  subst u v
  rw [show p = q from Path.ext (funext h)]

theorem representative (p : Leg X) (hx : p.src = x) (hy : p.dst = y) :
    ∃ a : Path x y, seg a = p := by subst x y; exact repr p

@[simp] theorem push_stop (f : C(X,Y)) (x : X) : push f (stop x) = stop (f x) := rfl

@[simp] theorem push_inv (f : C(X,Y)) (p : Leg X) : push f p⁻¹ = (push f p)⁻¹ := by
  obtain ⟨a,ha⟩ := repr p
  rw [← ha]
  rfl

@[simp] theorem push_id (p : Leg X) : push (ContinuousMap.id X) p = p := by
  obtain ⟨a,ha⟩ := repr p
  rw [← ha]
  rfl

theorem push_mul (f : C(X,Y)) (e : p.dst = q.src) : push f (p*q) = push f p * push f q := by
  obtain ⟨a,b,p⟩ := p
  obtain ⟨c,d,q⟩ := q
  change b = c at e
  subst c
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      change push f (seg p * seg q) = push f (seg p) * push f (seg q)
      rw [← seg_trans,← seg_map,Path.map_trans,seg_trans,seg_map,seg_map]

theorem push_comp (f : C(X,Y)) (g : C(Y,Z)) (p : Leg X) :
    push (g.comp f) p = push g (push f p) := by
  obtain ⟨a,ha⟩ := repr p
  rw [← ha]
  rfl

theorem push_run (f : C(X,Y)) (p : C(I,X)) :
    push f (run p) = run (f.comp p) := rfl

end Leg

end
end Circuit
end OrientedLatticeShift

/-! Elementary rectangle identities, and the group of loops at a point. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Leg

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- A continuous square gives two equal ways around its boundary. -/
theorem square (H : C(I × I,X)) (p q r s : C(I,X))
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (t,1) = q t)
    (hr : ∀ t, H (t,0) = r t) (hs : ∀ t, H (1,t) = s t) :
    run p * run q = run r * run s := by
  let F : p.Homotopy s := ⟨H,hp,hs⟩
  let j : Path (0 : I) 1 := Path.id
  have l := seg_eq.mpr (Path.Homotopic.map_trans_evalAt F j)
  have a : seg (j.map (map_continuous p)) = run p := rfl
  have b : seg (j.map (map_continuous s)) = run s := rfl
  have c : seg (F.evalAt 0) = run r := by
    rw [← run_path]
    exact congrArg run (ContinuousMap.ext (fun t => hr t))
  have d : seg (F.evalAt 1) = run q := by
    rw [← run_path]
    exact congrArg run (ContinuousMap.ext (fun t => hq t))
  rwa [seg_trans,seg_trans,a,b,c,d] at l

theorem diagram (H : C(I × I,X)) {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path a d) (s : Path d c)
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (t,1) = q t)
    (hr : ∀ t, H (t,0) = r t) (hs : ∀ t, H (1,t) = s t) :
    seg p * seg q = seg r * seg s := by
  simpa only [run_path] using square H p.toContinuousMap q.toContinuousMap
    r.toContinuousMap s.toContinuousMap hp hq hr hs

theorem across (H : C(I × I,X)) (p q : Path x y)
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (1,t) = q t)
    (hx : ∀ t, H (t,0) = x) (hy : ∀ t, H (t,1) = y) :
    seg p = seg q := by
  have h := diagram H p (.refl y) (.refl x) q hp hy hx hq
  rwa [seg_const,seg_const,stop_left (src_seg _).symm,stop_right (dst_seg _)] at h

end Leg

open Leg

structure Loop {X : Type} [TopologicalSpace X] (x : X) where
  val : Leg X
  src : val.src = x
  dst : val.dst = x

namespace Loop
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

@[ext] theorem ext {p q : Loop x} (h : p.val = q.val) : p = q := by cases p; cases q; congr

theorem joint (p q : Loop x) : p.val.dst = q.val.src := p.dst.trans q.src.symm

instance : Group (Loop x) where
  mul p q := ⟨p.val*q.val,by rw [src_mul,p.src],(dst_mul (joint p q)).trans q.dst⟩
  one := ⟨stop x,rfl,rfl⟩
  inv p := ⟨p.val⁻¹,p.dst,p.src⟩
  mul_assoc p q r := ext (assoc (joint p q) (joint q r))
  one_mul p := ext (stop_left p.src.symm)
  mul_one p := ext (stop_right p.dst)
  inv_mul_cancel p := ext ((Leg.inv_mul p.val).trans (congrArg stop p.dst))

@[simp] theorem val_one : (1 : Loop x).val = stop x := rfl
@[simp] theorem val_mul (p q : Loop x) : (p*q).val = p.val*q.val := rfl
@[simp] theorem val_inv (p : Loop x) : (p⁻¹).val = p.val⁻¹ := rfl

def via (p : Path x x) : Loop x := ⟨seg p,rfl,rfl⟩

theorem onto (p : Loop x) : ∃ a : Path x x, via a = p := by
  obtain ⟨a,e⟩ := representative p.val p.src p.dst
  exact ⟨a,ext e⟩

@[simp] theorem via_val (p : Path x x) : (via p).val = seg p := rfl

def send (f : C(X,Y)) (e : f x = y) : Loop x →* Loop y where
  toFun p := ⟨push f p.val,by rw [src_push,p.src,e],by rw [dst_push,p.dst,e]⟩
  map_one' := ext (by change push f (stop x) = stop y; rw [push_stop,e])
  map_mul' p q := ext (push_mul f (joint p q))

@[simp] theorem send_val (f : C(X,Y)) (e : f x = y) (p : Loop x) :
    (send f e p).val = push f p.val := rfl

theorem send_comp (f : C(X,Y)) (g : C(Y,Z)) (e : f x = y) (h : g y = z) (p : Loop x) :
    send g h (send f e p) = send (g.comp f) ((congrArg g e).trans h) p :=
  ext (push_comp _ _ _).symm

end Loop

end
end Circuit
end OrientedLatticeShift

/-! A cyclic action together with paths from a point to its translates.
All indices are nonnegative and we keep track of a period separately. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section

open Leg

structure Wheel (X : Type) [TopologicalSpace X] where
  act : ℕ → C(X,X)
  zero : act 0 = ContinuousMap.id X
  add : ∀ i j, act (i+j) = (act i).comp (act j)

namespace Wheel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Wheel X} {B : Wheel Y} {x : X} {y : Y} {p q : Leg X} {m n : ℕ}

attribute [simp] Wheel.zero

theorem at_add (A : Wheel X) (i j : ℕ) (x : X) :
    A.act (i+j) x = A.act i (A.act j x) := by rw [A.add]; rfl

theorem apply_zero (A : Wheel X) (x : X) : A.act 0 x = x := by simp

def Period (A : Wheel X) (m : ℕ) : Prop := A.act m = ContinuousMap.id X

theorem Period.id (h : A.Period m) : A.act m = ContinuousMap.id X := h

theorem Period.back (h : A.Period m) (x : X) : A.act m x = x := by rw [h.id]; rfl

theorem Period.skip (h : A.Period m) (n : ℕ) : A.act (n+m) = A.act n := by
  rw [A.add,h.id]; rfl

theorem Period.mul (h : A.Period m) (n : ℕ) : A.Period (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact A.zero
  | succ n ih => rw [Nat.succ_mul]; exact (h.skip _).trans ih

theorem Period.dvd (h : A.Period m) (he : m ∣ n) : A.Period n := by
  obtain ⟨i,rfl⟩ := he
  rw [Nat.mul_comm]; exact h.mul i

theorem Period.mod (h : A.Period m) (n : ℕ) : A.act (n % m) = A.act n := by
  exact ((h.dvd (dvd_mul_right m (n/m))).skip _).symm.trans
    (congrArg A.act (Nat.mod_add_div n m))

def power (f : C(X,X)) : Wheel X where
  act n := ⟨f^[n],f.continuous.iterate n⟩
  zero := rfl
  add i j := ContinuousMap.ext (fun x => Function.iterate_add_apply f i j x)

def move (A : Wheel X) (n : ℕ) (p : Leg X) := push (A.act n) p

@[simp] theorem move_src (A : Wheel X) (n : ℕ) (p : Leg X) :
    (A.move n p).src = A.act n p.src := rfl
@[simp] theorem move_dst (A : Wheel X) (n : ℕ) (p : Leg X) :
    (A.move n p).dst = A.act n p.dst := rfl

theorem move_add (A : Wheel X) (i j : ℕ) (p : Leg X) :
    A.move (i+j) p = A.move i (A.move j p) := by rw [move,A.add,push_comp]; rfl

@[simp] theorem move_zero (A : Wheel X) (p : Leg X) : A.move 0 p = p := by simp [move]

theorem Period.move (h : A.Period m) (p : Leg X) : A.move m p = p := by
  simp [Wheel.move,h.id]

theorem move_mul (A : Wheel X) (i : ℕ) (e : p.dst = q.src) :
    A.move i (p*q) = A.move i p * A.move i q := push_mul _ e

@[simp] theorem move_stop (A : Wheel X) (i : ℕ) (x : X) :
    A.move i (stop x) = stop (A.act i x) := rfl

@[simp] theorem move_inv (A : Wheel X) (i : ℕ) (p : Leg X) :
    A.move i p⁻¹ = (A.move i p)⁻¹ := push_inv _ _

structure Step (A : Wheel X) (x : X) (p : Leg X) : Prop where
  src : p.src = x
  dst : p.dst = A.act 1 x

/-- The arc from the base point to its n-th translate. -/
def walk (A : Wheel X) (p : Leg X) : ℕ → Leg X
  | 0 => stop p.src
  | n+1 => walk A p n * A.move n p

theorem Step.walk_src (h : A.Step x p) (n : ℕ) : (A.walk p n).src = x := by
  induction n with
  | zero => simp [walk,h.src]
  | succ n ih => rw [walk,src_mul,ih]

theorem Step.walk_dst (h : A.Step x p) (n : ℕ) : (A.walk p n).dst = A.act n x := by
  induction n with
  | zero => simp [walk,h.src]
  | succ n ih =>
    rw [walk,dst_mul (q := A.move n p) (ih.trans (by rw [move_src,h.src])),
      move_dst,h.dst,at_add]

theorem Step.end_join (h : A.Step x p) (n : ℕ) {r : Leg X} (e : r.src = x) :
    (A.walk p n).dst = (A.move n r).src := by rw [h.walk_dst,move_src,e]

theorem Step.walk_one (_h : A.Step x p) : A.walk p 1 = p := by
  rw [walk,walk,move_zero,stop_self]

theorem Step.walk_add (h : A.Step x p) (i j : ℕ) :
    A.walk p (i+j) = A.walk p i * A.move i (A.walk p j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,walk,move_stop,h.src,stop_right (h.walk_dst i)]
  | succ j ih =>
    rw [← Nat.add_assoc,walk,ih,walk,A.move_mul _ (h.end_join _ h.src),
      A.move_add,assoc (h.end_join i (h.walk_src j))
        (show (A.move i (A.walk p j)).dst = (A.move i (A.move j p)).src from
          congrArg (A.act i) (h.end_join _ h.src))]

structure Closes (A : Wheel X) (x : X) (p : Leg X) (m : ℕ) : Prop extends A.Step x p where
  loop : A.walk p m = stop x

theorem Closes.skip (c : A.Closes x p m) (h : A.Period m) (n : ℕ) :
    A.walk p (n+m) = A.walk p n := by
  rw [Nat.add_comm,c.walk_add,c.loop,h.move,stop_left (c.walk_src n).symm]

theorem Closes.times (c : A.Closes x p m) (h : A.Period m) (n : ℕ) :
    A.Closes x p (n*m) := by
  induction n with
  | zero => exact ⟨c.toStep,by simp [walk,c.src]⟩
  | succ n ih => exact ⟨c.toStep,by rw [Nat.succ_mul,c.skip h,ih.loop]⟩

def Equivariant (A : Wheel X) (B : Wheel Y) (f : C(X,Y)) : Prop :=
  ∀ n x, f (A.act n x) = B.act n (f x)

theorem Equivariant.move {f : C(X,Y)} (e : Equivariant A B f) (i : ℕ) (p : Leg X) :
    push f (A.move i p) = B.move i (push f p) := by
  have k : f.comp (A.act i) = (B.act i).comp f := ContinuousMap.ext (e i)
  rw [Wheel.move,Wheel.move,← push_comp,k,push_comp]

theorem Step.map (h : A.Step x p) {f : C(X,Y)} (e : Equivariant A B f) :
    B.Step (f x) (push f p) :=
  ⟨by rw [src_push,h.src],by rw [dst_push,h.dst,e 1]⟩

theorem Step.walk_map (h : A.Step x p) {f : C(X,Y)} (e : Equivariant A B f) (i : ℕ) :
    B.walk (push f p) i = push f (A.walk p i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,walk,ih,push_mul f (h.end_join _ h.src),e.move]

theorem Closes.map (c : A.Closes x p m) {f : C(X,Y)} (e : Equivariant A B f) :
    B.Closes (f x) (push f p) m :=
  ⟨c.toStep.map e,by rw [c.walk_map e,c.loop,push_stop]⟩

theorem Closes.cross (c : A.Closes x p m) (h : A.Period m) (i : ℕ) (hm : 0 < m) :
    A.walk p (i+m-1) * A.move (i+m-1) p = A.walk p i := by
  rw [← walk, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega), c.skip h]

theorem Closes.twist (c : A.Closes x p m) (h : A.Period m) (i : ℕ) (hm : 0 < m) :
    p * A.move 1 (A.walk p (i+(m-1))) = A.walk p i := by
  have a := c.walk_add 1 (i+(m-1))
  rw [c.walk_one,show 1 + (i+(m-1)) = i+m by omega,c.skip h] at a
  exact a.symm

end Wheel

end
end Circuit
end OrientedLatticeShift

/-! Correcting a cyclic path. The loop group will be abelian. A loop in
one block of a repeated family cancels the accumulated error. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

variable {X : Type} [TopologicalSpace X] {x : X} {p : Leg X}
  {A : Wheel X} {n m : ℕ}

namespace Wheel.Step

theorem crossL (h : A.Step x p) (n : ℕ) (c : Loop x) :
    c.val.dst = (A.walk p n).src := c.dst.trans (h.walk_src n).symm

theorem crossR (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (A.walk p n).dst = (A.move n c.val).src := h.end_join n c.src

theorem crossE (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (A.move n c.val).dst = (A.walk p n).dst := by rw [move_dst,c.dst,h.walk_dst]

def around (h : A.Step x p) (n : ℕ) (c : Loop x) : Loop x where
  val := A.walk p n * A.move n c.val * (A.walk p n)⁻¹
  src := by rw [src_mul,src_mul,h.walk_src]
  dst := by
    rw [dst_mul (show (A.walk p n*A.move n c.val).dst = ((A.walk p n)⁻¹).src from
      (dst_mul (h.crossR n c)).trans (h.crossE n c)),dst_inv,h.walk_src]

theorem carry (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (h.around n c).val * A.walk p n = A.walk p n * A.move n c.val := by
  let z := A.walk p n
  have l : (z*A.move n c.val).dst = z.dst := (dst_mul (h.crossR n c)).trans (h.crossE n c)
  change z * A.move n c.val * z⁻¹ * z = _
  rw [assoc (p := z * A.move n c.val) (q := z⁻¹) (r := z) l rfl,Leg.inv_mul,stop_right l]

theorem unique (h : A.Step x p) (n : ℕ) {c d : Loop x}
    (e : d.val * A.walk p n = A.walk p n * A.move n c.val) : h.around n c = d :=
  Loop.ext (right_cancel (h.crossL n _) (h.crossL n d) ((h.carry n c).trans e.symm))

def auto (h : A.Step x p) (n : ℕ) : Loop x →* Loop x where
  toFun := h.around n
  map_one' := by
    apply h.unique
    rw [Loop.val_one,move_stop,stop_left (h.walk_src n).symm,stop_right (h.walk_dst n)]
  map_mul' c d := by
    apply h.unique
    have link : (A.move n c.val).dst = (A.move n d.val).src :=
      (h.crossE n c).trans (h.crossR n d)
    rw [Loop.val_mul,Loop.val_mul,move_mul A _ (Loop.joint c d),
      assoc (Loop.joint _ _) (h.crossL n _),h.carry,
      ← assoc (h.crossL n _) (h.crossR n d),h.carry,assoc (h.crossR n c) link]

theorem conjugate (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (h.auto n c).val * A.walk p n = A.walk p n * A.move n c.val := h.carry _ _

theorem auto_zero (h : A.Step x p) (c : Loop x) : h.auto 0 c = c := by
  apply h.unique
  rw [walk,h.src,move_zero,stop_right c.dst,stop_left c.src.symm]

theorem auto_add (h : A.Step x p) (i j : ℕ) (c : Loop x) :
    h.auto (i+j) c = h.auto i (h.auto j c) := by
  apply h.unique
  have a := h.end_join i (h.walk_src j)
  have b : (A.move i (h.auto j c).val).dst = (A.move i (A.walk p j)).src :=
    (h.crossE i _).trans a
  have d : (A.move i (A.walk p j)).dst = (A.move i (A.move j c.val)).src :=
    congrArg (A.act i) (h.crossR j c)
  rw [h.walk_add,← assoc (h.crossL i _) a,h.conjugate,
    assoc (h.crossR i _) b,← A.move_mul _ (h.crossL j _),h.conjugate,
    A.move_mul _ (h.crossR j _),← assoc a d,move_add]

theorem auto_comm (h : A.Step x p) (i j : ℕ) (c : Loop x) :
    h.auto i (h.auto j c) = h.auto j (h.auto i c) := by
  rw [← h.auto_add,← h.auto_add,Nat.add_comm]

/-- Insert a loop before taking the original step. -/
theorem adjust (h : A.Step x p) (c : Loop x) : A.Step x (c.val*p) :=
  ⟨(src_mul _ _).trans c.src,(dst_mul (c.dst.trans h.src.symm)).trans h.dst⟩

end Wheel.Step

/-- It suffices to use commutativity for loops at the selected point. -/
def Abelian (x : X) : Prop := ∀ g h : Loop x, g*h = h*g

namespace Wheel.Step

/-- Product along an arithmetic progression of translates. -/
def accum (h : A.Step x p) (d : ℕ) (c : Loop x) : ℕ → Loop x
  | 0 => 1
  | n+1 => accum h d c n * h.auto (n*d) c

theorem accum_mul (h : A.Step x p) (comm : Abelian x) (d : ℕ) (a b : Loop x) (n : ℕ) :
    h.accum d (a*b) n = h.accum d a n * h.accum d b n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,accum,ih,map_mul]
    rw [mul_assoc,← mul_assoc (h.accum d b n),comm (h.accum d b n) (h.auto _ a),
      mul_assoc,mul_assoc]

theorem accum_inv (h : A.Step x p) (comm : Abelian x) (d : ℕ) (a : Loop x) (n : ℕ) :
    h.accum d a⁻¹ n = (h.accum d a n)⁻¹ := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,ih,map_inv,mul_inv_rev,comm]

theorem accum_shift (h : A.Step x p) (d i : ℕ) (a : Loop x) (n : ℕ) :
    h.auto i (h.accum d a n) = h.accum d (h.auto i a) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,map_mul,ih,h.auto_comm i]

theorem accum_add (h : A.Step x p) (d i j : ℕ) (a : Loop x) :
    h.accum d a (i+j) = h.accum d a i * h.auto (i*d) (h.accum d a j) := by
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    rw [← Nat.add_assoc,accum,ih,accum,map_mul,mul_assoc,Nat.add_mul,h.auto_add]

theorem blocks (h : A.Step x p) (comm : Abelian x) (d n : ℕ) (a : Loop x) :
    h.accum 1 a (n*d) = h.accum 1 (h.accum d a n) d := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,accum,accum]
    induction d with
    | zero => rfl
    | succ d ih => rw [accum,map_one,mul_one,← ih]
  | succ n ih =>
    rw [Nat.succ_mul,h.accum_add,ih,Nat.mul_one,h.accum_shift,accum,
      h.accum_mul comm]

theorem adjusted (h : A.Step x p) (a : Loop x) (n : ℕ) :
    A.walk (a.val*p) n = (h.accum 1 a n).val * A.walk p n := by
  induction n with
  | zero =>
    rw [walk,walk,accum,Loop.val_one,src_mul,a.src,h.src]
    exact (stop_left (p := stop x) (x := x) rfl).symm
  | succ n ih =>
    have e := h.end_join n h.src
    have f : (A.move n a.val).dst = (A.move n p).src := (h.crossE n a).trans e
    rw [walk,ih,A.move_mul n (a.dst.trans h.src.symm),walk,accum,Nat.mul_one,Loop.val_mul,
      assoc (Loop.joint _ _) (show (h.auto n a).val.dst = (A.walk p n*A.move n p).src by
        rw [src_mul]; exact h.crossL n _),← assoc (h.crossL n (h.auto n a)) e,
      h.conjugate,assoc (h.crossR n a) f,
      assoc (h.crossL n _) (by rw [src_mul]; exact h.crossR n _)]

end Wheel.Step

namespace Wheel.Step

def lap (h : A.Step x p) (e : A.act m x = x) : Loop x :=
  ⟨A.walk p m,h.walk_src m,(h.walk_dst m).trans e⟩

@[simp] theorem lap_val (h : A.Step x p) (e : A.act m x = x) :
    (h.lap e).val = A.walk p m := rfl

theorem lap_invariant (h : A.Step x p) (e : A.act m x = x) (k : A.move m p = p) (n : ℕ) :
    h.auto n (h.lap e) = h.lap e := by
  have one : h.auto 1 (h.lap e) = h.lap e := by
    apply h.unique
    have kOne : A.move m (A.walk p 1) = A.walk p 1 := by rw [h.walk_one,k]
    rw [lap_val,← h.walk_add,Nat.add_comm,h.walk_add,kOne]
  induction n with
  | zero => exact h.auto_zero _
  | succ n ih => rw [h.auto_add,one,ih]

theorem lap_power (h : A.Step x p) (e : A.act m x = x) (k : A.move m p = p) (n : ℕ) :
    A.walk p (n*m) = ((h.lap e)^n).val := by
  induction n with
  | zero => rw [Nat.zero_mul,walk,h.src,pow_zero,Loop.val_one]
  | succ n ih =>
    have fix (i : ℕ) : A.move (i*m) p = p := by
      induction i with
      | zero => simp
      | succ i hi => rw [Nat.succ_mul,A.move_add,k,hi]
    have all (i : ℕ) : A.move (n*m) (A.walk p i) = A.walk p i := by
      induction i with
      | zero => rw [walk,move_stop,← move_src,fix]
      | succ i hi =>
        have z : A.move (n*m) (A.move i p) = A.move i p := by
          rw [← A.move_add,Nat.add_comm,A.move_add,fix]
        rw [walk,A.move_mul _ (h.end_join i h.src),hi,z]
    rw [Nat.succ_mul,h.walk_add,all,ih,pow_succ,Loop.val_mul,lap_val]

theorem full_lap (h : A.Step x p) (comm : Abelian x) (e : A.act m x = x)
    (k : A.move m p = p) (c : Loop x) (norm : h.accum m c m = h.lap e) :
    A.Closes x ((c⁻¹).val*p) (m*m) := by
  have a : h.accum 1 c (m*m) = (h.lap e)^m := by
    rw [h.blocks comm,norm]
    suffices ∀ i, h.accum 1 (h.lap e) i = (h.lap e)^i from this m
    intro i
    induction i with
    | zero => simp [accum]
    | succ i hi => rw [accum,h.lap_invariant e k,hi,pow_succ]
  refine ⟨h.adjust _,?_⟩
  rw [h.adjusted,h.accum_inv comm,a,h.lap_power e k,
    ← Loop.val_mul,inv_mul_cancel,Loop.val_one]

theorem auto_lap (h : A.Step x p) (comm : Abelian x) (e : A.act m x = x) (c : Loop x) :
    h.auto m c = Loop.send (A.act m) e c := by
  apply h.unique
  have l := congrArg Loop.val (comm (Loop.send (A.act m) e c) (h.lap e))
  exact l

end Wheel.Step

end
end Circuit
end OrientedLatticeShift

/-! Loop groups of path spaces are abelian. We use a square with
horizontal concatenation, and change the base point along a path. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section

open Leg
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X} {f g : C(X,Y)}

namespace Leg

theorem natural (H : f.Homotopy g) {p : Leg X} (a : p.src = x) (b : p.dst = y) :
    push f p * seg (H.evalAt y) = seg (H.evalAt x) * push g p := by
  obtain ⟨q,rfl⟩ := representative p a b
  simpa only [seg_trans,seg_map] using
    seg_eq.mpr (Path.Homotopic.map_trans_evalAt H q)

end Leg

namespace Loop

def change (p : Leg X) (a : p.src = x) (b : p.dst = y) (g : Loop x) : Loop y where
  val := p⁻¹*g.val*p
  src := by rw [src_mul,src_mul,src_inv,b]
  dst := by
    have e : (p⁻¹).dst = g.val.src := a.trans g.src.symm
    rw [dst_mul (show (p⁻¹*g.val).dst = p.src from
      (dst_mul e).trans (g.dst.trans a.symm)),b]

theorem change_eq (p : Leg X) (a : p.src = x) (b : p.dst = y) (g : Loop x) :
    p*(change p a b g).val = g.val*p := by
  have e : (p⁻¹).dst = g.val.src := a.trans g.src.symm
  change p*(p⁻¹*g.val*p) = _
  rw [assoc e (g.dst.trans a.symm),
    ← assoc (src_inv p).symm (show (p⁻¹).dst = (g.val*p).src by rw [src_mul,e]),
    Leg.mul_inv,stop_left (p := g.val*p) (by rw [src_mul,a,g.src])]

theorem change_mul (p : Leg X) (a : p.src = x) (b : p.dst = y) (g k : Loop x) :
    change p a b (g*k) = change p a b g * change p a b k := by
  have e (u : Loop y) : p.dst = u.val.src := b.trans u.src.symm
  apply Loop.ext
  apply cancel (e _) (e _)
  rw [change_eq,val_mul,val_mul,← assoc (e _) (joint _ _),change_eq,
    assoc (g.dst.trans a.symm) (e _),change_eq,assoc (joint _ _) (k.dst.trans a.symm)]

theorem change_injective (p : Leg X) (a : p.src = x) (b : p.dst = y) :
    Function.Injective (change p a b) := by
  intro g h eq
  apply Loop.ext
  apply right_cancel (g.dst.trans a.symm) (h.dst.trans a.symm)
  rw [← change_eq p a b,← change_eq p a b h,eq]

end Loop

theorem Abelian.via {x y : X} (hy : Abelian y) (p : Leg X) (a : p.src = x) (b : p.dst = y) :
    Abelian x := by
  intro g h
  apply Loop.change_injective p a b
  rw [Loop.change_mul,Loop.change_mul,hy]

theorem homotopy_inj (h : f.Homotopy g) (x : X)
    (hg : Function.Injective (Loop.send g (x := x) rfl)) :
    Function.Injective (Loop.send f (x := x) rfl) := by
  intro u v e
  apply hg
  have eq : push f u.val = push f v.val := congrArg Loop.val e
  apply Loop.ext
  apply cancel (p := seg (h.evalAt x)) (by simp [u.src]) (by simp [v.src])
  exact (natural h u.src u.dst).symm.trans
    ((congrArg (· * seg (h.evalAt x)) eq).trans (natural h v.src v.dst))

theorem Abelian.pull (x : X) (f : C(X,Y)) (h : Abelian (f x))
    (inj : Function.Injective (Loop.send f (x := x) rfl)) : Abelian x := by
  intro a b
  apply inj
  rw [map_mul,map_mul,h]

theorem recover {f : C(X,Y)} {g : C(Y,X)} {r : C(X,X)}
    (a : (g.comp f).Homotopy r) (b : r.Homotopy (ContinuousMap.id X)) (x : X) :
    Function.Injective (Loop.send f (x := x) rfl) := by
  have hi : Function.Injective (Loop.send (ContinuousMap.id X) (x := x) rfl) := by
    intro u v eq
    apply Loop.ext
    simpa only [Loop.send_val,push_id] using congrArg Loop.val eq
  intro u v e
  apply homotopy_inj a x (homotopy_inj b x hi)
  apply Loop.ext
  simp only [Loop.send_val,push_comp]
  exact congrArg (push g) (congrArg Loop.val e)

/-- Slow every path down in the same way, by inserting a pause at the end. -/
def pace (t : I) : Path (0 : I) 1 := (Path.Homotopy.transRefl Path.id).eval t

theorem pace_cont : Continuous (fun z : I × I => pace z.1 z.2) :=
  (Path.Homotopy.transRefl Path.id).continuous

theorem pace_zero (p : Path x y) (t : I) : p (pace 0 t) = (p.trans (.refl y)) t := by
  rw [pace,Path.Homotopy.eval_zero]
  simp only [Path.trans_apply,Path.id_apply,Path.refl_apply]
  split <;> simp

theorem pace_one (p : Path x y) (t : I) : p (pace 1 t) = p t := by
  rw [pace,Path.Homotopy.eval_one]; rfl

namespace Curve

variable {z : X}

def append (x : X) (q : Path y z) : C(Path x y,Path x z) :=
  ⟨fun p => p.trans q,by fun_prop⟩

def late (x y : X) : C(Path x y,Path x y) := append x (Path.refl y)

def early (x y : X) : C(Path x y,Path x y) :=
  ⟨fun p => (Path.refl x).trans p,by fun_prop⟩

theorem continuous_pace (x y : X) (c : I → I → I)
    (hc : Continuous (fun z : I × I => c z.1 z.2)) :
    Continuous (fun u : (I × Path x y) × I => u.1.2 (c u.1.1 u.2)) := by
  have h₁ : Continuous (fun u : (I × Path x y) × I => u.1.2) := by fun_prop
  have h₂ := hc.comp (show Continuous (fun u : (I × Path x y) × I => (u.1.1,u.2)) from by fun_prop)
  exact h₁.eval h₂

def pause (x y : X) : (late x y).Homotopy (ContinuousMap.id _) where
  toFun u := u.2.reparam (pace u.1) (pace u.1).continuous (pace u.1).source (pace u.1).target
  map_zero_left p := Path.ext (funext (pace_zero p))
  map_one_left p := Path.ext (funext (pace_one p))
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun u : (I × Path x y) × I => u.1.2 (pace u.1.1 u.2)
    exact continuous_pace x y (fun t s => pace t s) pace_cont

def beginPause (x y : X) : (early x y).Homotopy (ContinuousMap.id _) where
  toFun u := ((pause y x (u.1,u.2.symm))).symm
  map_zero_left p := by rw [ContinuousMap.Homotopy.apply_zero]; simp [late,early,append]
  map_one_left p := by rw [ContinuousMap.Homotopy.apply_one]; simp
  continuous_toFun := Path.continuous_symm.comp ((pause y x).continuous.comp
    (continuous_fst.prodMk (Path.continuous_symm.comp continuous_snd)))

theorem fixed_run (H : f.Homotopy g) (p : Path x x) (h : ∀ t, H (t,x) = f x) :
    push f (seg p) = push g (seg p) := by
  have e := natural H (src_seg p) (dst_seg p)
  have k : seg (H.evalAt x) = stop (f x) := of_eq (q := Path.refl (f x)) h
  have l : f x = g x := by simpa using (h 1).symm
  rw [k,stop_right (by rw [dst_push,dst_seg]),
    stop_left (by rw [src_push,src_seg,l])] at e
  exact e

theorem constant (x : X) : Abelian (Path.refl x) := by
  intro a b
  obtain ⟨p,rfl⟩ := Loop.onto a
  obtain ⟨q,rfl⟩ := Loop.onto b
  let H : C(I × I,Path x x) := ⟨fun z => (p z.2).trans (q z.1),by fun_prop⟩
  have e := square H ((late x x).comp p.toContinuousMap) ((early x x).comp q.toContinuousMap)
    ((early x x).comp q.toContinuousMap) ((late x x).comp p.toContinuousMap)
    (fun t => by simp [H,late,append]) (fun t => by simp [H,early])
    (fun t => by simp [H,early]) (fun t => by simp [H,late,append])
  have k : ∀ t, pause x x (t,.refl x) = late x x (.refl x) := by
    intro t
    rw [show late x x (.refl x) = .refl x from Path.refl_trans_refl]
    ext; rfl
  have l : ∀ t, beginPause x x (t,.refl x) = early x x (.refl x) := by
    intro t
    rw [show early x x (.refl x) = .refl x from Path.refl_trans_refl]
    ext; rfl
  apply Loop.ext
  simpa only [← push_run,run_path,fixed_run _ p k,fixed_run _ q l,push_id,Loop.val_mul,
    Loop.via_val] using e

def twice (x : X) (q : Path y z) :
    ((append x q.symm).comp (append x q)).Homotopy (append x (q.trans q.symm)) where
  toFun u := (Path.Homotopy.transAssoc u.2 q q.symm).eval u.1
  map_zero_left _ := Path.Homotopy.eval_zero _
  map_one_left _ := Path.Homotopy.eval_one _
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    let S := (Path.Homotopy.reparam Path.id
      (fun t => ⟨Path.Homotopy.transAssocReparamAux t,Path.Homotopy.transAssocReparamAux_mem_I t⟩)
      (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)).symm
    change Continuous fun u : (I × Path x y) × I =>
      (u.1.2.trans (q.trans q.symm)) (S (u.1.1,u.2))
    fun_prop

def slide {p q : Path y z} (x : X) (e : p.Homotopy q) :
    (append x p).Homotopy (append x q) where
  toFun u := u.2.trans (e.eval u.1)
  map_zero_left p := by rw [Path.Homotopy.eval_zero]; rfl
  map_one_left p := by rw [Path.Homotopy.eval_one]; rfl
  continuous_toFun := by
    have hc : Continuous e.eval := Path.continuous_uncurry_iff.mp e.continuous
    exact continuous_snd.path_trans (hc.comp continuous_fst)

theorem at_path (p : Path x y) : Abelian p := by
  have inj := recover ((twice x p.symm).trans
    (slide x (Path.Homotopy.reflTransSymm p.symm).symm)) (pause x y) p
  apply Abelian.pull p (append x p.symm) _ inj
  let e := (Path.Homotopy.reflTransSymm p).symm
  let q : Path (p.trans p.symm) (Path.refl x) :=
    ⟨⟨e.eval,Path.continuous_uncurry_iff.mp e.continuous⟩,
      e.eval_zero,e.eval_one⟩
  exact (constant x).via (seg q) rfl rfl

end Curve

variable {ι : Type} {V : ι → Type} [∀ i, TopologicalSpace (V i)] {v : ∀ i, V i}

def proj (V : ι → Type) [∀ i, TopologicalSpace (V i)] (i : ι) : C((∀ i, V i),V i) :=
  ⟨fun a => a i,continuous_apply i⟩

theorem Loop.pi_ext {u w : Loop v}
    (h : ∀ i, Loop.send (proj V i) rfl u = Loop.send (proj V i) rfl w) :
    u = w := by
  obtain ⟨p,rfl⟩ := Loop.onto u
  obtain ⟨q,rfl⟩ := Loop.onto w
  apply Loop.ext
  rw [Loop.via_val,Loop.via_val,seg_eq,← Path.Homotopic.Quotient.eq]
  refine (Path.Homotopic.pi_proj _).symm.trans (Eq.trans ?_ (Path.Homotopic.pi_proj _))
  apply congrArg Path.Homotopic.pi
  funext i
  have z := congrArg Loop.val (h i)
  change seg (p.map (proj V i).continuous) = seg (q.map (proj V i).continuous) at z
  exact Path.Homotopic.Quotient.eq.mpr (seg_eq.mp z)

theorem Abelian.pi (h : ∀ i, Abelian (v i)) : Abelian v := by
  intro a b
  apply Loop.pi_ext
  intro i
  rw [map_mul,map_mul]
  exact h i _ _

end
end Circuit
end OrientedLatticeShift

/-! Families of paths from specified anchors to a common, variable endpoint.
Projection to that endpoint is nullhomotopic via any one path. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type}

structure Fan (b : ι → X) where
  tip : X
  arm : ∀ i, Path (b i) tip

namespace Fan
variable {b : ι → X} {c : κ → X} {x y : X}

def view (u : Fan b) : X × (ι → C(I,X)) :=
  (u.tip,fun i => (u.arm i).toContinuousMap)

instance : TopologicalSpace (Fan b) := TopologicalSpace.induced view inferInstance

@[ext] theorem ext {u v : Fan b} (ht : u.tip = v.tip) (ha : ∀ i t, u.arm i t = v.arm i t) :
    u = v := by
  obtain ⟨u,p⟩ := u
  obtain ⟨v,q⟩ := v
  change u = v at ht
  subst v
  exact congrArg (Fan.mk u) (funext fun i => Path.ext (funext (ha i)))

theorem cont_view : Continuous (view (b := b)) := continuous_induced_dom
@[fun_prop] theorem cont_tip : Continuous (tip (b := b)) := continuous_fst.comp cont_view

theorem cont_arm (i : ι) : Continuous (fun z : Fan b × I => z.1.arm i z.2) := by
  have h : Continuous (fun u : Fan b => (u.arm i).toContinuousMap) :=
    (continuous_apply i).comp (continuous_snd.comp cont_view)
  exact (h.comp continuous_fst).eval continuous_snd

theorem cont {f : Y → Fan b} (h : Continuous fun y => (f y).tip)
    (k : ∀ i, Continuous fun z : Y × I => (f z.1).arm i z.2) : Continuous f := by
  apply continuous_induced_rng.mpr
  exact h.prodMk (continuous_pi (fun i => ContinuousMap.continuous_of_continuous_uncurry
    (fun y => ((f y).arm i).toContinuousMap) (k i)))

def point (b : ι → X) : C(Fan b,X) := ⟨tip,cont_tip⟩

def cone (b : ι → X) (i : ι) :
    (ContinuousMap.const (Fan b) (b i)).Homotopy (point b) where
  toFun z := z.2.arm i z.1
  continuous_toFun := (cont_arm i).comp continuous_swap
  map_zero_left v := (v.arm i).source
  map_one_left v := (v.arm i).target

abbrev Fiber (b : ι → X) (x : X) := ∀ i, Path (b i) x

def incl (b : ι → X) (x : X) : C(Fiber b x,Fan b) :=
  ⟨Fan.mk x,cont continuous_const (fun i =>
    (Path.continuous_uncurry_iff (g := fun z : Fiber b x => z i)).mpr (continuous_apply i))⟩

def back (b : ι → X) (j : ι) : C(Fan b,Fiber b (b j)) :=
  ⟨fun u i => (u.arm i).trans (u.arm j).symm, by
    apply continuous_pi
    intro i
    apply Path.continuous_uncurry_iff.mp
    exact Path.trans_continuous_family (fun u : Fan b => u.arm i) (cont_arm i)
      (fun u => (u.arm j).symm) (Path.symm_continuous_family _ (cont_arm j))⟩

def pause (b : ι → X) : C(Fan b,Fan b) :=
  ⟨fun u => ⟨u.tip,fun i => (u.arm i).trans (.refl _)⟩,
    cont cont_tip (fun i => Path.trans_continuous_family (fun u : Fan b => u.arm i) (cont_arm i)
      (fun u => Path.refl u.tip) (cont_tip.comp continuous_fst))⟩

def unpause (b : ι → X) : (pause b).Homotopy (ContinuousMap.id _) where
  toFun u := ⟨u.2.tip,fun i =>
    (u.2.arm i).reparam (pace u.1) (pace u.1).continuous (pace u.1).source (pace u.1).target⟩
  map_zero_left p := ext rfl (fun i => pace_zero (p.arm i))
  map_one_left p := ext rfl (fun i => pace_one (p.arm i))
  continuous_toFun := by
    apply cont
    · change Continuous fun u : I × Fan b => u.2.tip
      exact cont_tip.comp continuous_snd
    intro i
    have q := pace_cont.comp (show Continuous (fun u : (I × Fan b) × I => (u.1.1,u.2))
      from by fun_prop)
    exact (cont_arm i).comp ((continuous_snd.comp continuous_fst).prodMk q)

def initial (p : Path x y) (t : I) : Path x (p t) where
  toFun s := p (min t s)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [min_eq_left (show t ≤ (1:I) from t.property.2)]

theorem cont_initial {a z : Y → X} (g : ∀ u, Path (a u) (z u))
    (hg : Continuous ↿g) : Continuous ↿(fun w : I × Y => initial (g w.2) w.1) :=
  hg.comp (show Continuous (fun u : (I × Y) × I => (u.1.2,min u.1.1 u.2)) from by fun_prop)

theorem cont_follow {a : Y → Fan b} {z : Y → X} (g : ∀ u, Path (a u).tip (z u))
    (ha : Continuous a) (hg : Continuous ↿g) :
    Continuous (fun u => (⟨z u,fun i => ((a u).arm i).trans (g u)⟩ : Fan b)) := by
  apply cont
  · have k := hg.comp (show Continuous (fun u : Y => (u,(1:I))) from by fun_prop)
    change Continuous (fun u => g u 1) at k
    simpa only [Path.target] using k
  intro i
  exact Path.trans_continuous_family (fun u : Y => (a u).arm i)
    ((cont_arm i).comp (ha.prodMap continuous_id)) g hg

def follow (u : Fan b) (p : Path u.tip y) : Fan b :=
  ⟨y,fun i => (u.arm i).trans p⟩

theorem follow_zero (u : Fan b) (p : Path u.tip y) :
    follow u (initial p 0) = pause b u := by
  apply ext p.source
  intro i t
  change ((u.arm i).trans (initial p 0)) t = ((u.arm i).trans (Path.refl u.tip)) t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  simp [initial]

theorem follow_one (u : Fan b) (p : Path u.tip y) :
    follow u (initial p 1) = follow u p := by
  apply ext p.target
  intro i t
  change ((u.arm i).trans (initial p 1)) t = ((u.arm i).trans p) t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  simp [initial,show ∀ s : I, min 1 s = s from fun s => min_eq_right s.property.2]

def retract (b : ι → X) (j : ι) :
    ((incl b (b j)).comp (back b j)).Homotopy (pause b) :=
  ContinuousMap.Homotopy.symm
    { toFun := fun u => follow u.2 (initial (u.2.arm j).symm u.1)
      map_zero_left := fun _ => follow_zero _ _
      map_one_left := fun _ => follow_one _ _
      continuous_toFun := cont_follow (a := fun u : I × Fan b => u.2)
        (fun u => initial (u.2.arm j).symm u.1) continuous_snd
        (cont_initial (fun u : Fan b => (u.arm j).symm)
          (Path.symm_continuous_family _ (cont_arm j))) }

theorem abelian (u : Fan b) (j : ι) : Abelian u :=
  Abelian.pull u (back b j) (Abelian.pi (fun _ => Curve.at_path _))
    (recover (retract b j) (unpause b) u)

theorem arms {u v : Fan b} (ht : u.tip = v.tip)
    (he : ∀ i, seg (u.arm i) = seg (v.arm i)) : Nonempty (Path u v) := by
  obtain ⟨u,p⟩ := u
  obtain ⟨v,q⟩ := v
  change u = v at ht
  subst v
  have h (i : ι) : Nonempty ((p i).Homotopy (q i)) := seg_eq.mp (he i)
  let F (i : ι) := (h i).some
  let G (i : ι) : Path (p i) (q i) := ⟨⟨(F i).eval,
    Path.continuous_uncurry_iff.mp (F i).continuous⟩,(F i).eval_zero,(F i).eval_one⟩
  exact ⟨(Path.pi G).map (incl b u).continuous⟩

theorem connected {u v : Fan b} (p : Path u.tip v.tip)
    (h : ∀ i, seg (u.arm i) * seg p = seg (v.arm i)) : Nonempty (Path u v) := by
  let q : Path (pause b u) (follow u p) :=
    ⟨⟨fun t => follow u (initial p t),
      cont_follow (a := fun _ : I => u) (fun t => initial p t) continuous_const
        (p.continuous.comp (show Continuous (fun z : I × I => min z.1 z.2) from by fun_prop))⟩,
      follow_zero _ _,follow_one _ _⟩
  obtain ⟨r⟩ := arms (u := follow u p) (v := v) rfl
    (fun i => (seg_trans (u.arm i) p).trans (h i))
  exact ⟨((unpause b).evalAt u).symm.trans (q.trans r)⟩

def repeatArms (b : ι → X) (k : κ → ι) : C(Fan b,Fan (b ∘ k)) :=
  ⟨fun u => ⟨u.tip,fun i => u.arm (k i)⟩, by
    apply cont
    · exact cont_tip
    intro i
    exact cont_arm (k i)⟩

theorem repeatArms_incl (b : ι → X) (k : κ → ι) (u : Fiber b x) :
    repeatArms b k (incl b x u) = incl (b ∘ k) x (fun i => u (k i)) := rfl

end Fan

end
end Circuit
end OrientedLatticeShift

/-! Changing the initial fan. A loop through a fan can be moved to the
fixed-tip fiber by retracting along a chosen arm. Moving the initial
point at the same time preserves the translated product. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

variable {X : Type} [TopologicalSpace X] {x y : X} {p q k : Leg X}
  {A : Wheel X} {n m : ℕ}

namespace Wheel.Step

def replaceBase (A : Wheel X) (p k : Leg X) := k⁻¹ * (p * A.move 1 k)

theorem replace_join (h : A.Step x p) (a : k.src = x) : p.dst = (A.move 1 k).src := by
  rw [h.dst,move_src,a]

theorem replace_step (h : A.Step x p) (a : k.src = x) (b : k.dst = y) :
    A.Step y (replaceBase A p k) := by
  have e : (k⁻¹).dst = (p * A.move 1 k).src := by rw [dst_inv,src_mul,a,h.src]
  exact ⟨by rw [replaceBase,src_mul,src_inv,b],
    by rw [replaceBase,dst_mul e,dst_mul (h.replace_join a),move_dst,b]⟩

theorem replace_once (h : A.Step x p) (a : k.src = x) :
    k * replaceBase A p k = p * A.move 1 k := by
  have e : (k⁻¹).dst = (p * A.move 1 k).src := by rw [dst_inv,src_mul,a,h.src]
  rw [replaceBase,← assoc (src_inv k).symm e,Leg.mul_inv,stop_left (p := p * A.move 1 k)
    (by rw [src_mul,a,h.src])]

theorem replace_all (h : A.Step x p) (a : k.src = x) (n : ℕ) :
    k * A.walk (replaceBase A p k) n = A.walk p n * A.move n k := by
  have g := h.replace_step a rfl
  induction n with
  | zero =>
    rw [walk,walk,A.move_zero,stop_right g.src.symm,stop_left (h.src.trans a.symm)]
  | succ n ih =>
    have u := g.end_join n g.src
    have v := h.end_join n a
    have w : (A.move n k).dst = (A.move n (replaceBase A p k)).src := by
      rw [move_src,move_dst,g.src]
    have d : (A.move n p).dst = (A.move n (A.move 1 k)).src :=
      congrArg (A.act n) (h.replace_join a)
    rw [walk,← assoc (g.walk_src n).symm u,ih,assoc v w,
      ← A.move_mul n g.src.symm,h.replace_once a,A.move_mul n (h.replace_join a),
      ← assoc (h.end_join n h.src) d,← A.move_add,← walk]

theorem retarget (h : A.Step x p) (per : A.Period m)
    {f : C(X,X)} (H : (ContinuousMap.id X).Homotopy f) :
    ∃ q, A.Step (f x) q ∧ A.walk q m = push f (A.walk p m) := by
  let k := seg (H.evalAt x)
  have a : k.src = x := rfl
  have b : k.dst = f x := rfl
  have g := h.replace_step a b
  refine ⟨_,g,?_⟩
  apply cancel (p := k) (b.trans (g.walk_src _).symm)
    (show k.dst = (push f (A.walk p m)).src by rw [src_push,h.walk_src,b])
  rw [h.replace_all a,per.move]
  have e := natural H (h.walk_src m) ((h.walk_dst m).trans (per.back _))
  rwa [push_id] at e

end Wheel.Step

namespace Fan
variable {ι : Type} {b : ι → X} {W : Wheel (Fan b)} {u : Fan b} {l : Leg (Fan b)}

theorem in_fiber (h : W.Step u l) (per : W.Period m) (j : ι) :
    ∃ (v : Fiber b (b j)) (q : Leg (Fan b)) (z : Loop v),
      W.Step (incl b (b j) v) q ∧ W.walk q m = push (incl b (b j)) z.val := by
  let H := ((retract b j).trans (unpause b)).symm
  obtain ⟨q,hq,e⟩ := h.retarget per H
  let z := h.lap (per.back _)
  refine ⟨back b j u,q,Loop.send (back b j) rfl z,hq,?_⟩
  rw [e,Loop.send_val,push_comp]
  rfl

end Fan

end
end Circuit
end OrientedLatticeShift

/-! Actions on fans with one block and with m repeated blocks. A full
turn of the small fan moves the large fan by precisely one block. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Rotor
open Leg

variable {X : Type} [TopologicalSpace X] {m N : ℕ} {A : Wheel X} {x : X}

def turn (m n : ℕ) (i : Fin N) : Fin N :=
  ⟨(i.val + n*(m-1)) % N,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem turn_zero (m : ℕ) (i : Fin N) : turn m 0 i = i := by
  apply Fin.ext
  simp [turn,Nat.mod_eq_of_lt i.isLt]

theorem turn_add (m a b : ℕ) (i : Fin N) : turn m (a+b) i = turn m b (turn m a i) := by
  apply Fin.ext
  simp only [turn,Nat.add_mul,Nat.mod_add_mod,Nat.add_assoc]

theorem turn_all (m : ℕ) (i : Fin N) : turn m N i = i := by
  apply Fin.ext
  simp [turn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

variable [NeZero m]

def lane (i : Fin (m*m)) : Fin m := ⟨i.val % m,Nat.mod_lt _ (NeZero.pos _)⟩
def row (i : Fin (m*m)) := i.val / m

theorem row_lt (i : Fin (m*m)) : row i < m := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr i.isLt

theorem lane_turn (n : ℕ) (i : Fin (m*m)) :
    lane (turn m n i) = turn m n (lane i) := by
  apply Fin.ext
  simp only [lane,turn,Nat.mod_mod_of_dvd _ (dvd_mul_right m m),Nat.mod_add_mod]

omit [NeZero m] in
theorem full_turn (n : ℕ) (i : Fin m) : turn m (n*m) i = i := by
  apply Fin.ext
  change (i.val+n*m*(m-1))%m = i.val
  rw [Nat.mul_comm n m,Nat.mul_assoc]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

theorem lane_back (n : ℕ) (i : Fin (m*m)) : lane (turn m (n*m) i) = lane i := by
  rw [lane_turn,full_turn]

theorem row_turn {n : ℕ} (hn : n < m) (i : Fin (m*m)) :
    row (turn m (n*m) i) = 0 ↔ row i = n := by
  have hm := NeZero.pos m
  have e : (n + n*(m-1)) % m = 0 := by
    rw [Nat.add_comm n (n*(m-1)),← Nat.mul_succ,Nat.succ_eq_add_one, Nat.sub_add_cancel hm, Nat.mul_mod_left]
  change (i.val + n*m*(m-1)) % (m*m) / m = 0 ↔ _
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm n m,Nat.mul_assoc,Nat.add_mul_div_left _ _ hm]
  change (row i + n*(m-1)) % m = 0 ↔ _
  refine ⟨fun h => ?_,fun h => by rw [h,e]⟩
  have z : row i ≡ n [MOD m] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n*(m-1)))
    (show row i + n*(m-1) ≡ n + n*(m-1) [MOD m] from h.trans e.symm)
  exact (Nat.mod_eq_of_lt (row_lt i)).symm.trans (Eq.trans z (Nat.mod_eq_of_lt hn))

def anchors (A : Wheel X) (m : ℕ) (x : X) (i : Fin m) := A.act i x

theorem anchor_turn (h : A.Period m) (n : ℕ) (i : Fin m) :
    A.act n (anchors A m x (turn m n i)) = anchors A m x i := by
  change A.act n (A.act ((i.val+n*(m-1))%m) x) = A.act i.val x
  rw [h.mod,← A.at_add,show n+(i.val+n*(m-1)) = i.val+n*m by
    rw [Nat.add_left_comm,Nat.add_comm n (n*(m-1)),← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (NeZero.pos m)],(h.mul n).skip]

section
omit [NeZero m]

def Good (A : Wheel X) (m : ℕ) (f : Fin N → X) : Prop :=
  ∀ n i, A.act n (f (turn m n i)) = f i

variable {f : Fin N → X}

def action (h : Good A m f) (n : ℕ) : C(Fan f,Fan f) :=
  ⟨fun u => ⟨A.act n u.tip,fun i => ((u.arm (turn m n i)).map (A.act n).continuous).cast
    (h n i).symm rfl⟩,by
    apply Fan.cont
    · change Continuous fun u : Fan f => A.act n u.tip
      exact (A.act n).continuous.comp Fan.cont_tip
    intro i
    exact (A.act n).continuous.comp (Fan.cont_arm (turn m n i))⟩

@[simp] theorem act_tip (h : Good A m f) (n : ℕ) (u : Fan f) :
    (action h n u).tip = A.act n u.tip := rfl
@[simp] theorem act_arm (h : Good A m f) (n : ℕ) (u : Fan f) (i : Fin N) (t : I) :
    (action h n u).arm i t = A.act n (u.arm (turn m n i) t) := rfl

def wheel (h : Good A m f) : Wheel (Fan f) where
  act := action h
  zero := by
    apply ContinuousMap.ext
    intro u
    apply Fan.ext
    · simp
    intro i t
    change (action h 0 u).arm i t = u.arm i t
    rw [act_arm,turn_zero,A.apply_zero]
  add a b := by
    apply ContinuousMap.ext
    intro u
    apply Fan.ext
    · simp only [act_tip,ContinuousMap.comp_apply,A.at_add]
    intro i t
    change (action h (a+b) u).arm i t = (action h a (action h b u)).arm i t
    rw [act_arm,act_arm,act_arm,A.at_add,turn_add]

theorem wheel_period (h : Good A m f) (a : A.Period N) : (wheel h).Period N := by
  apply ContinuousMap.ext
  intro u
  change action h N u = u
  apply Fan.ext
  · rw [act_tip,a.back]
  intro i t
  rw [act_arm,turn_all,a.back]

end

def small (h : A.Period m) (x : X) : Wheel (Fan (anchors A m x)) :=
  wheel (m := m) (A := A) (fun n i => anchor_turn h n i)

def large (h : A.Period m) (x : X) : Wheel (Fan (anchors A m x ∘ lane)) :=
  wheel (m := m) (A := A) (fun n i => by
    dsimp only [Function.comp_def]
    rw [lane_turn,anchor_turn h])

theorem small_period (h : A.Period m) (x : X) : (small h x).Period m :=
  wheel_period _ h

theorem large_period (h : A.Period m) (x : X) : (large h x).Period (m*m) :=
  wheel_period _ (h.mul m)

theorem projects (h : A.Period m) (x : X) :
    Wheel.Equivariant (large h x) A (Fan.point _) := fun _ _ => rfl

theorem repeats (h : A.Period m) (x : X) :
    Wheel.Equivariant (small h x) (large h x) (Fan.repeatArms _ lane) := by
  intro n u
  apply Fan.ext
  · rfl
  intro i t
  change A.act n (u.arm (turn m n (lane i)) t) = A.act n (u.arm (lane (turn m n i)) t)
  rw [lane_turn]

theorem repeated_fixed (h : A.Period m) (x : X) (u : Fan (anchors A m x)) :
    (large h x).act m (Fan.repeatArms _ lane u) = Fan.repeatArms _ lane u := by
  rw [← repeats h x m,(small_period h x).back]

theorem repeated_move (h : A.Period m) (x : X) (p : Leg (Fan (anchors A m x))) :
    (large h x).move m (push (Fan.repeatArms _ lane) p) = push (Fan.repeatArms _ lane) p := by
  rw [← (repeats h x).move,(small_period h x).move]

omit [NeZero m] in
theorem reduced {p : Leg X} (c : A.Closes x p m) (h : A.Period m) (i : ℕ) :
    A.walk p (i%m) = A.walk p i := by
  have t := (c.times h (i/m)).skip (h.mul (i/m)) (i%m)
  rw [Nat.mul_comm (i/m) m,Nat.mod_add_div] at t
  exact t.symm

theorem smaller_step {p : Leg X} (c : A.Closes x p m) (h : A.Period m) :
    ∃ u q, (small h x).Step u q := by
  have pick (i : Fin m) : ∃ a : Path (anchors A m x i) x, seg a = (A.walk p i)⁻¹ :=
    representative _ (c.walk_dst i) (c.walk_src i)
  let u : Fan (anchors A m x) := ⟨x,fun i => (pick i).choose⟩
  let v := (small h x).act 1 u
  obtain ⟨g,hg⟩ : ∃ g : Path u.tip v.tip, seg g = p := representative _ c.src c.dst
  have s (i : Fin m) : seg (u.arm i) = (A.walk p i)⁻¹ := (pick i).choose_spec
  have k (i : Fin m) : seg (v.arm i) = A.move 1 (seg (u.arm (turn m 1 i))) := by
    unfold v small wheel action
    simp only [ContinuousMap.coe_mk,seg_cast,seg_map,Wheel.move]
  have eq (i : Fin m) : seg (u.arm i) * seg g = seg (v.arm i) := by
    rw [s,hg,k,s,Wheel.move_inv]
    have j : A.walk p (turn m 1 i) = A.walk p (i.val+(m-1)) := by
      change A.walk p ((i.val + 1*(m-1))%m) = _
      rw [Nat.one_mul,reduced c h]
    rw [j,← c.twist h i.val (NeZero.pos m)]
    have link : p.dst = (A.move 1 (A.walk p (i.val+(m-1)))).src := by
      rw [c.dst,Wheel.move_src,c.walk_src]
    rw [inv_product link,assoc (p := (A.move 1 (A.walk p (i.val+(m-1))))⁻¹)
      (q := p⁻¹) (r := p) link.symm rfl,Leg.inv_mul]
    exact stop_right link.symm
  obtain ⟨l⟩ := Fan.connected g eq
  exact ⟨u,seg l,rfl,rfl⟩

end Rotor

end
end Circuit
end OrientedLatticeShift

/-! Distributing a loop in the fiber among blocks. At the end of one
small period the action on the fiber simply permutes these blocks. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Rotor
open Leg

variable {X : Type} [TopologicalSpace X] {m : ℕ} [NeZero m]
  {b : Fin m → X} {y : X}

abbrev repeatTuple (u : Fan.Fiber b y) : Fan.Fiber (b ∘ lane) y := fun i => u (lane i)

def copy (u : Fan.Fiber b y) (P : ℕ → Prop) :
    C(Fan.Fiber b y,Fan.Fiber (b ∘ lane) y) := by
  classical
  refine ⟨fun v i => if P (row i) then v (lane i) else u (lane i),?_⟩
  apply continuous_pi
  intro i
  by_cases h : P (row i)
  · simp only [if_pos h]; exact continuous_apply _
  simp only [if_neg h]; exact continuous_const

theorem copy_self (u : Fan.Fiber b y) (P : ℕ → Prop) : copy u P u = repeatTuple u := by
  funext i; simp [copy,repeatTuple]

variable {u : Fan.Fiber b y}
def piece (P : ℕ → Prop) (c : Loop u) : Loop (repeatTuple u) :=
  Loop.send (copy u P) (copy_self u P) c

open Classical in
theorem piece_proj (P : ℕ → Prop) (c : Loop u) (i : Fin (m*m)) :
    Loop.send (proj _ i) rfl (piece P c) =
      if P (row i) then Loop.send (proj _ (lane i)) rfl c else 1 := by
  apply Loop.ext
  simp only [piece,Loop.send_val,← push_comp]
  split
  next h =>
    have e : (proj _ i).comp (copy u P) = proj _ (lane i) := by
      apply ContinuousMap.ext; intro a
      simp [copy,proj,h]
    rw [e,Loop.send_val]
  next h =>
    have e : (proj _ i).comp (copy u P) =
        ContinuousMap.const (Fan.Fiber b y) (u (lane i)) := by
      apply ContinuousMap.ext; intro a
      simp [copy,proj,h]
    rw [e,Loop.val_one]
    obtain ⟨p,hp⟩ := Loop.onto c
    rw [← hp]
    rfl

theorem piece_zero (c : Loop u) : piece (· < 0) c = 1 := by
  apply Loop.pi_ext
  intro i
  rw [piece_proj,if_neg (Nat.not_lt_zero _),map_one]
  rfl

theorem piece_succ (c : Loop u) (n : ℕ) :
    piece (· < (n+1)) c = piece (· < n) c * piece (· = n) c := by
  classical
  apply Loop.pi_ext
  intro i
  rw [map_mul,piece_proj,piece_proj,piece_proj]
  split_ifs <;> first | omega | exact (mul_one _).symm | exact (one_mul _).symm

theorem copy_full (u : Fan.Fiber b y) :
    (Fan.incl (b ∘ lane) y).comp (copy u (· < m)) =
      (Fan.repeatArms b lane).comp (Fan.incl b y) := by
  apply ContinuousMap.ext
  intro v
  change Fan.incl _ _ _ = Fan.incl _ _ (repeatTuple v)
  apply congrArg
  funext i
  simp [copy,repeatTuple,row_lt i]

variable {A : Wheel X} {x : X}

def part {b : Fin m → X} {y : X} {u : Fan.Fiber b y} (P : ℕ → Prop) (c : Loop u) :
    Loop (Fan.repeatArms b lane (Fan.incl b y u)) :=
  Loop.send (Fan.incl (b ∘ lane) y) rfl (piece P c)

theorem part_full (c : Loop u) :
    (part (· < m) c).val = push (Fan.repeatArms b lane) (push (Fan.incl b y) c.val) := by
  change push (Fan.incl (b ∘ lane) y) (push (copy u (· < m)) c.val) = _
  rw [← push_comp,copy_full,push_comp]

theorem copy_turn (h : A.Period m) (x : X) (v : Fan.Fiber (anchors A m x) y)
    {n : ℕ} (hn : n < m) :
    ((large h x).act (n*m)).comp
      ((Fan.incl _ y).comp (copy v (· = 0))) =
       (Fan.incl _ y).comp (copy v (· = n)) := by
  apply ContinuousMap.ext
  intro w
  apply Fan.ext
  · exact (h.mul n).back y
  intro i t
  change A.act (n*m) (copy v (· = 0) w (turn m (n*m) i) t) = copy v (· = n) w i t
  rw [(h.mul n).back]
  by_cases eq : row i = n
  · simp only [copy,ContinuousMap.coe_mk,if_pos ((row_turn hn i).mpr eq),if_pos eq]
    exact congrArg (fun j => w j t) (lane_back n i)
  simp only [copy,ContinuousMap.coe_mk,if_neg (mt (row_turn hn i).mp eq),if_neg eq]
  exact congrArg (fun j => v j t) (lane_back n i)

theorem part_turn (h : A.Period m) {v : Fan.Fiber (anchors A m x) y} (c : Loop v)
    {n : ℕ} (hn : n < m) :
    (large h x).move (n*m) (part (· = 0) c).val = (part (· = n) c).val := by
  let f := Fan.incl (anchors A m x ∘ lane) y
  change push ((large h x).act (n*m)) (push f (push (copy v (· = 0)) c.val)) =
    push f (push (copy v (· = n)) c.val)
  unfold f
  rw [← push_comp (copy v (· = 0)),← push_comp,copy_turn h x v hn,push_comp]

theorem parts {v : Fan.Fiber (anchors A m x) y} (c : Loop v)
    (h : A.Period m) {Q : Leg (Fan (anchors A m x ∘ lane))}
    (g : (large h x).Step (Fan.repeatArms _ lane (Fan.incl _ y v)) Q)
    (n : ℕ) (hn : n ≤ m) : g.accum m (part (· = 0) c) n = part (· < n) c := by
  have a : Abelian (Fan.repeatArms (anchors A m x) lane (Fan.incl _ y v)) :=
    Fan.abelian _ 0
  induction n with
  | zero =>
    rw [Wheel.Step.accum]
    apply Loop.ext
    change stop _ = push (Fan.incl (anchors A m x ∘ lane) y) (piece (· < 0) c).val
    rw [piece_zero,Loop.val_one,push_stop]
    rfl
  | succ n ih =>
    have e : (large h x).act (n*m) (Fan.repeatArms _ lane (Fan.incl _ y v)) =
        Fan.repeatArms _ lane (Fan.incl _ y v) := by
      rw [← repeats h x (n*m),((small_period h x).mul n).back]
    have u : g.auto (n*m) (part (· = 0) c) = part (· = n) c := by
      rw [g.auto_lap a e]
      exact Loop.ext (part_turn h c hn)
    rw [Wheel.Step.accum,ih (Nat.le_of_succ_le hn),u]
    have join := congrArg (Loop.send (Fan.incl (anchors A m x ∘ lane) y) rfl) (piece_succ c n)
    rw [map_mul] at join
    exact join.symm

theorem raised {p : Leg X} (c : A.Closes x p m) (h : A.Period m) :
    ∃ u q, (large h x).Closes u q (m*m) := by
  obtain ⟨u,a,ha⟩ := smaller_step c h
  obtain ⟨v,b,z,t,e⟩ := Fan.in_fiber ha (small_period h x) 0
  have g := t.map (repeats h x)
  have f := repeated_fixed h x (Fan.incl _ _ v)
  have comm : Abelian (Fan.repeatArms _ lane (Fan.incl _ _ v)) := Fan.abelian _ 0
  refine ⟨_,_,g.full_lap comm f (repeated_move _ _ _) (part (· = 0) z) ?_⟩
  rw [parts z h g m le_rfl]
  apply Loop.ext
  rw [part_full,Wheel.Step.lap_val,t.walk_map (repeats h x),e]

end Rotor

end
end Circuit
end OrientedLatticeShift

/-! Joining finitely many marker layers. We use weights in the unit interval,
with maximum one. The value is defined on the entire cube, and a label at
weight zero has no effect. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {m L : ℕ}
  {A : Wheel X} {B : Wheel Y} {S : Finset ι}

theorem Wheel.Period.same (h : A.Period L) {a b : ℕ} (e : a % L = b % L) :
    A.act a = A.act b := (h.mod a).symm.trans ((congrArg A.act e).trans (h.mod b))

theorem Wheel.Period.rev (h : A.Period L) (hl : 0 < L) (n : ℕ) (x : X) :
    A.act n (A.act (n*(L-1)) x) = x := by
  rw [← A.at_add,Nat.add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hl,
    (h.mul n).back]

theorem Wheel.Period.rev_add (h : A.Period L) (hl : 0 < L) (a n : ℕ) (x : X) :
    A.act ((a+n)*(L-1)) (A.act n x) = A.act (a*(L-1)) x := by
  rw [Nat.add_mul,A.at_add,← A.at_add (n*(L-1)) n,Nat.add_comm (n*(L-1)),
    A.at_add n,h.rev hl]

structure Blend (A : Wheel X) (L : ℕ) (S : Finset ι)
    (F : (ι → ℕ) → C((ι → I),X)) : Prop where
  ignore : ∀ a b w, (∀ i, w i ≠ 0 → a i % L = b i % L) → F a w = F b w
  shift : ∀ a w, (∃ i ∈ S, w i = 1) → ∀ n, F (fun i => a i+n) w = A.act n (F a w)

namespace Blend

variable {F : (ι → ℕ) → C((ι → I),Y)} {f : C(Y,X)} {z : X}

def addLayer (A : Wheel X) (B : Wheel Y) (L : ℕ) (i : ι)
    (H : f.Homotopy (ContinuousMap.const Y z)) (F : (ι → ℕ) → C((ι → I),Y)) (a : ι → ℕ) :
    C((ι → I),X) :=
  ⟨fun w => A.act (a i) (H (w i,B.act (a i*(L-1)) (F a w))),
    (A.act (a i)).continuous.comp (H.continuous.comp ((continuous_apply i).prodMk
      ((B.act (a i*(L-1))).continuous.comp (F a).continuous)))⟩

theorem add_zero (h : B.Period L) (l : 0 < L) (e : B.Equivariant A f)
    (H : f.Homotopy (ContinuousMap.const Y z))
    (i : ι) (a : ι → ℕ) (w : ι → I) (hw : w i = 0) :
    addLayer A B L i H F a w = f (F a w) := by
  simp only [addLayer,ContinuousMap.coe_mk,hw,H.apply_zero]
  rw [← e _ _,h.rev l]

theorem add_one (A : Wheel X) (B : Wheel Y) (H : f.Homotopy (ContinuousMap.const Y z))
    (i : ι) (a : ι → ℕ) (w : ι → I) (hw : w i = 1) :
    addLayer A B L i H F a w = A.act (a i) z := by
  simp [addLayer,hw]

theorem extra [DecidableEq ι] (h : Blend B L S F) (l : 0 < L)
    (p : A.Period L) (q : B.Period L) (e : B.Equivariant A f)
    (i : ι) (H : f.Homotopy (ContinuousMap.const Y z)) :
    Blend A L (insert i S) (addLayer A B L i H F) where
  ignore a b w k := by
    by_cases t : w i = 0
    · rw [add_zero q l e H _ _ _ t,add_zero q l e H _ _ _ t,h.ignore a b w k]
    have eq := k i t
    have r : (a i*(L-1)) % L = (b i*(L-1)) % L := by
      rw [Nat.mul_mod,Nat.mul_mod (b i),eq]
    simp only [addLayer,ContinuousMap.coe_mk,p.same eq,q.same r,h.ignore a b w k]
  shift a w good n := by
    by_cases t : w i = 1
    · rw [add_one A B H _ _ _ t,add_one A B H _ _ _ t,Nat.add_comm (a i) n,A.at_add]
    have r : ∃ j ∈ S, w j = 1 := by
      obtain ⟨j,hj,l⟩ := good
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),l⟩
    simp only [addLayer,ContinuousMap.coe_mk,h.shift a w r n,q.rev_add l]
    rw [Nat.add_comm (a i) n,A.at_add]

end Blend

/-- The number of layers is arbitrary and is fixed before the marker scale. -/
theorem mix_layers (S : Finset ι) [NeZero m] {x : X} {p : Leg X}
    (h : A.Period m) (c : A.Closes x p m) :
    ∃ L : ℕ, 0 < L ∧ m ∣ L ∧ ∃ F, Blend A L S F := by
  classical
  induction S using Finset.induction_on generalizing X m with
  | empty =>
    refine ⟨m,NeZero.pos m,dvd_refl _,fun _ => ContinuousMap.const _ x,?_,?_⟩
    · intros; rfl
    · intro _ _ k; simp at k
  | @insert i S _ ih =>
    obtain ⟨v,q,b⟩ := Rotor.raised c h
    obtain ⟨L,l,k,F,a⟩ := ih (Rotor.large_period h x) b
    have d : m ∣ L := (dvd_mul_right m m).trans k
    exact ⟨L,l,d,_,a.extra l (h.dvd d) ((Rotor.large_period h x).dvd k)
      (Rotor.projects h x) i (Fan.cone _ 0).symm⟩

end
end Circuit
end OrientedLatticeShift

/-! The space of local choices. A point records the allowed colors at
each phase, has a legal selection, and has bounded connected components
of edges on which arbitrary choices might conflict. The topology is the
lower topology for pointwise inclusion. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

open Set Filter Grid Relation
open scoped Topology

variable {d M : ℕ} {χ : Lattice d →+ ℤ}

abbrev Options := ℤ → Set (Fin 8)

def Follows (χ : Lattice d →+ ℤ) (S : Options) (f : ℤ → Fin 8) : Prop :=
  (∀ t, f t ∈ S t) ∧ ∀ t i, T8 (f t) (f (t + χ (basis i)))

def Trouble (χ : Lattice d →+ ℤ) (S : Options) (t : ℤ) (u v : Lattice d) : Prop :=
  (∃ i, v = u + basis i) ∧
    ∃ a ∈ S (t + χ u), ∃ b ∈ S (t + χ v), ¬T8 a b

def Undir {V : Type} (R : V → V → Prop) (u v : V) := R u v ∨ R v u

def Safe (χ : Lattice d →+ ℤ) (S : Options) : Prop :=
  ∀ t u v, ReflTransGen (Undir (Trouble χ S t)) u v → δ v u ≤ 2

theorem safe_clear {S : Options} (h : ∀ t i a b, a ∈ S t → b ∈ S (t+χ (basis i)) → T8 a b) :
    Safe χ S := by
  have none (t : ℤ) (u v : Lattice d) : ¬Trouble χ S t u v := by
    rintro ⟨⟨i,rfl⟩,a,ha,b,hb,hn⟩
    rw [map_add,← add_assoc] at hb
    exact hn (h _ i _ _ ha hb)
  intro t u v e
  rcases e.cases_tail with rfl|⟨w,_,f⟩
  · simp
  exact (f.elim (none _ _ _) (none _ _ _)).elim

structure Room (χ : Lattice d →+ ℤ) (M : ℕ) where
  opts : Options
  per : ∀ t, opts (t+M) = opts t
  possible : ∃ f, Follows χ opts f
  safe : Safe χ opts

namespace Room
variable {a b c : Room χ M}

@[ext] theorem ext (e : ∀ t, a.opts t = b.opts t) : a = b := by
  cases a; cases b; congr; exact funext e

instance : LE (Room χ M) := ⟨fun a b => ∀ t, a.opts t ⊆ b.opts t⟩

theorem le_iff : a ≤ b ↔ ∀ t, a.opts t ⊆ b.opts t := Iff.rfl

instance : PartialOrder (Room χ M) where
  le_refl a _ := Set.Subset.rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm a b h k := ext (fun t => Set.Subset.antisymm (h t) (k t))

instance : TopologicalSpace (Room χ M) where
  IsOpen U := ∀ a ∈ U, ∀ b, b ≤ a → b ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter U V h k a ha b hb := ⟨h a ha.1 b hb,k a ha.2 b hb⟩
  isOpen_sUnion W h a ha b hb := by
    obtain ⟨s,hs,k⟩ := Set.mem_sUnion.mp ha
    exact Set.mem_sUnion.mpr ⟨s,hs,h s hs a k b hb⟩

theorem zone (a : Room χ M) : IsOpen {b | b ≤ a} := fun _ h _ k => le_trans k h

theorem cont {Y : Type} [TopologicalSpace Y] {f : Y → Room χ M}
    (h : ∀ y, ∀ᶠ z in 𝓝 y, f z ≤ f y) : Continuous f := by
  apply continuous_def.mpr
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact (h y).mono (fun z hz => hu (f y) hy (f z) hz)

theorem below {Y : Type} [TopologicalSpace Y] {f : Y → Room χ M} (h : Continuous f) (y : Y) :
    ∀ᶠ z in 𝓝 y, f z ≤ f y :=
  ((zone (f y)).preimage h).mem_nhds (show y ∈ f ⁻¹' {b | b ≤ f y} from le_refl (f y))

def slide (n : ℕ) (a : Room χ M) : Room χ M where
  opts t := a.opts (t+n)
  per t := by rw [add_right_comm,a.per]
  possible := by
    obtain ⟨f,hs,h⟩ := a.possible
    exact ⟨fun t => f (t+n),fun _ => hs _,fun t i => by dsimp only; rw [add_right_comm]; exact h _ _⟩
  safe := by
    intro t u v e
    apply a.safe (t+n) u v
    have k (s w : Lattice d) (h : Trouble χ (fun r => a.opts (r+n)) t s w) :
        Trouble χ a.opts (t+n) s w := by
      simpa only [Trouble,add_right_comm t _ (n : ℤ)] using h
    exact ReflTransGen.mono (fun _ _ => Or.imp (k _ _) (k _ _)) _ _ e

theorem slide_mono (n : ℕ) (e : a ≤ b) : slide n a ≤ slide n b := fun _ => e _

def clock (χ : Lattice d →+ ℤ) (M : ℕ) : Wheel (Room χ M) where
  act n := ⟨slide n,cont fun a => (below continuous_id a).mono fun _ e => slide_mono n e⟩
  zero := by
    apply ContinuousMap.ext; intro a; apply ext; intro t
    change a.opts (t+↑(0:ℕ)) = a.opts t
    simp
  add n k := by
    apply ContinuousMap.ext; intro a; apply ext; intro t
    change a.opts (t+↑(n+k)) = a.opts (t+n+k)
    rw [Nat.cast_add,add_assoc]

theorem period (χ : Lattice d →+ ℤ) (M : ℕ) : (clock χ M).Period M := by
  apply ContinuousMap.ext
  intro a
  exact ext a.per

def choose (a : Room χ M) : ℤ → Fin 8 := a.possible.choose

theorem allowed (a : Room χ M) (t : ℤ) : a.choose t ∈ a.opts t := a.possible.choose_spec.1 t

theorem follows (a : Room χ M) (t : ℤ) (i : Fin d) :
    T8 (a.choose t) (a.choose (t+χ (basis i))) := a.possible.choose_spec.2 _ _

end Room

end
end Circuit
end OrientedLatticeShift

/-! A uniform bound for maps of cubes into the space of local choices.
The labels are discrete and can be chosen in advance for the entire ball. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

open Set Grid Filter
open scoped Topology

variable {d M L r : ℕ} {χ : Lattice d →+ ℤ} {ι : Type}

def residue (L : ℕ) (z : ℤ) := (z % (L : ℤ)).toNat

theorem residue_val (l : 0 < L) (z : ℤ) : (residue L z : ℤ) = z % (L : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_lt (l : 0 < L) (z : ℤ) : residue L z < L := by
  have e := residue_val l z
  have := Int.emod_lt_of_pos z (show (0:ℤ) < L by omega)
  omega

theorem residue_add (l : 0 < L) (u v : ℤ) :
    (residue L u + residue L v) % L = residue L (u+v) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_add,residue_val l,residue_val l,residue_val l,← Int.add_emod]

theorem Room.congr_phase (a : Room χ M) (h : M ∣ L) (l : 0 < L) (t z : ℤ) :
    a.opts (t + residue L z) = a.opts (t+z) := by
  rw [residue_val l]
  have hp : Function.Periodic a.opts (M : ℤ) := a.per
  have e : (M : ℤ) ∣ z - z % L := by
    have hd : (M : ℤ) ∣ (L : ℤ) := by exact_mod_cast h
    rw [Int.emod_def,sub_sub_cancel]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨k,hk⟩ := e
  have q := hp.int_mul k (t + z % L)
  rw [Int.cast_id,mul_comm k,← hk,show t + z % (L:ℤ) + (z - z % L) = t+z by abel] at q
  exact q.symm

theorem small_scale [Fintype ι] (F : (ι → ℕ) → C((ι → I),Room χ M)) (L : ℕ) :
    ∃ R : ℕ, 5 ≤ R ∧ ∀ (w : ι → I) (a : ι → ℕ), (∀ i, a i < L) →
      ∃ u, ∀ w' : ι → I, (∀ i, dist (w' i) (w i) ≤ 5/(R : ℝ)) → F a w' ≤ u := by
  classical
  let V (w : ι → I) := ⋂ a : ι → Fin L, {z | F (fun i => (a i).val) z ≤ F (fun i => (a i).val) w}
  have o (w) : IsOpen (V w) :=
    isOpen_iInter_of_finite (fun a => (Room.zone _).preimage (F _).continuous)
  have c : (Set.univ : Set (ι → I)) ⊆ ⋃ w, V w :=
    fun w _ => mem_iUnion.mpr ⟨w,mem_iInter.mpr fun a => le_refl (F (fun i => (a i).val) w)⟩
  obtain ⟨ε,hε,p⟩ := lebesgue_number_lemma_of_metric isCompact_univ o c
  obtain ⟨R,hR⟩ := exists_nat_gt (max (5:ℝ) (5 / ε))
  have h₅ := (le_max_left _ _).trans_lt hR
  have hr : 0 < (R : ℝ) := by linarith
  have h : 5 / (R : ℝ) < ε := by
    rw [div_lt_iff₀ hr,mul_comm]
    exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
  refine ⟨R,by exact_mod_cast h₅.le,?_⟩
  intro w a ha
  obtain ⟨t,ht⟩ := p w (mem_univ _)
  refine ⟨F a t,?_⟩
  intro w' hw'
  have e : w' ∈ Metric.ball w ε :=
    Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun i => (hw' i).trans_lt h)
  exact mem_iInter.mp (ht e) (fun i => ⟨a i,ha i⟩)

def amount (R n : ℕ) : I :=
  if h : 0 < R then ⟨(min n R : ℕ) / (R : ℝ),by
    have e : (0:ℝ) < R := by positivity
    exact ⟨by positivity,(div_le_one e).mpr (by exact_mod_cast min_le_right n R)⟩⟩
  else 0

theorem amount_one (hr : 0 < r) : amount r r = 1 := by
  apply Subtype.ext
  simp [amount,hr,div_self (show (r:ℝ) ≠ 0 by positivity)]

theorem amount_zero (r : ℕ) : amount r 0 = 0 := by
  unfold amount; split
  · apply Subtype.ext; simp
  rfl

theorem amount_dist {i j : ℕ} (hr : 0 < r) (hi : i ≤ j+5) (hj : j ≤ i+5) :
    dist (amount r i) (amount r j) ≤ 5 / (r : ℝ) := by
  have h₁ : (min i r : ℕ) ≤ min j r + 5 := by omega
  have h₂ : (min j r : ℕ) ≤ min i r + 5 := by omega
  have a : ((min i r : ℕ) : ℝ) ≤ ((min j r : ℕ) : ℝ) + 5 := by exact_mod_cast h₁
  have b : ((min j r : ℕ) : ℝ) ≤ ((min i r : ℕ) : ℝ) + 5 := by exact_mod_cast h₂
  rw [Subtype.dist_eq,Real.dist_eq]
  simp only [amount,dif_pos hr,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (by positivity)

end
end Circuit
end OrientedLatticeShift

/-! Reading nearby centers in a clopen marker layer. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Survey
open Leg

open Set Grid Filter
open scoped Topology
open Classical

variable {d R M L : ℕ} {D : Set (FreePart d)} {χ : Lattice d →+ ℤ}

theorem lc_of_finite {A : Type*} [Finite A] {Y : Type*}
    {f : (FreePart d) → A → Y} (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have e : ∀ᶠ z in 𝓝 x, ∀ i, f z i = f x i :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h i) x
  exact e.mono fun _ he => funext he

theorem lc_shift {A : Type*} {f : (FreePart d) → A} (hf : IsLocallyConstant f) (g : Lattice d) :
    IsLocallyConstant fun x => f (translate g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact ((tr_cont g).tendsto x).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp hf (translate g x))

theorem lc_mem {A : Set (FreePart d)} (h : IsClopen A) :
    IsLocallyConstant (fun x : (FreePart d) => x ∈ A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases e : x ∈ A
  · filter_upwards [h.2.mem_nhds e] with y hy
    exact propext ⟨fun _ => e,fun _ => hy⟩
  · filter_upwards [h.1.isOpen_compl.mem_nhds e] with y hy
    exact propext ⟨fun t => (hy t).elim,fun t => (e t).elim⟩

def scan (D : Set (FreePart d)) (R : ℕ) (x : FreePart d) : Ball d (3*R) → Prop :=
  fun g => translate g.val x ∈ D

theorem lc_scan (o : IsClopen D) (R : ℕ) : IsLocallyConstant (scan D R) :=
  lc_of_finite fun g => lc_shift (lc_mem o) g.val

def center (s : Ball d (3*R) → Prop) : Lattice d :=
  if h : ∃ g, s g then h.choose.val else 0

def height (s : Ball d (3*R) → Prop) : ℕ :=
  if ∃ g, s g then 2*R - δ (center s) 0 else 0

theorem unique (h : Apart (10*R) D) {x : FreePart d} {p : Lattice d}
    (e : translate p x ∈ D) (b : δ p 0 ≤ 3*R) :
    center (scan D R x) = p ∧ height (scan D R x) = 2*R - δ p 0 := by
  have ex : ∃ g, scan D R x g := ⟨⟨p,b⟩,e⟩
  have k : center (scan D R x) = p := by
    rw [center,dif_pos ex]
    apply apart_pair h (show translate ex.choose.val x ∈ D from ex.choose_spec) e
    have a := δ_triangle ex.choose.val 0 p
    rw [δ_comm 0 p] at a
    have := ex.choose.property
    omega
  exact ⟨k,by rw [height,if_pos ex,k]⟩

theorem active {x : FreePart d} (a : 0 < height (scan D R x)) :
    translate (center (scan D R x)) x ∈ D ∧ δ (center (scan D R x)) 0 < 2*R := by
  by_cases ex : ∃ g, scan D R x g
  · rw [height,if_pos ex] at a
    exact ⟨by rw [center,dif_pos ex]; exact ex.choose_spec,by omega⟩
  simp [height,ex] at a

theorem align (r : 5 ≤ R) (h : Apart (10*R) D) {x : FreePart d} {g : Lattice d}
    (b : δ g 0 ≤ 5) (a : 0 < height (scan D R (translate g x))) :
    center (scan D R x) = center (scan D R (translate g x)) + g ∧
      height (scan D R (translate g x)) ≤ height (scan D R x) + 5 := by
  obtain ⟨e,t⟩ := active a
  have u := δ_plus (center (scan D R (translate g x))) g
  rw [tr_add] at e
  obtain ⟨k,l⟩ := unique h e (by omega)
  have v := (unique h (active a).1 (by omega)).2
  exact ⟨k,by omega⟩

theorem motion (r : 5 ≤ R) (h : Apart (10*R) D) (x : FreePart d) {g : Lattice d}
    (b : δ g 0 ≤ 5) :
    height (scan D R (translate g x)) ≤ height (scan D R x) + 5 := by
  by_cases a : 0 < height (scan D R (translate g x))
  · exact (align r h b a).2
  omega

theorem full (r : 5 ≤ R) (h : Apart (10*R) D) {x : FreePart d} (hx : x ∈ near R D) :
    amount R (height (scan D R x)) = 1 := by
  obtain ⟨p,b,e⟩ := near_iff.mp hx
  have hr : 0 < R := by omega
  rw [(unique h e (by omega)).2,← amount_one hr]
  simp only [amount,dif_pos hr,min_eq_right (show R ≤ 2*R - δ p 0 by omega),min_self]

theorem close (r : 5 ≤ R) (h : Apart (10*R) D) (x : FreePart d) {g : Lattice d}
    (b : δ g 0 ≤ 5) :
    dist (amount R (height (scan D R (translate g x)))) (amount R (height (scan D R x))) ≤
      5 / (R : ℝ) := by
  have a := motion r h (translate g x) (g := -g) (by rwa [δ_neg])
  rw [tr_add,neg_add_cancel,tr_zero] at a
  exact amount_dist (by omega) (motion r h _ b) a

structure Atlas (χ : Lattice d →+ ℤ) (M : ℕ) where
  chart : FreePart d → ℤ → Fin 8
  lc : IsLocallyConstant chart
  legal : ∀ x t i, T8 (chart x t) (chart x (t+χ (basis i)))
  common : ∀ x, ∃ u : Room χ M, ∀ g : Lattice d, δ g 0 ≤ 5 →
    ∀ t, chart (translate g x) (t-χ g) ∈ u.opts t

theorem charts [NeZero M] {v : Room χ M} {p : Leg (Room χ M)}
    (c : (Room.clock χ M).Closes v p M) : Nonempty (Atlas χ M) := by
  let := Fintype.ofFinite (Ball d 10)
  obtain ⟨L,l,e,F,H⟩ := mix_layers (Finset.univ : Finset (Ball d 10)) (Room.period χ M) c
  obtain ⟨R,r,k⟩ := small_scale F L
  obtain ⟨U,h,cover⟩ := palette d R (by omega)
  let s (x : FreePart d) (i : Ball d 10) := scan (U i) R x
  let a (x : FreePart d) (i : Ball d 10) := residue L (-χ (center (s x i)))
  let w (x : FreePart d) (i : Ball d 10) := amount R (height (s x i))
  let f (x : FreePart d) := F (a x) (w x)
  refine ⟨fun x => (f x).choose,?_,fun x => (f x).follows,?_⟩
  · have o : IsLocallyConstant s := lc_of_finite (fun i => lc_scan (h i).1 _)
    rw [IsLocallyConstant.iff_eventually_eq] at o ⊢
    intro x
    filter_upwards [o x] with y hy
    unfold f a w
    rw [hy]
  intro x
  obtain ⟨u,hu⟩ := k (w x) (a x) (fun _ => residue_lt l _)
  refine ⟨u,?_⟩
  intro g bg t
  let y := translate g x
  have hw : ∃ i ∈ (Finset.univ : Finset (Ball d 10)), w y i = 1 := by
    obtain ⟨i,hi⟩ := cover y
    exact ⟨i,Finset.mem_univ _,full r (h i).2 hi⟩
  have z : (Room.clock χ M).act (residue L (-χ g)) (f y) = F (a x) (w y) := by
    unfold f
    rw [← H.shift _ _ hw]
    apply H.ignore
    intro i hi
    have pos : 0 < height (s y i) := Nat.pos_of_ne_zero (fun h0 =>
      hi (by unfold w; rw [h0,amount_zero]))
    have u' : center (s x i) = center (s y i) + g := (align r (h i).2 bg pos).1
    unfold a
    rw [residue_add l,u',map_add,neg_add,Nat.mod_eq_of_lt (residue_lt l _)]
  have he : (Room.clock χ M).act (residue L (-χ g)) (f y) ≤ u := by
    rw [z]
    exact hu _ (fun i => close r (h i).2 x bg)
  apply he t
  change (f y).choose (t-χ g) ∈ (f y).opts (t+residue L (-χ g))
  rw [Room.congr_phase _ e l,← sub_eq_add_neg]
  exact Room.allowed _ _

end Survey

end
end Circuit
end OrientedLatticeShift

/-! Patching local charts. Conflicts may be resolved on entire components
because they never escape the ball in which the palettes have a common bound. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Survey
open Leg

open Grid Relation Set Filter
open scoped Topology
namespace Atlas

variable {d M : ℕ} {χ : Lattice d →+ ℤ} (A : Atlas χ M)

def peek (x : FreePart d) (g : Lattice d) : Fin 8 := A.chart (translate g x) (-χ g)

def Fail (x : FreePart d) (i : Fin d) :=
  ∃ g h : Ball d 2, ¬ T8 (A.peek x g.val) (A.peek (translate (basis i) x) h.val)

def Edge (x : FreePart d) (u v : Lattice d) :=
  ∃ i, v = u + basis i ∧ A.Fail (translate u x) i

def cluster (x : FreePart d) : Set (Lattice d) :=
  {v | ReflTransGen (Undir (A.Edge x)) 0 v}

variable {A} {x : FreePart d} {u v : Lattice d}

theorem unit (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  simp only [basis,Pi.zero_apply,sub_zero]
  split <;> decide

theorem short (e : A.Edge x u v) : δ u v ≤ 1 := by
  obtain ⟨i,rfl,_⟩ := e
  rw [δ_comm,add_comm u,show δ (basis i + u) u = δ (basis i) 0 by simpa using δ_add (basis i) 0 u]
  exact unit i

theorem visible {a : Room χ M}
    (co : ∀ g, δ g 0 ≤ 5 → ∀ t, A.chart (translate g x) (t-χ g) ∈ a.opts t)
    (b : δ u 0 ≤ 3) (g : Ball d 2) :
    A.peek (translate u x) g.val ∈ a.opts (0+χ u) := by
  rw [peek,tr_add]
  have r := δ_plus g.val u
  have t := co (g.val+u) (by have := g.property; omega) (0+χ u)
  rwa [map_add,show (0:ℤ)+χ u-(χ g.val+χ u) = -χ g.val by abel] at t

theorem problem {a : Room χ M}
    (co : ∀ g, δ g 0 ≤ 5 → ∀ t, A.chart (translate g x) (t-χ g) ∈ a.opts t)
    (b : δ u 0 ≤ 3) (c : δ v 0 ≤ 3) (e : A.Edge x u v) : Trouble χ a.opts 0 u v := by
  obtain ⟨i,rfl,g,h,hf⟩ := e
  rw [tr_add,add_comm (basis i)] at hf
  exact ⟨⟨i,rfl⟩,_,visible co b g,_,visible co c h,hf⟩

theorem bounded (e : v ∈ A.cluster x) : δ v 0 ≤ 2 := by
  obtain ⟨a,co⟩ := A.common x
  apply a.safe 0
  change ReflTransGen _ _ _ at e
  induction e with
  | refl => exact .refl
  | @tail u v _ h ih =>
    have b := a.safe _ _ _ ih
    have t : δ v u ≤ 1 := h.elim (fun e => by rw [δ_comm]; exact short e) short
    have c : δ v 0 ≤ 3 := by have := δ_triangle v u 0; omega
    exact ih.tail (h.imp (problem co (by omega) c) (problem co c (by omega)))

theorem shift_edge {b : Lattice d} (e : A.Edge (translate b x) u v) :
    A.Edge x (u+b) (v+b) := by
  obtain ⟨i,rfl,h⟩ := e
  rw [tr_add] at h
  exact ⟨i,by abel,h⟩

theorem shift_cluster {b : Lattice d} (h : Undir (A.Edge x) 0 b)
    (e : v ∈ A.cluster (translate b x)) : v+b ∈ A.cluster x := by
  have f : ReflTransGen (Undir (A.Edge x)) (0+b) (v+b) :=
    ReflTransGen.lift (· + b) (fun _ _ => Or.imp shift_edge shift_edge) _ _ e
  rw [zero_add] at f
  exact f.head h

theorem shift_back {b : Lattice d} (h : Undir (A.Edge x) 0 b)
    (e : v ∈ A.cluster x) : v + -b ∈ A.cluster (translate b x) := by
  apply shift_cluster
  · have g : Undir (A.Edge (translate b x)) (b + -b) (0 + -b) := by
      have t : Undir (A.Edge (translate (-b) (translate b x))) b 0 := by
        rw [tr_add,neg_add_cancel,tr_zero]
        exact Or.symm h
      exact t.imp shift_edge shift_edge
    rwa [add_neg_cancel,zero_add] at g
  rwa [tr_add,neg_add_cancel,tr_zero]

theorem first (A : Atlas χ M) (x : FreePart d) :
    ∃ u ∈ A.cluster x, ∀ v ∈ A.cluster x, toLex u ≤ toLex v := by
  classical
  let := Fintype.ofFinite (Ball d 2)
  let s := Finset.univ.filter (fun g : Ball d 2 => g.val ∈ A.cluster x)
  have ne : s.Nonempty :=
    ⟨⟨0,by simp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩⟩
  obtain ⟨g,h,k⟩ := Finset.exists_min_image s (fun g => toLex g.val) ne
  exact ⟨g.val,(Finset.mem_filter.mp h).2,fun v e =>
    k ⟨v,bounded e⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)⟩

def owner (A : Atlas χ M) (x : FreePart d) := (first A x).choose
theorem own (A : Atlas χ M) (x : FreePart d) : A.owner x ∈ A.cluster x :=
  (first A x).choose_spec.1
theorem least (h : v ∈ A.cluster x) : toLex (A.owner x) ≤ toLex v :=
  (first A x).choose_spec.2 v h

theorem agree {b : Lattice d} (h : Undir (A.Edge x) 0 b) :
    A.owner (translate b x) + b = A.owner x := by
  apply toLex.injective
  apply le_antisymm _ (least (shift_cluster h (own _ _)))
  have e := add_le_add_left (least (shift_back h (own A x))) (toLex b)
  rwa [← toLex_add,← toLex_add,add_assoc,neg_add_cancel,add_zero] at e

theorem unchanged {y : FreePart d}
    (h : ∀ g : Ball d 5, A.chart (translate g.val x) = A.chart (translate g.val y))
    (p : δ u 0 ≤ 2) (q : δ v 0 ≤ 2) (e : A.Edge x u v) : A.Edge y u v := by
  have r (z : Lattice d) (t : δ z 0 ≤ 2) (g : Ball d 2) :
      A.peek (translate z x) g.val = A.peek (translate z y) g.val := by
    rw [peek,peek,tr_add,tr_add]
    have d' : δ (g.val + z) 0 ≤ 5 := by
      have := g.property
      have := δ_plus g.val z
      omega
    exact congrFun (h ⟨_,d'⟩) _
  obtain ⟨i,rfl,g,k,hf⟩ := e
  refine ⟨i,rfl,g,k,?_⟩
  rw [tr_add,add_comm (basis i),r _ p g,r _ q k] at hf
  rwa [tr_add,add_comm (basis i)]

theorem near_subset {y : FreePart d}
    (h : ∀ g : Ball d 5, A.chart (translate g.val x) = A.chart (translate g.val y)) :
    A.cluster x ⊆ A.cluster y := by
  intro w e
  change ReflTransGen _ _ _ at e ⊢
  induction e with
  | refl => exact .refl
  | @tail u v f t ih =>
    have p := bounded (A := A) (x := x) f
    have q := bounded (A := A) (x := x) (f.tail t)
    exact ih.tail (t.imp (unchanged h p q) (unchanged h q p))

def color (A : Atlas χ M) (x : FreePart d) := A.peek x (A.owner x)

theorem continuous (A : Atlas χ M) : Continuous A.color := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have k : ∀ᶠ y in 𝓝 x, ∀ g : Ball d 5,
      A.chart (translate g.val y) = A.chart (translate g.val x) :=
    eventually_all.mpr fun g =>
      (IsLocallyConstant.iff_eventually_eq _).mp (lc_shift A.lc g.val) x
  filter_upwards [k] with y h
  have e : A.owner y = A.owner x :=
    toLex.injective (le_antisymm (least (near_subset (fun g => (h g).symm) (own _ _)))
      (least (near_subset h (own _ _))))
  rw [color,color,e,peek,peek]
  exact congrFun (h ⟨_,(bounded (own A x)).trans (by decide)⟩) _

theorem good (A : Atlas χ M) (x : FreePart d) (i : Fin d) :
    T8 (A.color x) (A.color (translate (basis i) x)) := by
  by_cases h : A.Fail x i
  · have e : A.Edge x 0 (basis i) := ⟨i,(zero_add _).symm,by rwa [tr_zero]⟩
    have k := agree (Or.inl e : Undir (A.Edge x) 0 (basis i))
    rw [color,color,peek,peek,tr_add,k]
    have z : -χ (A.owner (translate (basis i) x)) = -χ (A.owner x) + χ (basis i) := by
      rw [← k,map_add]
      abel
    rw [z]
    exact A.legal _ _ _
  by_contra no
  exact h ⟨⟨_,bounded (own A x)⟩,⟨_,bounded (own A (translate (basis i) x))⟩,no⟩

theorem transfer [NeZero M] {v : Room χ M} {p : Leg (Room χ M)}
    (c : (Room.clock χ M).Closes v p M) : ContinuousTo d T8 := by
  obtain ⟨A⟩ := charts c
  refine ⟨A.color,A.continuous,?_⟩
  rintro x _ ⟨i,rfl⟩
  exact A.good x i

end Atlas
end Survey

end
end Circuit
end OrientedLatticeShift

/-! Independent odd periods for the physical directions and a nine-cycle
for the word. A single phase parameter records all of them. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

open Grid

def oddLen (k : ℕ) := 2*k+1

structure Dial (d : ℕ) where
  M : ℕ
  pos : 0 < M
  nine : 9 ∣ M
  K : Fin d → ℕ
  big : ∀ i, 0 < K i
  divides : ∀ i, oddLen (K i) ∣ M
  χ : Lattice d →+ ℤ
  weight : ∀ i, 0 < χ (basis i)
  layer : ∀ i, χ (basis i) ≡ -1 [ZMOD 9]
  axis : ∀ i j, χ (basis i) ≡ basis i j [ZMOD (oddLen (K j) : ℤ)]

namespace Dial

variable {d : ℕ}

def stage : ℕ → ℕ
  | 0 => 4
  | n+1 => stage n * oddLen (stage n)

theorem stage_pos (n : ℕ) : 0 < stage n := by
  induction n with
  | zero => decide
  | succ n ih => rw [stage]; exact Nat.mul_pos ih (Nat.succ_pos _)

theorem factor {m n : ℕ} (h : m < n) : oddLen (stage m) ∣ stage n := by
  induction n, h using Nat.le_induction with
  | base => rw [stage]; exact dvd_mul_left _ _
  | succ n _ ih => rw [stage]; exact dvd_mul_of_dvd_left ih _

theorem separate {m n : ℕ} (h : m < n) :
    Nat.Coprime (oddLen (stage m)) (oddLen (stage n)) := by
  apply Nat.Coprime.coprime_dvd_left (factor h)
  rw [show oddLen (stage n) = 1+2*stage n by unfold oddLen; omega,
    Nat.coprime_add_mul_right_right]
  simp

def linear (a : Fin d → ℕ) : Lattice d →+ ℤ where
  toFun v := ∑ i, (a i : ℤ) * v i
  map_zero' := by simp
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib]

theorem linear_basis (a : Fin d → ℕ) (i : Fin d) : linear a (basis i) = a i := by
  simp [linear,basis]

theorem exists_dial (d : ℕ) : Nonempty (Dial d) := by
  let s (i : Fin (d+1)) := oddLen (stage i.val)
  have ps (i) : 0 < s i := Nat.succ_pos _
  have pc : (↑(Finset.univ : Finset (Fin (d+1))) : Set _).Pairwise
      (Function.onFun Nat.Coprime s) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with p|p
    · exact separate p
    exact (separate p).symm
  let r (i : Fin d) (j : Fin (d+1)) := if j = 0 then 8 else if j = i.succ then 1 else 0
  let a (i : Fin d) :=
    Nat.chineseRemainderOfFinset (r i) s Finset.univ (fun j _ => (ps j).ne') pc
  have e (i : Fin d) : (a i).val ≡ 8 [MOD 9] := (a i).property 0 (Finset.mem_univ _)
  have f (i j : Fin d) : (a i).val ≡ (if j = i then 1 else 0) [MOD s j.succ] := by
    simpa [r] using (a i).property j.succ (Finset.mem_univ _)
  have dvd (i) : s i ∣ ∏ j, s j := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  refine ⟨∏ j, s j,Finset.prod_pos (fun j _ => ps j),dvd 0,
    fun i => stage i.succ.val,fun _ => stage_pos _,fun i => dvd i.succ,
    linear (fun i => (a i).val),?_,?_,?_⟩
  · intro i
    rw [linear_basis]
    have z := e i
    change (a i).val % 9 = 8 % 9 at z
    omega
  · intro i
    rw [linear_basis]
    exact (Int.natCast_modEq_iff.mpr (e i)).trans (by decide)
  intro i j
  rw [linear_basis,basis]
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using Int.natCast_modEq_iff.mpr (f i j)

variable (D : Dial d) (i : Fin d) (t : ℤ)

abbrev w := D.χ (basis i)
abbrev len := oddLen (D.K i)

theorem len_pos : 0 < D.len i := Nat.succ_pos _
def read := residue (D.len i) t

theorem read_bound : D.read i t ≤ 2 * D.K i :=
  Nat.le_of_lt_succ (residue_lt (D.len_pos i) t)

theorem mod_read : (D.read i t : ℤ) ≡ t [ZMOD (D.len i : ℤ)] := by
  rw [read,residue_val (D.len_pos i)]
  exact Int.mod_modEq _ _

theorem read_eq {u v : ℤ} (e : u ≡ v [ZMOD (D.len i : ℤ)]) : D.read i u = D.read i v :=
  congrArg Int.toNat e

theorem read_per : D.read i (t+D.M) = D.read i t := by
  apply D.read_eq
  have h : (D.len i : ℤ) ∣ (D.M : ℤ) := by exact_mod_cast D.divides i
  simpa only [add_zero] using (Int.ModEq.refl t).add (Int.modEq_zero_iff_dvd.mpr h)

theorem read_fixed {j : Fin d} (h : i ≠ j) : D.read i (t + D.w j) = D.read i t := by
  apply D.read_eq
  simpa [basis,h] using (Int.ModEq.refl t).add (D.axis j i)

def roll (k n : ℕ) : ℕ := if n = 2*k then 0 else n+1

theorem read_next : D.read i (t + D.w i) = roll (D.K i) (D.read i t) := by
  have e : (D.read i (t+D.w i) : ℤ) ≡ (D.read i t : ℤ) + 1 [ZMOD (D.len i : ℤ)] := by
    have c := (D.mod_read i (t + D.w i)).trans ((D.mod_read i t).symm.add (D.axis i i))
    simpa [basis] using c
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,Int.natCast_modEq_iff] at e
  change D.read i (t+D.w i) % D.len i = (D.read i t + 1) % D.len i at e
  rw [Nat.mod_eq_of_lt (show D.read i (t+D.w i) < D.len i from
    Nat.lt_succ_of_le (D.read_bound i _))] at e
  rw [e,roll]
  split
  · rename_i h
    rw [h]; exact Nat.mod_self _
  · exact Nat.mod_eq_of_lt (by unfold len oddLen; have := D.read_bound i t; omega)

def letter (k n : ℕ) : Fin 3 :=
  if n = 2*k then 2 else if n % 2 = 0 then 0 else 1

theorem different {k n : ℕ} (h : 0 < k) :
    letter k n ≠ letter k (roll k n) := by
  unfold roll letter
  split_ifs <;> omega

def label := letter (D.K i) (D.read i t)

theorem change : D.label i t ≠ D.label i (t+D.w i) := by
  unfold label
  rw [read_next]
  exact different (D.big i)

end Dial

end
end Circuit
end OrientedLatticeShift

/-! Periodic perturbations of the three scores. At a wrap the third
coordinate falls relative to the other two. The sum of the first two
integer coordinates recovers every physical residue by reduction. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Finset

variable {d : ℕ} (D : Dial d) (i : Fin d) (t : ℤ)

def stair (n : ℕ) (a : Fin 3) : ℤ :=
  if a = 0 then ((n+1)/2 : ℕ) else if a = 1 then (n/2 : ℕ) else 0

theorem stair_sum (n : ℕ) : stair n 0 + stair n 1 = n := by
  simp [stair]
  omega

theorem stair_step {k : ℕ} (h : 0 < k) (n : ℕ) :
    ∃ l : ℤ, 0 < l ∧ ∃ c : ℤ, ∀ a, stair (roll k n) a =
      stair n a + (if a = letter k n then l else 0) - c := by
  by_cases e : n = 2*k
  · refine ⟨k,by omega,k,?_⟩
    intro a
    fin_cases a <;> simp [e,stair,roll,letter]
    omega
  refine ⟨1,by decide,0,?_⟩
  intro a
  fin_cases a <;> simp [stair,roll,letter,e] <;> split_ifs <;> omega

def count (a : Fin 3) := ∑ i, D.w i * stair (D.read i t) a

theorem count_per (a : Fin 3) : D.count (t+D.M) a = D.count t a := by
  simp only [count,read_per]

theorem count_zero : D.count t 2 = 0 := by simp [count,stair]

theorem code : D.count t 0 + D.count t 1 ≡ t [ZMOD (D.len i : ℤ)] := by
  unfold count
  rw [← sum_add_distrib]
  simp only [← mul_add,stair_sum]
  rw [← sum_erase_add _ _ (mem_univ i)]
  have r : (∑ j ∈ univ.erase i, D.w j * (D.read j t : ℤ)) ≡ 0 [ZMOD (D.len i : ℤ)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro j hj
    have e := (mem_erase.mp hj).1.symm
    apply dvd_mul_of_dvd_left
    apply Int.modEq_zero_iff_dvd.mp
    simpa [basis,e] using D.axis j i
  simpa [basis] using r.add ((D.axis i i).mul (D.mod_read i t))

theorem count_inj {u v : ℤ} (h : D.count u = D.count v) : D.read i u = D.read i v := by
  have e := D.code i u
  rw [h] at e
  exact D.read_eq i (e.symm.trans (D.code i v))

theorem count_step : ∃ l : ℤ, 0 < l ∧ ∃ c : ℤ, ∀ a,
    D.count (t+D.w i) a = D.count t a + (if a = D.label i t then l else 0) - c := by
  obtain ⟨l,p,c,e⟩ := stair_step (D.big i) (D.read i t)
  refine ⟨D.w i * l,mul_pos (D.weight i) p,D.w i * c,?_⟩
  intro a
  unfold count
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => D.w j * stair (D.read j t) a)
    (mem_univ i)]
  have s : ∑ j ∈ univ.erase i, D.w j * stair (D.read j (t+D.w i)) a =
      ∑ j ∈ univ.erase i, D.w j * stair (D.read j t) a :=
    sum_congr rfl (fun j h => by rw [read_fixed _ j t (mem_erase.mp h).1])
  rw [s,read_next,e,mul_sub,mul_add,mul_ite,mul_zero]
  unfold label
  abel

def score (z : Fin 3 → ℝ) (a : Fin 3) : ℝ := z a - D.count t a

theorem slope (z : Fin 3 → ℝ) : ∃ l : ℝ, 0 < l ∧ ∃ c : ℝ, ∀ a,
    D.score (t+D.w i) z a = D.score t z a - (if a = D.label i t then l else 0) + c := by
  obtain ⟨l,p,c,e⟩ := D.count_step i t
  refine ⟨l,by exact_mod_cast p,c,?_⟩
  intro a
  rw [score,score,e,Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_zero]
  abel

end Dial

end
end Circuit
end OrientedLatticeShift

/-! Minimum and maximum choices with opposite tie-breaking orders.
A conflict can occur only along a line of ties at each endpoint. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Finset

abbrev Scores := Fin 3 → ℝ

def Low (s : Scores) (a : Fin 3) : Prop := ∀ b, s a ≤ s b
def High (s : Scores) (a : Fin 3) : Prop := ∀ b, s b ≤ s a

theorem low_exists (s : Scores) :
    ∃ a, Low s a ∧ ∀ b, s a = s b → a ≤ b := by
  classical
  obtain ⟨i,_,hi⟩ := exists_min_image univ s univ_nonempty
  let S := univ.filter (fun j => s j = s i)
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨a,h,k⟩ := exists_min_image S id ne
  have e := (mem_filter.mp h).2
  exact ⟨a,fun j => e.le.trans (hi j (mem_univ j)),fun b t =>
    k b (mem_filter.mpr ⟨mem_univ _,t.symm.trans e⟩)⟩

theorem high_exists (s : Scores) :
    ∃ a, High s a ∧ ∀ b, s a = s b → b ≤ a := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image univ s univ_nonempty
  let S := univ.filter (fun j => s j = s i)
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨a,h,k⟩ := exists_max_image S id ne
  have e := (mem_filter.mp h).2
  exact ⟨a,fun j => (hi j (mem_univ j)).trans e.ge,fun b t =>
    k b (mem_filter.mpr ⟨mem_univ _,t.symm.trans e⟩)⟩

def low (s : Scores) := (low_exists s).choose
def high (s : Scores) := (high_exists s).choose

theorem picked_low (s : Scores) : Low s (low s) := (low_exists s).choose_spec.1
theorem picked_high (s : Scores) : High s (high s) := (high_exists s).choose_spec.1

def Line (s : Scores) (j : Fin 3) : Prop := ∀ a b, a ≠ j → b ≠ j → s a = s b

def Flat (s : Scores) : Prop := ∀ a b, s a = s b

theorem third : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide

theorem meet {s : Scores} {i j : Fin 3} (a : Line s i) (b : Line s j) (e : i ≠ j) :
    Flat s := by
  obtain ⟨k,p,q⟩ := third i j
  have r (l) : s l = s k := by
    by_cases h : l = i
    · rw [h]; exact b _ _ e q
    exact a _ _ h p
  exact fun l m => (r l).trans (r m).symm

variable {d : ℕ} (D : Dial d) (i : Fin d) (t : ℤ) (z : Scores)

theorem ties {a : Fin 3} (h : Low (D.score t z) a)
    (k : High (D.score (t+D.w i) z) a) :
    a ≠ D.label i t ∧ Line (D.score t z) (D.label i t) ∧
      Line (D.score (t+D.w i) z) (D.label i t) := by
  obtain ⟨l,p,c,e⟩ := D.slope i t z
  have n : a ≠ D.label i t := by
    intro eq
    obtain ⟨b,hb,_⟩ := third (D.label i t) a
    have r := k b
    rw [e,e,if_neg hb,if_pos eq] at r
    linarith [h b]
  have even (b) (m : b ≠ D.label i t) : D.score t z b = D.score t z a := by
    have r := k b
    rw [e,e,if_neg m,if_neg n] at r
    linarith [h b]
  refine ⟨n,fun b u g f => (even _ g).trans (even _ f).symm,?_⟩
  intro b u g f
  rw [e,e,if_neg g,if_neg f,even b g,even u f]

theorem distinct :
    low (D.score t z) ≠ high (D.score (t+D.w i) z) := by
  intro e
  have h := (low_exists (D.score t z)).choose_spec
  have k := (high_exists (D.score (t+D.w i) z)).choose_spec
  change Low _ (low _) ∧ ∀ b, D.score t z (low (D.score t z)) = D.score t z b →
    low (D.score t z) ≤ b at h
  change High _ (high _) ∧ ∀ b, D.score (t+D.w i) z (high (D.score (t+D.w i) z)) =
    D.score (t+D.w i) z b → b ≤ high (D.score (t+D.w i) z) at k
  rw [← e] at k
  obtain ⟨n,r,s⟩ := D.ties i t z h.1 k.1
  obtain ⟨b,p,q⟩ := third (D.label i t) (low (D.score t z))
  exact q (le_antisymm (k.2 _ (s _ _ n p)) (h.2 _ (r _ _ n p)))

end Dial

end
end Circuit
end OrientedLatticeShift

/-! Bounding connected components of ties on the infinite lattice.
The key for a letter stays fixed on a walk of that letter. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Grid Relation

variable {d : ℕ} (D : Dial d) (t : ℤ) (z : Scores)

def key (j : Fin 3) (u : Lattice d) : Lattice d :=
  fun i => u i + if D.label i (t+D.χ u) = j then 1 else 0

theorem key_step (u : Lattice d) (i : Fin d) :
    D.key t (D.label i (t+D.χ u)) u =
      D.key t (D.label i (t+D.χ u)) (u+basis i) := by
  funext k
  simp only [key,Pi.add_apply,map_add,← add_assoc]
  by_cases e : k = i
  · subst k
    rw [if_pos rfl,if_neg (D.change i (t+D.χ u)).symm]
    simp [basis]
  have p : D.label k (t+D.χ u+D.χ (basis i)) = D.label k (t+D.χ u) := by
    unfold label
    rw [read_fixed _ k _ e]
  simp only [p,basis,if_neg e,add_zero]

def value (u : Lattice d) := D.score (t+D.χ u) z

def Link (u v : Lattice d) := ∃ j, D.key t j u = D.key t j v ∧
    Line (D.value t z u) j ∧ Line (D.value t z v) j

variable {D t z} {u v : Lattice d} {j : Fin 3}

theorem Link.symm (e : D.Link t z u v) : D.Link t z v u := by
  obtain ⟨a,h,k,l⟩ := e
  exact ⟨a,h.symm,l,k⟩

theorem key_near (h : D.key t j u = D.key t j v) : δ v u ≤ 1 := by
  apply δ_le.mpr
  intro i
  have e := congrFun h i
  unfold key at e
  split_ifs at e <;> omega

theorem flat_key (h : D.key t j u = D.key t j v)
    (p : Flat (D.value t z u)) (q : Flat (D.value t z v)) : u = v := by
  have c : D.count (t+D.χ u) = D.count (t+D.χ v) := by
    funext a
    have e := p a 2
    have f := q a 2
    simp only [value,score,count_zero,Int.cast_zero] at e f
    apply Int.cast_injective (α := ℝ)
    linarith
  funext i
  have e := congrFun h i
  simp only [key,label,D.count_inj i c] at e
  exact add_right_cancel e

/-- If the letter changed, the last run began at a flat vertex.
Two flat vertices on that run necessarily coincide. -/
def Trace (D : Dial d) (t : ℤ) (z : Scores) (u v : Lattice d) :=
  v = u ∨ ∃ m j, (m = u ∨ Flat (D.value t z m)) ∧ δ m u ≤ 1 ∧
    D.key t j m = D.key t j v ∧ Line (D.value t z v) j

theorem record (h : ReflTransGen (D.Link t z) u v) : D.Trace t z u v := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail v w _ e ih =>
    obtain ⟨k,hk,p,q⟩ := e
    right
    rcases ih with rfl|⟨m,j,r,b,a,s⟩
    · exact ⟨_,k,Or.inl rfl,by simp,hk,q⟩
    by_cases l : j = k
    · subst j
      exact ⟨m,k,r,b,a.trans hk,q⟩
    have f := meet s p l
    refine ⟨v,k,Or.inr f,?_,hk,q⟩
    rcases r with rfl|g
    · exact key_near a
    rw [← flat_key a g f]
    exact b

theorem diameter (h : ReflTransGen (D.Link t z) u v) : δ v u ≤ 2 := by
  rcases record h with rfl|⟨m,j,_,b,e,_⟩
  · simp
  have p := δ_triangle v m u
  have q := key_near e
  omega

end Dial

end
end Circuit
end OrientedLatticeShift

/-! Canonical edges in the space of choices. Every path in a principal
down-set is determined up to homotopy by its endpoints. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Room
open Leg

open Filter Set Classical
open scoped Topology

variable {d M : ℕ} {χ : Lattice d →+ ℤ} {a b c u v : Room χ M}

def rise (e : a ≤ b) : Path a b where
  toFun t := if t = 1 then b else a
  source' := by simp
  target' := by simp
  continuous_toFun := by
    apply cont
    intro t
    by_cases h : t = 1
    · simp only [h,if_true]
      exact Eventually.of_forall (fun s => by split <;> first | exact le_rfl | exact e)
    filter_upwards [isOpen_ne.mem_nhds h] with s hs
    simp only [if_neg h,if_neg hs,le_refl]

theorem rise_spec (e : a ≤ b) (t : I) : rise e t = if t = 1 then b else a := rfl

theorem rise_bound (e : a ≤ b) (t : I) : rise e t ≤ b := by
  rw [rise_spec]
  split
  · exact le_rfl
  exact e

theorem to_top (p : Path a b) (e : a ≤ u) (f : b ≤ u) (h : ∀ t, p t ≤ u) :
    seg p * seg (rise f) = seg (rise e) := by
  let H (s : I × I) : Room χ M := if s.1 = 1 then u else p s.2
  have o : Continuous H := by
    apply cont
    intro s
    unfold H
    by_cases k : s.1 = 1
    · simp only [k,if_true]
      exact Eventually.of_forall (fun z => by split <;> first | exact le_rfl | exact h _)
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds k,
      below (p.continuous.comp continuous_snd) s] with z hz he
    simpa only [Function.comp_apply,if_neg k,if_neg (show z.1 ≠ 1 from hz)] using he
  have j := diagram ⟨H,o⟩ p (rise f) (rise e) (Path.refl u)
    (by intro t; simp [H]) (by intro t; simp [H,rise_spec])
    (by intro t; simp [H,rise_spec]) (by intro t; simp [H])
  rwa [seg_const,stop_right (dst_seg _)] at j

def roof (e : a ≤ u) (f : b ≤ u) := seg (rise e) * (seg (rise f))⁻¹

theorem join_roof (e : a ≤ u) (f : b ≤ u) (g : c ≤ u) :
    roof e f * roof f g = roof e g := by
  unfold roof
  rw [← assoc (dst_mul (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl))
    (show (seg (rise f)).dst = ((seg (rise g))⁻¹).src from rfl)]
  rw [assoc (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl) (dst_inv _),
    inv_mul,stop_right (by rfl)]

theorem under (e : a ≤ u) (f : b ≤ u) (k : u ≤ v) :
    roof e f = roof (e.trans k) (f.trans k) := by
  unfold roof
  rw [← to_top (rise e) (e.trans k) k (fun t => (rise_bound e t).trans k),
    ← to_top (rise f) (f.trans k) k (fun t => (rise_bound f t).trans k),
    inv_product (show (seg (rise f)).dst = (seg (rise k)).src from rfl),
    ← assoc (show (seg (rise e) * seg (rise k)).dst = ((seg (rise k))⁻¹).src from
      dst_mul (by rfl)) (show ((seg (rise k))⁻¹).dst = ((seg (rise f))⁻¹).src from rfl),
    cancel_right (show (seg (rise e)).dst = (seg (rise k)).src from rfl)]

def Shared (a b : Room χ M) := ∃ u, a ≤ u ∧ b ≤ u

theorem least_cover (h : Shared a b) : ∃ c, a ≤ c ∧ b ≤ c ∧ ∀ u, a ≤ u → b ≤ u → c ≤ u := by
  obtain ⟨u,e,f⟩ := h
  let S : Options := fun t => a.opts t ∪ b.opts t
  have g (t) : S t ⊆ u.opts t := union_subset (e t) (f t)
  have safe : Safe χ S := by
    intro t x y r
    have k (w z : Lattice d) (l : Trouble χ S t w z) : Trouble χ u.opts t w z := by
      obtain ⟨i,j,p,m,q,o⟩ := l
      exact ⟨i,j,g _ p,m,g _ q,o⟩
    exact u.safe t x y (Relation.ReflTransGen.mono (fun _ _ => Or.imp (k _ _) (k _ _)) _ _ r)
  let c : Room χ M := ⟨S,fun t => by simp [S,a.per,b.per],
    ⟨a.choose,fun t => Or.inl (a.allowed t),a.follows⟩,safe⟩
  exact ⟨c,fun _ => subset_union_left,fun _ => subset_union_right,
    fun _ i j t => union_subset (i t) (j t)⟩

def jump (a b : Room χ M) : Leg (Room χ M) :=
  if h : Shared a b then roof (least_cover h).choose_spec.1 (least_cover h).choose_spec.2.1
  else stop a

theorem via_top (e : a ≤ u) (f : b ≤ u) : jump a b = roof e f := by
  have h : Shared a b := ⟨_,e,f⟩
  rw [jump,dif_pos h]
  exact under _ _ ((least_cover h).choose_spec.2.2 _ e f)

theorem jumps (h : Shared a b) : (jump a b).src = a ∧ (jump a b).dst = b := by
  obtain ⟨u,e,f⟩ := h
  rw [via_top e f,roof,src_mul,dst_mul (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl)]
  exact ⟨rfl,rfl⟩

theorem flip (h : Shared a b) : jump b a = (jump a b)⁻¹ := by
  obtain ⟨u,e,f⟩ := h
  rw [via_top e f,via_top f e,roof,roof,
    inv_product (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl),Leg.inv_inv]

theorem along (e : a ≤ u) (f : b ≤ u) (g : c ≤ u) :
    jump a b * jump b c = jump a c := by
  rw [via_top e f,via_top f g,via_top e g,join_roof]

theorem as_path (p : Path a b) (h : ∀ t, p t ≤ u) : seg p = jump a b := by
  have e : a ≤ u := p.source ▸ h 0
  have f : b ≤ u := p.target ▸ h 1
  rw [via_top e f,roof,← to_top p e f h,cancel_right (show (seg p).dst = (seg (rise f)).src from rfl)]

theorem move_rise (n : ℕ) (e : a ≤ u) :
    (clock χ M).move n (seg (rise e)) = seg (rise (slide_mono n e)) := by
  rw [Wheel.move,← seg_map]
  apply Leg.of_eq
  intro t
  change slide n (rise e t) = _
  rw [rise_spec,rise_spec]
  split <;> rfl

theorem move_jump (n : ℕ) (h : Shared a b) :
    (clock χ M).move n (jump a b) = jump (slide n a) (slide n b) := by
  obtain ⟨u,e,f⟩ := h
  rw [via_top e f,via_top (slide_mono n e) (slide_mono n f),roof,roof,Wheel.move,
    push_mul _ (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl),push_inv]
  exact congrArg₂ (· * ·) (move_rise n e) (congrArg Inv.inv (move_rise n f))

end Room

end
end Circuit
end OrientedLatticeShift

/-! The periodic vertices and their canonical edges. Word position increases
under every positive generator. A shift of the phase rotates words to the right. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Room

abbrev Word := Fin 9 → Fin 8
abbrev Slots := Fin 9 → Set (Fin 8)

def pos9 (t : ℤ) : Fin 9 := ⟨residue 9 (-t),residue_lt (by decide) _⟩

theorem pos9_eq {s t : ℤ} (e : s ≡ t [ZMOD 9]) : pos9 s = pos9 t := by
  apply Fin.ext
  exact congrArg Int.toNat e.neg

theorem pos9_more (t : ℤ) {u : ℤ} {a : Fin 9} (e : -u ≡ (a.val : ℤ) [ZMOD 9]) :
    pos9 (t+u) = pos9 t + a := by
  apply Fin.ext
  have h : residue 9 (-u) = a.val := by
    have l := congrArg Int.toNat e
    change (-u % 9).toNat = ((a.val : ℤ) % 9).toNat at l
    change (-u % 9).toNat = _
    omega
  change residue 9 (-(t+u)) = (residue 9 (-t) + a.val) % 9
  rw [← h,residue_add (by decide),neg_add]

theorem pos9_rot (t : ℤ) : pos9 (t+1) = pos9 t + 8 := pos9_more t (by decide)

def rot (a : Word) : Word := fun k => a (k+8)

def Cross (a b : Word) := ∀ k, T8 (a k) (b (k+1))
abbrev Valid (a : Word) := Cross a a

structure Fits (a b : Word) : Prop where
  left : Valid a
  right : Valid b
  forw : Cross a b
  back : Cross b a

theorem Fits.swap {a b : Word} (e : Fits a b) : Fits b a :=
  ⟨e.right,e.left,e.back,e.forw⟩

theorem Cross.rotated {a b : Word} (e : Cross a b) : Cross (rot a) (rot b) := by
  intro k
  unfold rot
  rw [add_right_comm k 1 8]
  exact e _

theorem Fits.rotated {a b : Word} (e : Fits a b) : Fits (rot a) (rot b) :=
  ⟨e.left.rotated,e.right.rotated,e.forw.rotated,e.back.rotated⟩

def Clear (S : Slots) := ∀ k a b, a ∈ S k → b ∈ S (k+1) → T8 a b

variable {d : ℕ} (D : Dial d) {a b c : Word}

abbrev Space := Room D.χ D.M
abbrev turn := clock D.χ D.M

theorem pos9_period (t : ℤ) : pos9 (t+D.M) = pos9 t := by
  apply pos9_eq
  have h : (9:ℤ) ∣ D.M := by exact_mod_cast D.nine
  simpa only [add_zero] using (Int.ModEq.refl t).add (Int.modEq_zero_iff_dvd.mpr h)

theorem pos9_step (t : ℤ) (i : Fin d) : pos9 (t+D.χ (basis i)) = pos9 t + 1 := by
  apply pos9_more
  exact (D.layer i).neg.trans (by decide)

def envelope (S : Slots) (e : Clear S) (n : ∀ k, (S k).Nonempty) : D.Space where
  opts t := S (pos9 t)
  per t := by rw [D.pos9_period]
  possible := by
    choose f hf using n
    refine ⟨fun t => f (pos9 t),fun t => hf _,?_⟩
    intro t i
    simp only [D.pos9_step]
    exact e _ _ _ (hf _) (hf _)
  safe := safe_clear (by
    intro t i a b ha hb
    rw [D.pos9_step] at hb
    exact e _ _ _ ha hb)

def point {a : Word} (h : Valid a) : D.Space where
  opts t := {a (pos9 t)}
  per t := by rw [D.pos9_period]
  possible := ⟨fun t => a (pos9 t),fun _ => rfl,fun t i => by
    simp only [D.pos9_step]; exact h _⟩
  safe := safe_clear (by
    intro t i u v hu hv
    rw [D.pos9_step] at hv
    rw [show u = _ from hu,show v = _ from hv]
    exact h _)

def basic : Word := ![0,1,2,0,1,2,0,1,2]

theorem basic_ok : Valid basic := by unfold Valid Cross T8; decide

open Classical in
def vertex (a : Word) : D.Space := if h : Valid a then D.point h else D.point basic_ok

theorem on_word (h : Valid a) (t : ℤ) : (D.vertex a).opts t = {a (pos9 t)} := by
  rw [vertex,dif_pos h]
  rfl

theorem subsumed (h : Valid a) {u : D.Space} (e : ∀ t, a (pos9 t) ∈ u.opts t) :
    D.vertex a ≤ u := by
  intro t
  rw [D.on_word h]
  exact Set.singleton_subset_iff.mpr (e t)

theorem rotate_vertex (h : Valid a) : slide 1 (D.vertex a) = D.vertex (rot a) := by
  apply Room.ext; intro t
  change (D.vertex a).opts (t+↑(1:ℕ)) = _
  rw [D.on_word h,D.on_word h.rotated,Nat.cast_one,pos9_rot]
  rfl

theorem common (p : Fits a b) (q : Fits b c) (r : Fits a c) :
    ∃ u : D.Space, D.vertex a ≤ u ∧ D.vertex b ≤ u ∧ D.vertex c ≤ u := by
  let S : Slots := fun k => {a k,b k,c k}
  have e : Clear S := by
    intro k x y hx hy
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · exact p.left _
    · exact p.forw _
    · exact r.forw _
    · exact p.back _
    · exact p.right _
    · exact q.forw _
    · exact r.back _
    · exact q.back _
    · exact r.right _
  let u := D.envelope S e (fun k => ⟨_,Or.inl rfl⟩)
  exact ⟨u,D.subsumed p.left (fun t => Or.inl rfl),
    D.subsumed p.right (fun t => Or.inr (Or.inl rfl)),
    D.subsumed q.right (fun t => Or.inr (Or.inr rfl))⟩

def edge (a b : Word) := jump (D.vertex a) (D.vertex b)

theorem shared (p : Fits a b) : Shared (D.vertex a) (D.vertex b) := by
  obtain ⟨u,h,k,_⟩ := D.common p p.swap ⟨p.left,p.left,p.left,p.left⟩
  exact ⟨u,h,k⟩

theorem edge_src (p : Fits a b) : (D.edge a b).src = D.vertex a := (jumps (D.shared p)).1

theorem edge_dst (p : Fits a b) : (D.edge a b).dst = D.vertex b := (jumps (D.shared p)).2

theorem edge_rev (p : Fits a b) : D.edge b a = (D.edge a b)⁻¹ := Room.flip (D.shared p)

theorem edge_rot (p : Fits a b) : D.turn.move 1 (D.edge a b) = D.edge (rot a) (rot b) := by
  rw [edge,edge,turn,move_jump 1 (D.shared p),D.rotate_vertex p.left,D.rotate_vertex p.right]

theorem triangle (p : Fits a b) (q : Fits b c) (r : Fits a c) :
    D.edge a b * D.edge b c = D.edge a c := by
  obtain ⟨_,e,f,g⟩ := D.common p q r
  exact Room.along e f g

end Dial

end
end Circuit
end OrientedLatticeShift

/-! A panel allows three lower and three upper choices, with only unequal
indices required across the specified gap. Its filling is parametrized by
three real numbers. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Grid Set Relation Filter
open scoped Topology

def Admits (cut : Fin 9) (f : Fin 9 → Fin 3 → Fin 8) :=
  ∀ k i j, (k ≠ cut ∨ i ≠ j) → T8 (f k i) (f (k+1) j)

structure Panel where
  cut : Fin 9
  f : Fin 9 → Fin 3 → Fin 8
  ok : Admits cut f

namespace Panel

variable {d : ℕ} (P : Panel) (D : Dial d)

def word (i j : Fin 3) : Word := fun k => P.f k (if k = P.cut then i else j)

theorem next : P.cut + 1 ≠ P.cut := by
  have : ∀ k : Fin 9, k + 1 ≠ k := by decide
  exact this _

theorem valid {i j : Fin 3} (h : i ≠ j) : Valid (P.word i j) := by
  intro k
  apply P.ok
  by_cases e : k = P.cut
  · subst k
    right
    simpa [P.next] using h
  exact Or.inl e

def opts (z : Scores) (t : ℤ) : Set (Fin 8) :=
  {b | ∃ a, b = P.f (pos9 t) a ∧
    (if pos9 t = P.cut then Low (D.score t z) a else High (D.score t z) a)}

def pick (z : Scores) (t : ℤ) : Fin 8 :=
  P.f (pos9 t) (if pos9 t = P.cut then low (D.score t z) else high (D.score t z))

theorem legal (z : Scores) : Follows D.χ (P.opts D z) (P.pick D z) := by
  constructor
  · intro t
    refine ⟨_,rfl,?_⟩
    split
    · exact picked_low _
    exact picked_high _
  intro t i
  unfold pick
  rw [D.pos9_step]
  apply P.ok
  by_cases e : pos9 t = P.cut
  · right
    rw [e,if_pos rfl,if_neg P.next]
    exact D.distinct i t z
  exact Or.inl e

theorem danger {z : Scores} {t : ℤ} {u v : Lattice d}
    (h : Trouble D.χ (P.opts D z) t u v) : D.Link t z u v := by
  obtain ⟨⟨i,rfl⟩,a,⟨r,rfl,hr⟩,b,⟨s,rfl,hs⟩,hn⟩ := h
  rw [map_add,← add_assoc,D.pos9_step] at hn hs
  have e : pos9 (t+D.χ u) = P.cut := by
    by_contra k
    exact hn (P.ok _ _ _ (Or.inl k))
  have f : r = s := by
    by_contra k
    exact hn (P.ok _ _ _ (Or.inr k))
  subst s
  rw [if_pos e] at hr
  rw [e,if_neg P.next] at hs
  obtain ⟨_,l,k⟩ := D.ties i (t+D.χ u) z hr hs
  refine ⟨_,D.key_step t u i,l,?_⟩
  rw [value,map_add,← add_assoc]
  exact k

def fill (z : Scores) : D.Space where
  opts := P.opts D z
  per t := by
    have e : D.score (t+D.M) z = D.score t z := by
      funext a; rw [score,score,count_per]
    unfold opts
    rw [D.pos9_period,e]
  possible := ⟨_,P.legal D z⟩
  safe := by
    intro t u v e
    apply diameter (D := D) (z := z) (t := t)
    exact ReflTransGen.mono (fun _ _ h =>
      h.elim (P.danger D) (fun k => (P.danger D k).symm)) _ _ e

theorem close_scores (D : Dial d) (z : Scores) (t : ℤ) : ∀ᶠ y in 𝓝 z,
    ∀ a b, D.score t y a ≤ D.score t y b → D.score t z a ≤ D.score t z b := by
  have o (a) : Continuous fun y => D.score t y a :=
    (continuous_apply a).sub continuous_const
  refine eventually_all.mpr (fun a => eventually_all.mpr (fun b => ?_))
  by_cases h : D.score t z a ≤ D.score t z b
  · exact Eventually.of_forall (fun _ _ => h)
  filter_upwards [(isOpen_lt (o b) (o a)).mem_nhds (lt_of_not_ge h)] with y hy
  exact fun e => (not_le_of_gt hy e).elim

theorem close_opts (z : Scores) (t : ℤ) : ∀ᶠ y in 𝓝 z,
    (P.fill D y).opts t ⊆ (P.fill D z).opts t := by
  filter_upwards [close_scores D z t] with y h
  rintro a ⟨b,e,k⟩
  refine ⟨b,e,?_⟩
  split_ifs at k ⊢
  · exact fun i => h _ _ (k i)
  exact fun i => h _ _ (k i)

theorem continuous : Continuous (P.fill D) := by
  apply Room.cont
  intro z
  have r : ∀ᶠ y in 𝓝 z, ∀ i : Fin D.M,
      (P.fill D y).opts (0 + i.val) ⊆ (P.fill D z).opts (0 + i.val) :=
    eventually_all.mpr (fun _ => P.close_opts D z _)
  filter_upwards [r] with y h
  intro t
  have e := h ⟨residue D.M t,residue_lt D.pos t⟩
  rw [Room.congr_phase _ (dvd_refl _) D.pos,Room.congr_phase _ (dvd_refl _) D.pos,zero_add] at e
  exact e

def disk : C(Scores,D.Space) := ⟨P.fill D,P.continuous D⟩

end Panel
end Dial

end
end Circuit
end OrientedLatticeShift

/-! Six distinguished points in score space. On a side of the hexagon a
single strict separation of the indices holds along the whole segment. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Set

variable {d : ℕ} (D : Dial d)

theorem gap_exists : ∃ r : ℝ, 0 < r ∧ ∀ t a b, (D.count t a : ℝ) - D.count t b < r := by
  let f (i : Fin D.M × Fin 3 × Fin 3) :=
    (D.count i.1.val i.2.1 : ℝ) - D.count i.1.val i.2.2
  obtain ⟨u,h⟩ := (finite_range f).bddAbove
  refine ⟨max u 0 + 1,by linarith [le_max_right u (0:ℝ)],?_⟩
  intro t a b
  have e (k) : D.count (residue D.M t) k = D.count t k := by
    have p : Function.Periodic (fun n => D.count n k) (D.M : ℤ) :=
      fun s => D.count_per s k
    have q := p.int_mul (t/D.M) (t % D.M)
    rw [Int.cast_id,mul_comm (t / D.M),Int.emod_add_mul_ediv] at q
    rw [residue_val D.pos]
    exact q.symm
  have r : (D.count (residue D.M t) a : ℝ) - D.count (residue D.M t) b ≤ u :=
    h ⟨(⟨_,residue_lt D.pos t⟩,a,b),rfl⟩
  rw [e,e] at r
  linarith [le_max_left u (0:ℝ)]

def gap := D.gap_exists.choose

theorem large (t : ℤ) (a b : Fin 3) : (D.count t a : ℝ) - D.count t b < D.gap :=
  D.gap_exists.choose_spec.2 t a b

def corner (i j : Fin 3) : Scores :=
  fun a => if a = i then -D.gap else if a = j then D.gap else 0

def Split (S : Set (Fin 3)) (z : Scores) :=
  ∀ t a b, a ∈ S → b ∉ S → D.score t z a < D.score t z b

theorem divide_left (i j : Fin 3) : D.Split {i} (D.corner i j) := by
  rintro t a b ha hb
  have n : 0 < D.gap := D.gap_exists.choose_spec.1
  rw [mem_singleton_iff] at ha
  subst a
  change b ≠ i at hb
  rw [score,score,corner,corner,if_pos rfl,if_neg hb]
  split <;> linarith [D.large t b i]

theorem divide_right {i j : Fin 3} (h : i ≠ j) : D.Split {j}ᶜ (D.corner i j) := by
  intro t a b ha hb
  have n : 0 < D.gap := D.gap_exists.choose_spec.1
  have e : b = j := by simpa using hb
  subst b
  change a ≠ j at ha
  rw [score,score,corner,corner,if_neg h.symm,if_pos rfl,if_neg ha]
  split <;> linarith [D.large t j a]

variable {D} {S : Set (Fin 3)} {y z : Scores} {t : ℤ} {i j : Fin 3}

theorem Split.lower (h : D.Split S z) (e : Low (D.score t z) i) (p : j ∈ S) : i ∈ S := by
  by_contra hn
  exact (not_lt_of_ge (e j)) (h t j i p hn)

theorem Split.upper (h : D.Split S z) (e : High (D.score t z) i) (p : j ∉ S) : i ∉ S :=
  fun hi => (not_lt_of_ge (e j)) (h t i j hi p)

theorem Split.segment (h : D.Split S y) (k : D.Split S z) (s : I) :
    D.Split S (Path.segment y z s) := by
  by_cases q : s = 0
  · rw [q,Path.source]; exact h
  intro t a b p r
  have u := mul_le_mul_of_nonneg_left (h t a b p r).le (sub_nonneg.mpr s.property.2)
  have v := mul_lt_mul_of_pos_left (k t a b p r) (show 0 < s.val from
    lt_of_le_of_ne s.property.1 (fun e => q (Subtype.ext e.symm)))
  simp only [score,Path.segment_apply,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at u v ⊢
  linarith

end Dial

end
end Circuit
end OrientedLatticeShift

/-! The six sides of the filling are the canonical edges up to homotopy.
Each side stays below a common palette obtained by separating the indices. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg

open Set Room

theorem flat_triangle (x y z : Scores) :
    seg (Path.segment x y) * seg (Path.segment y z) = seg (Path.segment x z) := by
  rw [← seg_trans]
  let p := (Path.segment x y).trans (Path.segment y z)
  let q := Path.segment x z
  let H := ContinuousMap.Homotopy.affine p.toContinuousMap q.toContinuousMap
  apply across H.toContinuousMap p q (fun t => H.apply_zero t) (fun t => H.apply_one t)
  · intro t
    change Path.segment (p 0) (q 0) t = x
    simp
  intro t
  change Path.segment (p 1) (q 1) t = z
  simp

namespace Panel

variable {d : ℕ} (P : Panel) (D : Dial d) {i j k l : Fin 3} {S : Set (Fin 3)}

theorem top_corner (h : i ≠ j) : P.disk D (D.corner i j) = D.vertex (P.word i j) := by
  have p := D.divide_left i j
  have q := D.divide_right h
  have e (t) (a) (ha : a ∈ (P.disk D (D.corner i j)).opts t) : a = P.word i j (pos9 t) := by
    obtain ⟨b,rfl,hb⟩ := ha
    unfold word
    congr 1
    split_ifs at hb ⊢
    · exact p.lower hb (mem_singleton i)
    have u : b ∉ ({j}ᶜ : Set (Fin 3)) :=
      q.upper hb (show j ∉ ({j}ᶜ : Set (Fin 3)) by simp)
    simpa using u
  apply Room.ext
  intro t
  rw [D.on_word (P.valid h)]
  apply Subset.antisymm (fun a ha => e t a ha)
  apply singleton_subset_iff.mpr
  let A := P.disk D (D.corner i j)
  rw [← e t _ (A.allowed t)]
  exact A.allowed t

def slice (P : Panel) (S : Set (Fin 3)) : Slots :=
  fun r => {b | ∃ a, b = P.f r a ∧ (a ∈ S ↔ r = P.cut)}

theorem clear_slice (S : Set (Fin 3)) : Clear (P.slice S) := by
  rintro r _ _ ⟨a,rfl,e⟩ ⟨b,rfl,f⟩
  apply P.ok
  by_cases h : r = P.cut
  · subst r
    right
    rintro rfl
    exact P.next (f.mp (e.mpr rfl))
  exact Or.inl h

theorem side {y z : Scores} (p : D.Split S y) (q : D.Split S z)
    (u : i ∈ S) (v : j ∉ S) :
    push (P.disk D) (seg (Path.segment y z)) = jump (P.disk D y) (P.disk D z) := by
  have r (k) : ((P.slice S) k).Nonempty := by
    by_cases e : k = P.cut
    · exact ⟨_,i,rfl,iff_of_true u e⟩
    exact ⟨_,j,rfl,iff_of_false v e⟩
  let U := D.envelope _ (P.clear_slice S) r
  rw [← seg_map]
  apply Room.as_path (u := U)
  intro s t b hb
  obtain ⟨a,rfl,ha⟩ := hb
  refine ⟨a,rfl,?_⟩
  have f := p.segment q s
  split_ifs at ha with h
  · exact iff_of_true (f.lower ha u) h
  exact iff_of_false (f.upper ha v) h

def arm (i j : Fin 3) := push (P.disk D) (seg (Path.segment 0 (D.corner i j)))

theorem arm_dst (h : i ≠ j) : (P.arm D i j).dst = D.vertex (P.word i j) := P.top_corner D h

theorem swing (h : i ≠ j) (g : k ≠ l) (r : i = k ∨ j = l) :
    P.arm D i j * D.edge (P.word i j) (P.word k l) = P.arm D k l := by
  have e : push (P.disk D) (seg (Path.segment (D.corner i j) (D.corner k l))) =
      jump (P.disk D (D.corner i j)) (P.disk D (D.corner k l)) := by
    rcases r with rfl|rfl
    · exact P.side D (D.divide_left _ _) (D.divide_left _ _) (mem_singleton _) h.symm
    exact P.side D (D.divide_right h) (D.divide_right g)
      (show i ∈ ({j}ᶜ : Set (Fin 3)) from h) (show j ∉ ({j}ᶜ : Set (Fin 3)) by simp)
  rw [P.top_corner D h,P.top_corner D g] at e
  rw [arm,arm,edge,← e,← push_mul _ (by rfl),flat_triangle]

end Panel
end Dial

end
end Circuit
end OrientedLatticeShift

/-! Checking finite word data by kernel reduction. A code stores nine colors
in successive blocks of three bits, starting with the least significant block. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine
open Leg

open Dial

def digit (x i : ℕ) : ℕ := (x >>> (3*i)) % 8
def readWord (x : ℕ) : Word := fun i => ⟨digit x i.val,Nat.mod_lt _ (by decide)⟩

def all9 (f : Fin 9 → Bool) :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8

theorem every {f : Fin 9 → Bool} (h : all9 f) (i : Fin 9) : f i := by
  simp only [all9,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := h
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇
  exact h₈

def bit8 (x y : Fin 8) : Bool :=
  (8158859030891170890 >>> (8*x.val + y.val)) % 2 == 1

theorem yes8 : ∀ x y, bit8 x y → T8 x y := by unfold bit8 T8; decide

def packedCross (a b : ℕ) := all9 fun k => bit8 (readWord a k) (readWord b (k+1))
def pair (a b : ℕ) := packedCross a b && packedCross b a
def next (a b : ℕ) := packedCross b b && pair a b

variable {a b c e f g d : ℕ} {D : Dial d}

theorem two {p q : Bool} (h : p && q) : p = true ∧ q = true := by
  simpa only [Bool.and_eq_true] using h

theorem getCross (h : packedCross a b) : Cross (readWord a) (readWord b) :=
  fun k => yes8 _ _ (every h k)

theorem getPair (ha : Valid (readWord a)) (hb : Valid (readWord b)) (h : pair a b) :
    Fits (readWord a) (readWord b) :=
  ⟨ha,hb,getCross (two h).1,getCross (two h).2⟩

structure Track (D : Dial d) (a : ℕ) where
  leg : Leg D.Space
  valid : Valid (readWord a)
  dst : leg.dst = D.vertex (readWord a)

structure Fact (u : Track D a) (v : Track D b) : Prop where
  fits : Fits (readWord a) (readWord b)
  path : u.leg * D.edge (readWord a) (readWord b) = v.leg

variable {u : Track D a} {v : Track D b} {w : Track D c} {x : Track D e}

def root (D : Dial d) (a : ℕ) (h : packedCross a a) : Track D a :=
  ⟨stop _,getCross h,rfl⟩

def attach (u : Track D a) (b : ℕ) (h : next a b) : {v : Track D b // Fact u v} := by
  have k := two h
  have p := getPair u.valid (getCross k.1) k.2
  have e := u.dst.trans (D.edge_src p).symm
  exact ⟨⟨u.leg * D.edge _ _,p.right,(dst_mul e).trans (D.edge_dst p)⟩,p,rfl⟩

theorem Fact.meets (p : Fact u v) :
    u.leg.dst = (D.edge (readWord a) (readWord b)).src :=
  u.dst.trans (D.edge_src p.fits).symm

theorem Fact.rev (p : Fact u v) : Fact v u := by
  refine ⟨p.fits.swap,?_⟩
  rw [D.edge_rev p.fits,← p.path,cancel_right p.meets]

theorem Fact.tri (p : Fact u v) (q : Fact v w) (h : pair a c) : Fact u w := by
  have r := getPair u.valid w.valid h
  refine ⟨r,?_⟩
  rw [← D.triangle p.fits q.fits r,
    ← assoc p.meets ((D.edge_dst p.fits).trans (D.edge_src q.fits).symm),p.path,q.path]

theorem Fact.quad (p : Fact u v) (q : Fact v w) (r : Fact w x)
    (h : pair a c && pair a e) : Fact u x :=
  (p.tri q (two h).1).tri r (two h).2

end Nine

end
end Circuit
end OrientedLatticeShift

/-! Checking the six corners and carrying an equality across a hexagon. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine
open Leg

open Dial

abbrev Index := Fin 3 × Fin 3

def swap (r : Bool) (i j : Fin 3) : Index := if r then (j,i) else (i,j)

def Neighbor (x y : Index) :=
  x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ (x.1 = y.1 ∨ x.2 = y.2)

theorem around : ∀ r : Bool,
    Neighbor (swap r 0 1) (swap r 0 2) ∧
    Neighbor (swap r 0 2) (swap r 1 2) ∧
    Neighbor (swap r 1 2) (swap r 1 0) ∧
    Neighbor (swap r 1 0) (swap r 2 0) ∧
    Neighbor (swap r 2 0) (swap r 2 1) ∧
    Neighbor (swap r 0 1) (swap r 2 1) := by unfold Neighbor; decide

def test3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2

theorem all3 {f : Fin 3 → Bool} (h : test3 f) (i : Fin 3) : f i := by
  simp only [test3,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  exact h.2

def table (a n : ℕ) (k : Fin 9) (r : Fin 9) (i : Fin 3) : Fin 8 :=
  if r = k then ⟨digit n i.val,Nat.mod_lt _ (by decide)⟩
  else if r = k+1 then ⟨digit n (i.val+3),Nat.mod_lt _ (by decide)⟩ else readWord a r

def allow (k : Fin 9) (f : Fin 9 → Fin 3 → Fin 8) :=
  all9 fun u => test3 fun i => test3 fun j =>
    (u == k && i == j) || bit8 (f u i) (f (u+1) j)

theorem allow_sound {k : Fin 9} {f : Fin 9 → Fin 3 → Fin 8} (h : allow k f) : Admits k f := by
  intro u i j r
  have l := all3 (all3 (every h u) i) j
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at l
  exact yes8 _ _ (l.resolve_left (fun e => r.elim (fun a => a e.1) (fun a => a e.2)))

def matchWord (k : Fin 9) (f : Fin 9 → Fin 3 → Fin 8) (p : Index) (a : ℕ) :=
  all9 (fun r => f r (if r = k then p.1 else p.2) == readWord a r)

def hexTest (a b c e f g n : ℕ) (k : Fin 9) (r : Bool) :=
  let t := table a n k
  pair a g &&
  (allow k t &&
  (matchWord k t (swap r 0 1) a &&
  (matchWord k t (swap r 0 2) b &&
  (matchWord k t (swap r 1 2) c &&
  (matchWord k t (swap r 1 0) e &&
  (matchWord k t (swap r 2 0) f && matchWord k t (swap r 2 1) g))))))

variable {a b c e f g d : ℕ} {D : Dial d} {u : Track D a} {v : Track D b}
    {w : Track D c} {x : Track D e} {y : Track D f} {z : Track D g}

def Draws (P : Panel) (p : Index) (a : ℕ) := P.word p.1 p.2 = readWord a

theorem draws {k : Fin 9} {f : Fin 9 → Fin 3 → Fin 8} {p : Index}
    (h : allow k f) (e : matchWord k f p a) : Draws ⟨k,f,allow_sound h⟩ p a :=
  funext fun i => eq_of_beq (every e i)

def spoke (P : Panel) (D : Dial d) (p : Index) := P.arm D p.1 p.2

variable {P : Panel} {p q : Index}

theorem turn_spoke (D : Dial d) (m : Draws P p a) (n : Draws P q b) (s : Neighbor p q) :
    spoke P D p * D.edge (readWord a) (readWord b) = spoke P D q := by
  unfold Draws at m n
  rw [← m,← n]
  exact P.swing D s.1 s.2.1 s.2.2

theorem end_spoke (D : Dial d) (m : Draws P p a) (e : p.1 ≠ p.2) :
    (spoke P D p).dst = D.vertex (readWord a) := by
  unfold Draws at m
  rw [← m]
  exact P.arm_dst D e

def Carries (P : Panel) (l : Leg D.Space) (p : Index) (u : Track D a) :=
  l.dst = P.disk D 0 ∧ l * spoke P D p = u.leg

theorem begin_at (u : Track D a) (m : Draws P p a) (e : p.1 ≠ p.2) :
    ∃ l, Carries P l p u := by
  have h : u.leg.dst = ((spoke P D p)⁻¹).src := u.dst.trans (end_spoke D m e).symm
  refine ⟨u.leg * (spoke P D p)⁻¹,dst_mul h,?_⟩
  rw [assoc h (dst_inv _),inv_mul,stop_right (show u.leg.dst = (spoke P D p).dst from h)]

theorem advance {l : Leg D.Space} (r : Carries P l p u)
    (m : Draws P p a) (n : Draws P q b) (s : Neighbor p q) (f : Fits (readWord a) (readWord b)) :
    u.leg * D.edge (readWord a) (readWord b) = l * spoke P D q := by
  have h : l.dst = (spoke P D p).src := r.1
  rw [← r.2,assoc h ((end_spoke D m s.1).trans (D.edge_src f).symm),turn_spoke D m n s]

theorem Carries.step {l : Leg D.Space} (r : Carries P l p u)
    (m : Draws P p a) (n : Draws P q b) (s : Neighbor p q) (t : Fact u v) :
    Carries P l q v :=
  ⟨r.1,(advance r m n s t.fits).symm.trans t.path⟩

theorem Fact.hex (h₁ : Fact u v) (h₂ : Fact v w) (h₃ : Fact w x)
    (h₄ : Fact x y) (h₅ : Fact y z) (n : ℕ) (k : Fin 9) (r : Bool)
    (t : hexTest a b c e f g n k r) : Fact u z := by
  simp only [hexTest,Bool.and_eq_true] at t
  obtain ⟨ab,H,A,B,C,E,F,G⟩ := t
  have ma := draws H A
  have mb := draws H B
  have mc := draws H C
  have me := draws H E
  have mf := draws H F
  have mg := draws H G
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆⟩ := around r
  obtain ⟨l,ra⟩ := begin_at u ma r₁.1
  have rb := ra.step ma mb r₁ h₁
  have rc := rb.step mb mc r₂ h₂
  have re := rc.step mc me r₃ h₃
  have rf := re.step me mf r₄ h₄
  have rg := rf.step mf mg r₅ h₅
  have ok := getPair u.valid z.valid ab
  exact ⟨ok,(advance ra ma mg r₆ ok).trans rg.2⟩

end Nine

end
end Circuit
end OrientedLatticeShift

/-! Following the path and its two rotates in parallel. A closed walk of
length three gives the required closed walk at every multiple of three. -/

open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine
open Leg

open Dial

variable {d a b c e f g i j k : ℕ} {D : Dial d}

def aligns (a b : ℕ) := all9 fun r => rot (readWord a) r == readWord b r

theorem rotation (h : aligns a b) : rot (readWord a) = readWord b :=
  funext fun i => eq_of_beq (every h i)

variable {u : Track D a} {v : Track D b} {w : Track D c}
  {x : Track D e} {y : Track D f} {z : Track D g}
  {x' : Track D i} {y' : Track D j} {z' : Track D k}

structure From (u : Track D a) (x : Track D e) (p : Leg D.Space) : Prop where
  src : p.src = D.vertex (readWord a)
  dst : p.dst = D.vertex (readWord e)
  eq : u.leg * p = x.leg

theorem From.refl (u : Track D a) : From u u (stop (D.vertex (readWord a))) :=
  ⟨rfl,rfl,stop_right u.dst⟩

variable {p q : Leg D.Space}

theorem From.add (h : From u x p) (l : From x x' q) : From u x' (p*q) := by
  have r := h.dst.trans l.src.symm
  refine ⟨(src_mul _ _).trans h.src,(dst_mul r).trans l.dst,?_⟩
  rw [← assoc (u.dst.trans h.src.symm) r,h.eq,l.eq]

theorem Fact.via (h : Fact x x') :
    From x x' (D.edge (readWord e) (readWord i)) :=
  ⟨D.edge_src h.fits,D.edge_dst h.fits,h.path⟩

theorem rotated_edge (l : aligns e f) (r : aligns i j) (h : Fact x x') :
    D.turn.move 1 (D.edge (readWord e) (readWord i)) = D.edge (readWord f) (readWord j) := by
  rw [D.edge_rot h.fits,rotation l,rotation r]

structure Trip (u : Track D a) (v : Track D b) (w : Track D c)
    (x : Track D e) (y : Track D f) (z : Track D g) : Prop where
  xy : aligns e f
  yz : aligns f g
  data : ∃ p, From u x p ∧ From v y (D.turn.move 1 p) ∧
    From w z (D.turn.move 1 (D.turn.move 1 p))

theorem beginTrip (u : Track D a) (v : Track D b) (w : Track D c)
    (h : aligns a b && aligns b c) : Trip u v w u v w := by
  obtain ⟨r,s⟩ := two h
  have l : D.turn.act 1 (D.vertex (readWord a)) = D.vertex (readWord b) :=
    (D.rotate_vertex u.valid).trans (congrArg D.vertex (rotation r))
  have k' : D.turn.act 1 (D.vertex (readWord b)) = D.vertex (readWord c) :=
    (D.rotate_vertex v.valid).trans (congrArg D.vertex (rotation s))
  refine ⟨r,s,_,From.refl u,?_,?_⟩
  · rw [Wheel.move_stop,l]; exact From.refl v
  rw [Wheel.move_stop,l,Wheel.move_stop,k']
  exact From.refl w

theorem Trip.more (t : Trip u v w x y z) (r : Fact x x') (s : Fact y y') (h : Fact z z')
    (l : aligns i j && aligns j k) : Trip u v w x' y' z' := by
  obtain ⟨p,p₀,p₁,p₂⟩ := t.data
  obtain ⟨m,n⟩ := two l
  have joint := p₀.dst.trans r.via.src.symm
  refine ⟨m,n,_,p₀.add r.via,?_,?_⟩
  · rw [Wheel.move_mul _ _ joint,rotated_edge t.xy m r]
    exact p₁.add s.via
  rw [Wheel.move_mul _ _ joint,rotated_edge t.xy m r,
    Wheel.move_mul _ _ (p₁.dst.trans s.via.src.symm),rotated_edge t.yz n s]
  exact p₂.add h.via

theorem multiple {X : Type} [TopologicalSpace X] {A : Wheel X} {x : X} {p : Leg X}
    {m n : ℕ} (h : A.Closes x p m) (e : m ∣ n) : A.Closes x p n := by
  obtain ⟨r,rfl⟩ := e
  refine ⟨h.toStep,?_⟩
  induction r with
  | zero => simp [Wheel.walk,h.src]
  | succ r ih =>
    rw [Nat.mul_succ,h.walk_add,h.loop,Wheel.move_stop,stop_right (h.walk_dst _),ih]

theorem finish (t : Trip u v w v w u) : ContinuousTo d T8 := by
  obtain ⟨p,r,s,h⟩ := t.data
  have b' : D.turn.act 1 (D.vertex (readWord a)) = D.vertex (readWord b) := by
    rw [← r.src,← Wheel.move_src,s.src]
  have st : D.turn.Step (D.vertex (readWord a)) p := ⟨r.src,r.dst.trans b'.symm⟩
  have cl : D.turn.Closes (D.vertex (readWord a)) p 3 := by
    refine ⟨st,?_⟩
    have f : From u u (D.turn.walk p 3) := by
      rw [Wheel.walk,Wheel.walk,st.walk_one,show (2:ℕ) = 1+1 from rfl,D.turn.move_add 1 1]
      exact (r.add s).add h
    apply Leg.cancel (u.dst.trans f.src.symm) (show u.leg.dst = (stop (D.vertex (readWord a))).src from u.dst)
    rw [f.eq,stop_right u.dst]
  have : NeZero D.M := ⟨D.pos.ne'⟩
  exact Survey.Atlas.transfer (multiple cl (dvd_trans (by decide : 3 ∣ 9) D.nine))

end Nine

end
end Circuit
end OrientedLatticeShift

/-! A certificate for a null loop of three rotated paths. Generated by
certificates/nine.py. Tracks are defined on a tree. Each later identity
uses a triangle, a square or a hexagon and previously proved identities. -/

namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine.Certificate

variable {d : ℕ} (D : Dial d)

def t0 := root D 37297294 rfl
def t1 := attach (t0 D) 37297310 rfl
def t2 := attach (t0 D) 37313678 rfl
def t3 := attach (t1 D).val 35724446 rfl
def t4 := attach (t1 D).val 45685918 rfl
def t5 := attach (t2 D).val 35740814 rfl
def t6 := attach (t2 D).val 37313710 rfl
def t7 := attach (t3 D).val 35721374 rfl
def t8 := attach (t4 D).val 45686238 rfl
def t9 := attach (t6 D).val 35740846 rfl
def t10 := attach (t8 D).val 12131806 rfl
def t11 := attach (t8 D).val 37297630 rfl
def t12 := attach (t8 D).val 43589086 rfl
def t13 := attach (t8 D).val 45702622 rfl
def t14 := attach (t11 D).val 35724766 rfl
def t15 := attach (t12 D).val 10034654 rfl
def t16 := attach (t12 D).val 43752926 rfl
def t17 := attach (t13 D).val 12148190 rfl
def t18 := attach (t14 D).val 35721694 rfl
def t19 := attach (t16 D).val 10198494 rfl
def t20 := attach (t16 D).val 37461470 rfl
def t21 := attach (t16 D).val 43752414 rfl
def t22 := attach (t17 D).val 12148185 rfl
def t23 := attach (t19 D).val 10198489 rfl
def t24 := attach (t20 D).val 35888606 rfl
def t25 := attach (t21 D).val 10197982 rfl
def t26 := attach (t21 D).val 37460958 rfl
def t27 := attach (t21 D).val 43490270 rfl
def t28 := attach (t22 D).val 12131801 rfl
def t29 := attach (t22 D).val 12148177 rfl
def t30 := attach (t23 D).val 10197977 rfl
def t31 := attach (t23 D).val 10198481 rfl
def t32 := attach (t26 D).val 35888094 rfl
def t33 := attach (t27 D).val 9935838 rfl
def t34 := attach (t27 D).val 37198814 rfl
def t35 := attach (t27 D).val 43494366 rfl
def t36 := attach (t28 D).val 10034649 rfl
def t37 := attach (t29 D).val 12131793 rfl
def t38 := attach (t30 D).val 9935833 rfl
def t39 := attach (t31 D).val 10197969 rfl
def t40 := attach (t32 D).val 35724254 rfl
def t41 := attach (t35 D).val 9939934 rfl
def t42 := attach (t35 D).val 37202910 rfl
def t43 := attach (t35 D).val 43461598 rfl
def t44 := attach (t37 D).val 10034641 rfl
def t45 := attach (t39 D).val 9935825 rfl
def t46 := attach (t41 D).val 9939929 rfl
def t47 := attach (t42 D).val 35892190 rfl
def t48 := attach (t42 D).val 37202398 rfl
def t49 := attach (t43 D).val 9907166 rfl
def t50 := attach (t43 D).val 37170142 rfl
def t51 := attach (t43 D).val 43461086 rfl
def t52 := attach (t46 D).val 9907161 rfl
def t53 := attach (t46 D).val 9939921 rfl
def t54 := attach (t48 D).val 35891678 rfl
def t55 := attach (t51 D).val 9906654 rfl
def t56 := attach (t51 D).val 37169630 rfl
def t57 := attach (t51 D).val 43460958 rfl
def t58 := attach (t52 D).val 9906649 rfl
def t59 := attach (t53 D).val 9907153 rfl
def t60 := attach (t54 D).val 35887582 rfl
def t61 := attach (t57 D).val 9906526 rfl
def t62 := attach (t57 D).val 37169502 rfl
def t63 := attach (t57 D).val 43493726 rfl
def t64 := attach (t59 D).val 9906641 rfl
def t65 := attach (t59 D).val 9907089 rfl
def t66 := attach (t60 D).val 35723742 rfl
def t67 := attach (t63 D).val 9939294 rfl
def t68 := attach (t63 D).val 37202270 rfl
def t69 := attach (t63 D).val 43755870 rfl
def t70 := attach (t65 D).val 9906577 rfl
def t71 := attach (t69 D).val 10201438 rfl
def t72 := attach (t69 D).val 45853022 rfl
def t73 := attach (t72 D).val 12298590 rfl
def t74 := attach (t72 D).val 37464414 rfl
def t75 := attach (t72 D).val 45853016 rfl
def t76 := attach (t74 D).val 35891550 rfl
def t77 := attach (t75 D).val 37464408 rfl
def t78 := attach (t75 D).val 79407448 rfl
def t79 := attach (t76 D).val 35887454 rfl
def t80 := attach (t77 D).val 35891544 rfl
def t81 := attach (t78 D).val 79407472 rfl
def t82 := attach (t79 D).val 35723614 rfl
def t83 := attach (t80 D).val 35887448 rfl
def t84 := attach (t81 D).val 45853040 rfl
def t85 := attach (t81 D).val 79407474 rfl
def t86 := attach (t82 D).val 35721566 rfl
def t87 := attach (t83 D).val 35723608 rfl
def t88 := attach (t84 D).val 37464432 rfl
def t89 := attach (t84 D).val 45853047 rfl
def t90 := attach (t85 D).val 29075826 rfl
def t91 := attach (t85 D).val 79407482 rfl
def t92 := attach (t87 D).val 35721560 rfl
def t93 := attach (t88 D).val 35891568 rfl
def t94 := attach (t89 D).val 29075831 rfl
def t95 := attach (t89 D).val 37464439 rfl
def t96 := attach (t89 D).val 43755895 rfl
def t97 := attach (t90 D).val 26978674 rfl
def t98 := attach (t91 D).val 29075834 rfl
def t99 := attach (t91 D).val 79407483 rfl
def t100 := attach (t93 D).val 37202288 rfl
def t101 := attach (t95 D).val 35891575 rfl
def t102 := attach (t96 D).val 26978679 rfl
def t103 := attach (t96 D).val 43493751 rfl
def t104 := attach (t97 D).val 26716530 rfl
def t105 := attach (t98 D).val 26978682 rfl
def t106 := attach (t99 D).val 12298619 rfl
def t107 := attach (t99 D).val 29075835 rfl
def t108 := attach (t99 D).val 79407481 rfl
def t109 := attach (t100 D).val 36940144 rfl
def t110 := attach (t100 D).val 37169520 rfl
def t111 := attach (t100 D).val 37198192 rfl
def t112 := attach (t103 D).val 26716535 rfl
def t113 := attach (t103 D).val 37202295 rfl
def t114 := attach (t103 D).val 43460983 rfl
def t115 := attach (t104 D).val 26683762 rfl
def t116 := attach (t105 D).val 26716538 rfl
def t117 := attach (t107 D).val 26978683 rfl
def t118 := attach (t108 D).val 12298617 rfl
def t119 := attach (t108 D).val 79407449 rfl
def t120 := attach (t109 D).val 36938608 rfl
def t121 := attach (t109 D).val 36940120 rfl
def t122 := attach (t110 D).val 37161328 rfl
def t123 := attach (t111 D).val 35887472 rfl
def t124 := attach (t111 D).val 37067120 rfl
def t125 := attach (t111 D).val 37196144 rfl
def t126 := attach (t113 D).val 37200759 rfl
def t127 := attach (t114 D).val 26683767 rfl
def t128 := attach (t114 D).val 37169527 rfl
def t129 := attach (t114 D).val 43459447 rfl
def t130 := attach (t116 D).val 26683770 rfl
def t131 := attach (t117 D).val 10201467 rfl
def t132 := attach (t117 D).val 26716539 rfl
def t133 := attach (t118 D).val 10201465 rfl
def t134 := attach (t119 D).val 12298585 rfl
def t135 := attach (t120 D).val 35890032 rfl
def t136 := attach (t120 D).val 36942704 rfl
def t137 := attach (t121 D).val 36940248 rfl
def t138 := attach (t122 D).val 36899184 rfl
def t139 := attach (t122 D).val 37063024 rfl
def t140 := attach (t122 D).val 37160304 rfl
def t141 := attach (t123 D).val 35723632 rfl
def t142 := attach (t125 D).val 35885424 rfl
def t143 := attach (t125 D).val 37065072 rfl
def t144 := attach (t125 D).val 37196151 rfl
def t145 := attach (t126 D).val 35890039 rfl
def t146 := attach (t126 D).val 36938615 rfl
def t147 := attach (t129 D).val 60236663 rfl
def t148 := attach (t132 D).val 9939323 rfl
def t149 := attach (t132 D).val 26683771 rfl
def t150 := attach (t133 D).val 9939321 rfl
def t151 := attach (t134 D).val 10201433 rfl
def t152 := attach (t136 D).val 35894128 rfl
def t153 := attach (t136 D).val 36877168 rfl
def t154 := attach (t137 D).val 35891672 rfl
def t155 := attach (t137 D).val 36940232 rfl
def t156 := attach (t140 D).val 37062000 rfl
def t157 := attach (t144 D).val 35885431 rfl
def t158 := attach (t144 D).val 37065079 rfl
def t159 := attach (t144 D).val 37196087 rfl
def t160 := attach (t146 D).val 36942711 rfl
def t161 := attach (t147 D).val 26682231 rfl
def t162 := attach (t147 D).val 53945207 rfl
def t163 := attach (t147 D).val 60236658 rfl
def t164 := attach (t149 D).val 9906555 rfl
def t165 := attach (t149 D).val 26683835 rfl
def t166 := attach (t150 D).val 9906553 rfl
def t167 := attach (t151 D).val 9939289 rfl
def t168 := attach (t152 D).val 35730288 rfl
def t169 := attach (t152 D).val 35895664 rfl
def t170 := attach (t153 D).val 35828592 rfl
def t171 := attach (t154 D).val 35887576 rfl
def t172 := attach (t155 D).val 35891656 rfl
def t173 := attach (t155 D).val 120826312 rfl
def t174 := attach (t159 D).val 35885367 rfl
def t175 := attach (t159 D).val 37065015 rfl
def t176 := attach (t159 D).val 37196079 rfl
def t177 := attach (t160 D).val 35894135 rfl
def t178 := attach (t160 D).val 36877175 rfl
def t179 := attach (t162 D).val 37167991 rfl
def t180 := attach (t162 D).val 53683063 rfl
def t181 := attach (t163 D).val 26682226 rfl
def t182 := attach (t163 D).val 53945202 rfl
def t183 := attach (t163 D).val 60236666 rfl
def t184 := attach (t165 D).val 9906619 rfl
def t185 := attach (t165 D).val 26684347 rfl
def t186 := attach (t167 D).val 9906521 rfl
def t187 := attach (t169 D).val 35731824 rfl
def t188 := attach (t171 D).val 35723736 rfl
def t189 := attach (t173 D).val 120830408 rfl
def t190 := attach (t174 D).val 35721527 rfl
def t191 := attach (t176 D).val 35885359 rfl
def t192 := attach (t176 D).val 37065007 rfl
def t193 := attach (t176 D).val 37195951 rfl
def t194 := attach (t177 D).val 35730295 rfl
def t195 := attach (t177 D).val 35895671 rfl
def t196 := attach (t178 D).val 35828599 rfl
def t197 := attach (t180 D).val 36905847 rfl
def t198 := attach (t182 D).val 53683058 rfl
def t199 := attach (t183 D).val 26682234 rfl
def t200 := attach (t183 D).val 53945210 rfl
def t201 := attach (t183 D).val 60236730 rfl
def t202 := attach (t185 D).val 9907131 rfl
def t203 := attach (t185 D).val 18295739 rfl
def t204 := attach (t185 D).val 26684346 rfl
def t205 := attach (t188 D).val 35721688 rfl
def t206 := attach (t189 D).val 36944328 rfl
def t207 := attach (t189 D).val 120831432 rfl
def t208 := attach (t191 D).val 35721519 rfl
def t209 := attach (t193 D).val 35885231 rfl
def t210 := attach (t193 D).val 37064879 rfl
def t211 := attach (t193 D).val 37195943 rfl
def t212 := attach (t195 D).val 35731831 rfl
def t213 := attach (t195 D).val 35887479 rfl
def t214 := attach (t200 D).val 53683066 rfl
def t215 := attach (t201 D).val 26682298 rfl
def t216 := attach (t201 D).val 51848122 rfl
def t217 := attach (t201 D).val 53945274 rfl
def t218 := attach (t202 D).val 9907129 rfl
def t219 := attach (t203 D).val 102181819 rfl
def t220 := attach (t204 D).val 18295738 rfl
def t221 := attach (t204 D).val 26683834 rfl
def t222 := attach (t205 D).val 35721368 rfl
def t223 := attach (t206 D).val 35895752 rfl
def t224 := attach (t207 D).val 36945352 rfl
def t225 := attach (t207 D).val 120765896 rfl
def t226 := attach (t207 D).val 120831437 rfl
def t227 := attach (t209 D).val 35721391 rfl
def t228 := attach (t211 D).val 35885223 rfl
def t229 := attach (t211 D).val 37064871 rfl
def t230 := attach (t211 D).val 37195942 rfl
def t231 := attach (t213 D).val 35723639 rfl
def t232 := attach (t216 D).val 18293690 rfl
def t233 := attach (t217 D).val 53683130 rfl
def t234 := attach (t218 D).val 5712825 rfl
def t235 := attach (t218 D).val 9906617 rfl
def t236 := attach (t219 D).val 106376123 rfl
def t237 := attach (t223 D).val 35731912 rfl
def t238 := attach (t223 D).val 35887560 rfl
def t239 := attach (t224 D).val 35896776 rfl
def t240 := attach (t225 D).val 36879816 rfl
def t241 := attach (t225 D).val 120765576 rfl
def t242 := attach (t226 D).val 120765901 rfl
def t243 := attach (t226 D).val 120830413 rfl
def t244 := attach (t226 D).val 120831445 rfl
def t245 := attach (t228 D).val 35721383 rfl
def t246 := attach (t230 D).val 35885222 rfl
def t247 := attach (t230 D).val 37064870 rfl
def t248 := attach (t230 D).val 37195918 rfl
def t249 := attach (t233 D).val 51585978 rfl
def t250 := attach (t233 D).val 53703610 rfl
def t251 := attach (t236 D).val 5712827 rfl
def t252 := attach (t236 D).val 106374075 rfl
def t253 := attach (t236 D).val 106376083 rfl
def t254 := attach (t238 D).val 35723720 rfl
def t255 := attach (t239 D).val 35732936 rfl
def t256 := attach (t240 D).val 35831240 rfl
def t257 := attach (t241 D).val 36879496 rfl
def t258 := attach (t241 D).val 119717000 rfl
def t259 := attach (t242 D).val 120765581 rfl
def t260 := attach (t243 D).val 120826317 rfl
def t261 := attach (t244 D).val 120765909 rfl
def t262 := attach (t244 D).val 120830421 rfl
def t263 := attach (t244 D).val 120830997 rfl
def t264 := attach (t246 D).val 35721382 rfl
def t265 := attach (t248 D).val 35885198 rfl
def t266 := attach (t248 D).val 37064846 rfl
def t267 := attach (t248 D).val 37195912 rfl
def t268 := attach (t249 D).val 18031546 rfl
def t269 := attach (t250 D).val 51606458 rfl
def t270 := attach (t250 D).val 53703546 rfl
def t271 := attach (t253 D).val 5712787 rfl
def t272 := attach (t253 D).val 106374035 rfl
def t273 := attach (t253 D).val 106376084 rfl
def t274 := attach (t258 D).val 35830920 rfl
def t275 := attach (t259 D).val 119717005 rfl
def t276 := attach (t259 D).val 120765605 rfl
def t277 := attach (t260 D).val 120793549 rfl
def t278 := attach (t262 D).val 120826325 rfl
def t279 := attach (t262 D).val 120830357 rfl
def t280 := attach (t263 D).val 120765461 rfl
def t281 := attach (t263 D).val 120828437 rfl
def t282 := attach (t265 D).val 35721358 rfl
def t283 := attach (t267 D).val 35885192 rfl
def t284 := attach (t267 D).val 37064840 rfl
def t285 := attach (t267 D).val 37198984 rfl
def t286 := attach (t269 D).val 18052026 rfl
def t287 := attach (t270 D).val 51606394 rfl
def t288 := attach (t270 D).val 53670778 rfl
def t289 := attach (t270 D).val 53703538 rfl
def t290 := attach (t272 D).val 105325459 rfl
def t291 := attach (t273 D).val 106374036 rfl
def t292 := attach (t273 D).val 106376081 rfl
def t293 := attach (t274 D).val 35732616 rfl
def t294 := attach (t276 D).val 119717029 rfl
def t295 := attach (t276 D).val 120765477 rfl
def t296 := attach (t278 D).val 120793557 rfl
def t297 := attach (t279 D).val 120826261 rfl
def t298 := attach (t279 D).val 120828821 rfl
def t299 := attach (t281 D).val 120762901 rfl
def t300 := attach (t281 D).val 120824341 rfl
def t301 := attach (t283 D).val 35721352 rfl
def t302 := attach (t285 D).val 35888264 rfl
def t303 := attach (t285 D).val 37067912 rfl
def t304 := attach (t285 D).val 37199304 rfl
def t305 := attach (t287 D).val 18051962 rfl
def t306 := attach (t288 D).val 51573626 rfl
def t307 := attach (t288 D).val 53671290 rfl
def t308 := attach (t289 D).val 53670770 rfl
def t309 := attach (t289 D).val 53703543 rfl
def t310 := attach (t291 D).val 105325460 rfl
def t311 := attach (t292 D).val 5712785 rfl
def t312 := attach (t292 D).val 106374033 rfl
def t313 := attach (t294 D).val 119717030 rfl
def t314 := attach (t295 D).val 119716901 rfl
def t315 := attach (t296 D).val 120793556 rfl
def t316 := attach (t297 D).val 120793493 rfl
def t317 := attach (t298 D).val 120824725 rfl
def t318 := attach (t300 D).val 120791573 rfl
def t319 := attach (t302 D).val 35724424 rfl
def t320 := attach (t304 D).val 35888584 rfl
def t321 := attach (t304 D).val 37068232 rfl
def t322 := attach (t304 D).val 37198792 rfl
def t323 := attach (t306 D).val 18019194 rfl
def t324 := attach (t307 D).val 51574138 rfl
def t325 := attach (t307 D).val 53667194 rfl
def t326 := attach (t307 D).val 53671282 rfl
def t327 := attach (t309 D).val 36926327 rfl
def t328 := attach (t309 D).val 53670775 rfl
def t329 := attach (t312 D).val 105325457 rfl
def t330 := attach (t313 D).val 35830950 rfl
def t331 := attach (t313 D).val 119716902 rfl
def t332 := attach (t313 D).val 119717006 rfl
def t333 := attach (t315 D).val 124987860 rfl
def t334 := attach (t316 D).val 120793477 rfl
def t335 := attach (t317 D).val 120791957 rfl
def t336 := attach (t320 D).val 35724744 rfl
def t337 := attach (t321 D).val 37080520 rfl
def t338 := attach (t322 D).val 35888072 rfl
def t339 := attach (t322 D).val 37067720 rfl
def t340 := attach (t322 D).val 37198536 rfl
def t341 := attach (t324 D).val 18019706 rfl
def t342 := attach (t325 D).val 51570042 rfl
def t343 := attach (t326 D).val 53667186 rfl
def t344 := attach (t326 D).val 53671287 rfl
def t345 := attach (t328 D).val 36893559 rfl
def t346 := attach (t330 D).val 35732646 rfl
def t347 := attach (t331 D).val 35830822 rfl
def t348 := attach (t332 D).val 35830926 rfl
def t349 := attach (t333 D).val 91433428 rfl
def t350 := attach (t333 D).val 124987796 rfl
def t351 := attach (t333 D).val 124987852 rfl
def t352 := attach (t336 D).val 35721672 rfl
def t353 := attach (t337 D).val 37080008 rfl
def t354 := attach (t337 D).val 37080200 rfl
def t355 := attach (t338 D).val 35724232 rfl
def t356 := attach (t340 D).val 35887816 rfl
def t357 := attach (t340 D).val 37067464 rfl
def t358 := attach (t340 D).val 37198576 rfl
def t359 := attach (t342 D).val 18015610 rfl
def t360 := attach (t343 D).val 51570034 rfl
def t361 := attach (t344 D).val 36894071 rfl
def t362 := attach (t344 D).val 53667191 rfl
def t363 := attach (t345 D).val 35844983 rfl
def t364 := attach (t346 D).val 35724454 rfl
def t365 := attach (t347 D).val 35732518 rfl
def t366 := attach (t348 D).val 35732622 rfl
def t367 := attach (t349 D).val 91433436 rfl
def t368 := attach (t350 D).val 91433364 rfl
def t369 := attach (t350 D).val 120793492 rfl
def t370 := attach (t350 D).val 124987780 rfl
def t371 := attach (t351 D).val 91433420 rfl
def t372 := attach (t351 D).val 120793548 rfl
def t373 := attach (t351 D).val 124987848 rfl
def t374 := attach (t354 D).val 37080712 rfl
def t375 := attach (t356 D).val 35723976 rfl
def t376 := attach (t358 D).val 37067504 rfl
def t377 := attach (t358 D).val 37202672 rfl
def t378 := attach (t360 D).val 18015602 rfl
def t379 := attach (t361 D).val 35845495 rfl
def t380 := attach (t362 D).val 36889975 rfl
def t381 := attach (t362 D).val 52618615 rfl
def t382 := attach (t365 D).val 35724326 rfl
def t383 := attach (t365 D).val 35732526 rfl
def t384 := attach (t366 D).val 35724430 rfl
def t385 := attach (t367 D).val 91433432 rfl
def t386 := attach (t367 D).val 91433433 rfl
def t387 := attach (t370 D).val 91433348 rfl
def t388 := attach (t370 D).val 120793476 rfl
def t389 := attach (t370 D).val 124987268 rfl
def t390 := attach (t373 D).val 41101768 rfl
def t391 := attach (t373 D).val 91433416 rfl
def t392 := attach (t373 D).val 120793544 rfl
def t393 := attach (t374 D).val 37088904 rfl
def t394 := attach (t377 D).val 36940528 rfl
def t395 := attach (t377 D).val 37169904 rfl
def t396 := attach (t381 D).val 35841399 rfl
def t397 := attach (t381 D).val 63104375 rfl
def t398 := attach (t383 D).val 35724334 rfl
def t399 := attach (t383 D).val 35732654 rfl
def t400 := attach (t385 D).val 41101784 rfl
def t401 := attach (t385 D).val 91433304 rfl
def t402 := attach (t386 D).val 91433305 rfl
def t403 := attach (t386 D).val 91433425 rfl
def t404 := attach (t389 D).val 91432836 rfl
def t405 := attach (t389 D).val 120792964 rfl
def t406 := attach (t389 D).val 124986948 rfl
def t407 := attach (t392 D).val 36907464 rfl
def t408 := attach (t393 D).val 37085320 rfl
def t409 := attach (t393 D).val 37088968 rfl
def t410 := attach (t394 D).val 41134832 rfl
def t411 := attach (t395 D).val 37161712 rfl
def t412 := attach (t396 D).val 35808631 rfl
def t413 := attach (t396 D).val 35840375 rfl
def t414 := attach (t396 D).val 35841335 rfl
def t415 := attach (t397 D).val 63628663 rfl
def t416 := attach (t399 D).val 35724462 rfl
def t417 := attach (t400 D).val 36907480 rfl
def t418 := attach (t401 D).val 41101656 rfl
def t419 := attach (t403 D).val 91433361 rfl
def t420 := attach (t406 D).val 91432516 rfl
def t421 := attach (t406 D).val 120792644 rfl
def t422 := attach (t406 D).val 125007428 rfl
def t423 := attach (t409 D).val 37064392 rfl
def t424 := attach (t409 D).val 37080776 rfl
def t425 := attach (t409 D).val 37089008 rfl
def t426 := attach (t410 D).val 41102064 rfl
def t427 := attach (t410 D).val 41659120 rfl
def t428 := attach (t411 D).val 37063408 rfl
def t429 := attach (t411 D).val 37160176 rfl
def t430 := attach (t413 D).val 35828087 rfl
def t431 := attach (t414 D).val 35840311 rfl
def t432 := attach (t414 D).val 35841327 rfl
def t433 := attach (t415 D).val 63628407 rfl
def t434 := attach (t418 D).val 36907352 rfl
def t435 := attach (t419 D).val 91433401 rfl
def t436 := attach (t422 D).val 91452996 rfl
def t437 := attach (t422 D).val 120813124 rfl
def t438 := attach (t422 D).val 125006916 rfl
def t439 := attach (t424 D).val 37079752 rfl
def t440 := attach (t425 D).val 37064432 rfl
def t441 := attach (t425 D).val 37086448 rfl
def t442 := attach (t425 D).val 37089015 rfl
def t443 := attach (t426 D).val 124988144 rfl
def t444 := attach (t427 D).val 37464816 rfl
def t445 := attach (t427 D).val 41429744 rfl
def t446 := attach (t429 D).val 37061872 rfl
def t447 := attach (t430 D).val 35729783 rfl
def t448 := attach (t431 D).val 35828023 rfl
def t449 := attach (t432 D).val 35840303 rfl
def t450 := attach (t433 D).val 63104119 rfl
def t451 := attach (t433 D).val 63628402 rfl
def t452 := attach (t435 D).val 91433337 rfl
def t453 := attach (t435 D).val 91433402 rfl
def t454 := attach (t436 D).val 91452994 rfl
def t455 := attach (t437 D).val 120813125 rfl
def t456 := attach (t438 D).val 91452484 rfl
def t457 := attach (t438 D).val 120812612 rfl
def t458 := attach (t438 D).val 125007044 rfl
def t459 := attach (t439 D).val 37063368 rfl
def t460 := attach (t442 D).val 37086455 rfl
def t461 := attach (t442 D).val 37088887 rfl
def t462 := attach (t442 D).val 37088999 rfl
def t463 := attach (t443 D).val 120793840 rfl
def t464 := attach (t443 D).val 122890992 rfl
def t465 := attach (t443 D).val 124201712 rfl
def t466 := attach (t444 D).val 35891952 rfl
def t467 := attach (t444 D).val 37460720 rfl
def t468 := attach (t445 D).val 37235440 rfl
def t469 := attach (t445 D).val 41437936 rfl
def t470 := attach (t447 D).val 35721591 rfl
def t471 := attach (t448 D).val 35729719 rfl
def t472 := attach (t449 D).val 35828015 rfl
def t473 := attach (t450 D).val 52618359 rfl
def t474 := attach (t451 D).val 30073970 rfl
def t475 := attach (t451 D).val 63104114 rfl
def t476 := attach (t451 D).val 63497330 rfl
def t477 := attach (t451 D).val 63628658 rfl
def t478 := attach (t453 D).val 91433338 rfl
def t479 := attach (t453 D).val 91433346 rfl
def t480 := attach (t454 D).val 91432514 rfl
def t481 := attach (t454 D).val 91452482 rfl
def t482 := attach (t454 D).val 91453314 rfl
def t483 := attach (t455 D).val 120780357 rfl
def t484 := attach (t455 D).val 120792645 rfl
def t485 := attach (t455 D).val 120812613 rfl
def t486 := attach (t455 D).val 120813157 rfl
def t487 := attach (t455 D).val 120813445 rfl
def t488 := attach (t458 D).val 91452612 rfl
def t489 := attach (t458 D).val 120812740 rfl
def t490 := attach (t458 D).val 125007052 rfl
def t491 := attach (t460 D).val 37086583 rfl
def t492 := attach (t461 D).val 37086327 rfl
def t493 := attach (t462 D).val 37088871 rfl
def t494 := attach (t462 D).val 37088935 rfl
def t495 := attach (t462 D).val 37088998 rfl
def t496 := attach (t463 D).val 36907760 rfl
def t497 := attach (t464 D).val 122628848 rfl
def t498 := attach (t464 D).val 122882800 rfl
def t499 := attach (t465 D).val 40315632 rfl
def t500 := attach (t465 D).val 122104560 rfl
def t501 := attach (t465 D).val 124005104 rfl
def t502 := attach (t467 D).val 35887856 rfl
def t503 := attach (t467 D).val 37296880 rfl
def t504 := attach (t469 D).val 37243632 rfl
def t505 := attach (t469 D).val 41438960 rfl
def t506 := attach (t472 D).val 35729711 rfl
def t507 := attach (t475 D).val 52618354 rfl
def t508 := attach (t476 D).val 29942898 rfl
def t509 := attach (t477 D).val 30074226 rfl
def t510 := attach (t477 D).val 51045746 rfl
def t511 := attach (t477 D).val 63104370 rfl
def t512 := attach (t478 D).val 91433330 rfl
def t513 := attach (t482 D).val 91432834 rfl
def t514 := attach (t482 D).val 91453370 rfl
def t515 := attach (t483 D).val 119731781 rfl
def t516 := attach (t485 D).val 120779845 rfl
def t517 := attach (t486 D).val 120780389 rfl
def t518 := attach (t486 D).val 120813093 rfl
def t519 := attach (t487 D).val 120792965 rfl
def t520 := attach (t487 D).val 120813461 rfl
def t521 := attach (t490 D).val 91452620 rfl
def t522 := attach (t490 D).val 120812748 rfl
def t523 := attach (t490 D).val 125007048 rfl
def t524 := attach (t491 D).val 37085559 rfl
def t525 := attach (t491 D).val 37086519 rfl
def t526 := attach (t491 D).val 37086576 rfl
def t527 := attach (t494 D).val 37085351 rfl
def t528 := attach (t494 D).val 37088943 rfl
def t529 := attach (t495 D).val 37088934 rfl
def t530 := attach (t495 D).val 37088974 rfl
def t531 := attach (t497 D).val 122432240 rfl
def t532 := attach (t498 D).val 120785648 rfl
def t533 := attach (t498 D).val 122620656 rfl
def t534 := attach (t498 D).val 122881264 rfl
def t535 := attach (t501 D).val 40119024 rfl
def t536 := attach (t501 D).val 121907952 rfl
def t537 := attach (t501 D).val 124013296 rfl
def t538 := attach (t503 D).val 35724016 rfl
def t539 := attach (t505 D).val 37244656 rfl
def t540 := attach (t505 D).val 41443056 rfl
def t541 := attach (t510 D).val 17491314 rfl
def t542 := attach (t511 D).val 52618610 rfl
def t543 := attach (t512 D).val 91433328 rfl
def t544 := attach (t514 D).val 91432890 rfl
def t545 := attach (t514 D).val 91452346 rfl
def t546 := attach (t514 D).val 91453242 rfl
def t547 := attach (t516 D).val 119731269 rfl
def t548 := attach (t517 D).val 119731813 rfl
def t549 := attach (t518 D).val 120780325 rfl
def t550 := attach (t520 D).val 120792981 rfl
def t551 := attach (t520 D).val 120813077 rfl
def t552 := attach (t522 D).val 120812749 rfl
def t553 := attach (t523 D).val 41120968 rfl
def t554 := attach (t523 D).val 91452616 rfl
def t555 := attach (t523 D).val 120812744 rfl
def t556 := attach (t525 D).val 37085495 rfl
def t557 := attach (t525 D).val 37086511 rfl
def t558 := attach (t526 D).val 37085552 rfl
def t559 := attach (t528 D).val 37085359 rfl
def t560 := attach (t528 D).val 37088879 rfl
def t561 := attach (t529 D).val 37085350 rfl
def t562 := attach (t530 D).val 37088910 rfl
def t563 := attach (t532 D).val 36899568 rfl
def t564 := attach (t533 D).val 122456816 rfl
def t565 := attach (t534 D).val 120784112 rfl
def t566 := attach (t534 D).val 122619120 rfl
def t567 := attach (t537 D).val 40127216 rfl
def t568 := attach (t537 D).val 121916144 rfl
def t569 := attach (t537 D).val 124014320 rfl
def t570 := attach (t540 D).val 37248752 rfl
def t571 := attach (t540 D).val 41508592 rfl
def t572 := attach (t543 D).val 41101680 rfl
def t573 := attach (t545 D).val 91431866 rfl
def t574 := attach (t545 D).val 91452282 rfl
def t575 := attach (t546 D).val 91452218 rfl
def t576 := attach (t546 D).val 91453234 rfl
def t577 := attach (t548 D).val 119731301 rfl
def t578 := attach (t548 D).val 119731814 rfl
def t579 := attach (t549 D).val 119731749 rfl
def t580 := attach (t549 D).val 120779301 rfl
def t581 := attach (t551 D).val 120780309 rfl
def t582 := attach (t551 D).val 120792597 rfl
def t583 := attach (t551 D).val 120812053 rfl
def t584 := attach (t552 D).val 120779981 rfl
def t585 := attach (t552 D).val 120812741 rfl
def t586 := attach (t554 D).val 91452656 rfl
def t587 := attach (t555 D).val 36926664 rfl
def t588 := attach (t555 D).val 120779976 rfl
def t589 := attach (t557 D).val 37085487 rfl
def t590 := attach (t560 D).val 37086319 rfl
def t591 := attach (t562 D).val 37085326 rfl
def t592 := attach (t565 D).val 36898032 rfl
def t593 := attach (t566 D).val 122455280 rfl
def t594 := attach (t569 D).val 40128240 rfl
def t595 := attach (t569 D).val 121917168 rfl
def t596 := attach (t569 D).val 124018416 rfl
def t597 := attach (t571 D).val 37314288 rfl
def t598 := attach (t571 D).val 39935728 rfl
def t599 := attach (t572 D).val 36907376 rfl
def t600 := attach (t574 D).val 91431802 rfl
def t601 := attach (t574 D).val 91452274 rfl
def t602 := attach (t576 D).val 91452210 rfl
def t603 := attach (t576 D).val 91453042 rfl
def t604 := attach (t576 D).val 91453232 rfl
def t605 := attach (t577 D).val 119727205 rfl
def t606 := attach (t578 D).val 35845734 rfl
def t607 := attach (t578 D).val 119731302 rfl
def t608 := attach (t578 D).val 119731750 rfl
def t609 := attach (t580 D).val 119730725 rfl
def t610 := attach (t580 D).val 120762917 rfl
def t611 := attach (t583 D).val 120779285 rfl
def t612 := attach (t584 D).val 119731405 rfl
def t613 := attach (t585 D).val 120779973 rfl
def t614 := attach (t586 D).val 41121008 rfl
def t615 := attach (t586 D).val 91452658 rfl
def t616 := attach (t588 D).val 36893896 rfl
def t617 := attach (t588 D).val 119731400 rfl
def t618 := attach (t596 D).val 40132336 rfl
def t619 := attach (t596 D).val 121921264 rfl
def t620 := attach (t596 D).val 124149488 rfl
def t621 := attach (t597 D).val 37310192 rfl
def t622 := attach (t598 D).val 35741424 rfl
def t623 := attach (t601 D).val 91431794 rfl
def t624 := attach (t601 D).val 91452272 rfl
def t625 := attach (t603 D).val 91452530 rfl
def t626 := attach (t604 D).val 41121584 rfl
def t627 := attach (t604 D).val 91452208 rfl
def t628 := attach (t604 D).val 91453040 rfl
def t629 := attach (t606 D).val 35845742 rfl
def t630 := attach (t607 D).val 35845222 rfl
def t631 := attach (t607 D).val 119727206 rfl
def t632 := attach (t608 D).val 35845670 rfl
def t633 := attach (t608 D).val 119730726 rfl
def t634 := attach (t610 D).val 119714341 rfl
def t635 := attach (t612 D).val 119727309 rfl
def t636 := attach (t612 D).val 119731429 rfl
def t637 := attach (t613 D).val 119731397 rfl
def t638 := attach (t614 D).val 36926704 rfl
def t639 := attach (t615 D).val 91452610 rfl
def t640 := attach (t617 D).val 35845320 rfl
def t641 := attach (t617 D).val 119727304 rfl
def t642 := attach (t620 D).val 40263408 rfl
def t643 := attach (t620 D).val 122052336 rfl
def t644 := attach (t620 D).val 124153584 rfl
def t645 := attach (t621 D).val 35737328 rfl
def t646 := attach (t621 D).val 37309168 rfl
def t647 := attach (t622 D).val 35741384 rfl
def t648 := attach (t624 D).val 41120624 rfl
def t649 := attach (t624 D).val 91431792 rfl
def t650 := attach (t626 D).val 36927280 rfl
def t651 := attach (t627 D).val 41120560 rfl
def t652 := attach (t628 D).val 41121392 rfl
def t653 := attach (t628 D).val 91452528 rfl
def t654 := attach (t629 D).val 35845230 rfl
def t655 := attach (t629 D).val 35845934 rfl
def t656 := attach (t631 D).val 35841126 rfl
def t657 := attach (t633 D).val 35844646 rfl
def t658 := attach (t633 D).val 119714342 rfl
def t659 := attach (t636 D).val 119727333 rfl
def t660 := attach (t638 D).val 36893936 rfl
def t661 := attach (t641 D).val 35841224 rfl
def t662 := attach (t642 D).val 40001264 rfl
def t663 := attach (t644 D).val 40267504 rfl
def t664 := attach (t644 D).val 122056432 rfl
def t665 := attach (t644 D).val 124151024 rfl
def t666 := attach (t646 D).val 35736304 rfl
def t667 := attach (t647 D).val 35737288 rfl
def t668 := attach (t647 D).val 35741320 rfl
def t669 := attach (t648 D).val 36926320 rfl
def t670 := attach (t649 D).val 41100144 rfl
def t671 := attach (t650 D).val 36894512 rfl
def t672 := attach (t651 D).val 36926256 rfl
def t673 := attach (t652 D).val 36927088 rfl
def t674 := attach (t653 D).val 41120880 rfl
def t675 := attach (t654 D).val 35841134 rfl
def t676 := attach (t655 D).val 35844910 rfl
def t677 := attach (t655 D).val 35845422 rfl
def t678 := attach (t655 D).val 35845678 rfl
def t679 := attach (t658 D).val 35828262 rfl
def t680 := attach (t659 D).val 119729893 rfl
def t681 := attach (t660 D).val 35845360 rfl
def t682 := attach (t662 D).val 35806960 rfl
def t683 := attach (t663 D).val 40005360 rfl
def t684 := attach (t665 D).val 40264944 rfl
def t685 := attach (t665 D).val 122053872 rfl
def t686 := attach (t665 D).val 124151152 rfl
def t687 := attach (t667 D).val 35736264 rfl
def t688 := attach (t668 D).val 35737224 rfl
def t689 := attach (t668 D).val 35740808 rfl
def t690 := attach (t669 D).val 36893552 rfl
def t691 := attach (t670 D).val 36905840 rfl
def t692 := attach (t671 D).val 35845936 rfl
def t693 := attach (t672 D).val 36893488 rfl
def t694 := attach (t673 D).val 36894320 rfl
def t695 := attach (t674 D).val 36926576 rfl
def t696 := attach (t676 D).val 35828526 rfl
def t697 := attach (t677 D).val 35841326 rfl
def t698 := attach (t678 D).val 35844654 rfl
def t699 := attach (t679 D).val 35729958 rfl
def t700 := attach (t680 D).val 119729765 rfl
def t701 := attach (t680 D).val 119729829 rfl
def t702 := attach (t680 D).val 119729869 rfl
def t703 := attach (t681 D).val 35841264 rfl
def t704 := attach (t683 D).val 35811056 rfl
def t705 := attach (t684 D).val 40002800 rfl
def t706 := attach (t686 D).val 40265072 rfl
def t707 := attach (t686 D).val 122054000 rfl
def t708 := attach (t686 D).val 124155248 rfl
def t709 := attach (t689 D).val 35736712 rfl
def t710 := attach (t690 D).val 35844976 rfl
def t711 := attach (t692 D).val 35845424 rfl
def t712 := attach (t693 D).val 35844912 rfl
def t713 := attach (t694 D).val 35845744 rfl
def t714 := attach (t695 D).val 36893808 rfl
def t715 := attach (t696 D).val 35730222 rfl
def t716 := attach (t697 D).val 35840302 rfl
def t717 := attach (t698 D).val 35828270 rfl
def t718 := attach (t701 D).val 119729830 rfl
def t719 := attach (t702 D).val 119729805 rfl
def t720 := attach (t702 D).val 119729864 rfl
def t721 := attach (t704 D).val 35811063 rfl
def t722 := attach (t705 D).val 35808496 rfl
def t723 := attach (t706 D).val 40002928 rfl
def t724 := attach (t708 D).val 40269168 rfl
def t725 := attach (t708 D).val 122058096 rfl
def t726 := attach (t708 D).val 124220784 rfl
def t727 := attach (t709 D).val 35737032 rfl
def t728 := attach (t714 D).val 35845232 rfl
def t729 := attach (t716 D).val 35828014 rfl
def t730 := attach (t717 D).val 35729966 rfl
def t731 := attach (t718 D).val 35843750 rfl
def t732 := attach (t718 D).val 119729766 rfl
def t733 := attach (t718 D).val 119729806 rfl
def t734 := attach (t720 D).val 35843784 rfl
def t735 := attach (t720 D).val 119729800 rfl
def t736 := attach (t721 D).val 35806967 rfl
def t737 := attach (t721 D).val 35808503 rfl
def t738 := attach (t721 D).val 35810935 rfl
def t739 := attach (t723 D).val 35808624 rfl
def t740 := attach (t724 D).val 40007024 rfl
def t741 := attach (t726 D).val 40334704 rfl
def t742 := attach (t726 D).val 122123632 rfl
def t743 := attach (t726 D).val 125007216 rfl
def t744 := attach (t727 D).val 35736520 rfl
def t745 := attach (t728 D).val 35841136 rfl
def t746 := attach (t729 D).val 35729710 rfl
def t747 := attach (t731 D).val 35840166 rfl
def t748 := attach (t731 D).val 35843758 rfl
def t749 := attach (t732 D).val 35843686 rfl
def t750 := attach (t733 D).val 35843726 rfl
def t751 := attach (t734 D).val 35843824 rfl
def t752 := attach (t735 D).val 35843720 rfl
def t753 := attach (t736 D).val 35741431 rfl
def t754 := attach (t738 D).val 35806839 rfl
def t755 := attach (t738 D).val 35810927 rfl
def t756 := attach (t740 D).val 35812720 rfl
def t757 := attach (t743 D).val 41121136 rfl
def t758 := attach (t743 D).val 120812912 rfl
def t759 := attach (t743 D).val 122910064 rfl
def t760 := attach (t747 D).val 35827878 rfl
def t761 := attach (t748 D).val 35840174 rfl
def t762 := attach (t748 D).val 35843694 rfl
def t763 := attach (t751 D).val 35843696 rfl
def t764 := attach (t751 D).val 35843831 rfl
def t765 := attach (t753 D).val 35741415 rfl
def t766 := attach (t754 D).val 35741303 rfl
def t767 := attach (t755 D).val 35806831 rfl
def t768 := attach (t757 D).val 41088368 rfl
def t769 := attach (t758 D).val 36926832 rfl
def t770 := attach (t759 D).val 122647920 rfl
def t771 := attach (t759 D).val 122881392 rfl
def t772 := attach (t760 D).val 35729574 rfl
def t773 := attach (t761 D).val 35827886 rfl
def t774 := attach (t764 D).val 35843703 rfl
def t775 := attach (t764 D).val 35843815 rfl
def t776 := attach (t765 D).val 35741287 rfl
def t777 := attach (t765 D).val 35741351 rfl
def t778 := attach (t765 D).val 35741414 rfl
def t779 := attach (t767 D).val 35741295 rfl
def t780 := attach (t767 D).val 35806895 rfl
def t781 := attach (t768 D).val 36894064 rfl
def t782 := attach (t768 D).val 40039792 rfl
def t783 := attach (t768 D).val 40301936 rfl
def t784 := attach (t770 D).val 122582384 rfl
def t785 := attach (t771 D).val 120784240 rfl
def t786 := attach (t771 D).val 122619248 rfl
def t787 := attach (t773 D).val 35729582 rfl
def t788 := attach (t774 D).val 35841143 rfl
def t789 := attach (t775 D).val 35843687 rfl
def t790 := attach (t775 D).val 35843751 rfl
def t791 := attach (t775 D).val 35843814 rfl
def t792 := attach (t777 D).val 35740839 rfl
def t793 := attach (t778 D).val 35741350 rfl
def t794 := attach (t778 D).val 35741390 rfl
def t795 := attach (t780 D).val 35741359 rfl
def t796 := attach (t780 D).val 35806383 rfl
def t797 := attach (t782 D).val 35845488 rfl
def t798 := attach (t784 D).val 122578288 rfl
def t799 := attach (t785 D).val 36898160 rfl
def t800 := attach (t786 D).val 122455408 rfl
def t801 := attach (t787 D).val 35721390 rfl
def t802 := attach (t788 D).val 35808375 rfl
def t803 := attach (t790 D).val 35840167 rfl
def t804 := attach (t790 D).val 35843759 rfl
def t805 := attach (t791 D).val 35843790 rfl
def t806 := attach (t792 D).val 35724455 rfl
def t807 := attach (t793 D).val 35740838 rfl
def t808 := attach (t794 D).val 35741326 rfl
def t809 := attach (t796 D).val 35740847 rfl
def t810 := attach (t796 D).val 35806382 rfl
def t811 := attach (t797 D).val 35841392 rfl
def t812 := attach (t798 D).val 122479984 rfl
def t813 := attach (t798 D).val 122578160 rfl
def t814 := attach (t803 D).val 35827879 rfl
def t815 := attach (t804 D).val 35840175 rfl
def t816 := attach (t804 D).val 35843695 rfl
def t817 := attach (t809 D).val 35724463 rfl
def t818 := attach (t811 D).val 35840368 rfl
def t819 := attach (t813 D).val 122479856 rfl
def t820 := attach (t813 D).val 122580720 rfl
def t821 := attach (t814 D).val 35729575 rfl
def t822 := attach (t815 D).val 35827887 rfl
def t823 := attach (t816 D).val 35841135 rfl
def t824 := attach (t818 D).val 35828080 rfl
def t825 := attach (t820 D).val 122482416 rfl
def t826 := attach (t820 D).val 122576624 rfl
def t827 := attach (t822 D).val 35729583 rfl
def t828 := attach (t824 D).val 35729776 rfl
def t829 := attach (t825 D).val 122457840 rfl
def t830 := attach (t826 D).val 122445552 rfl
def t831 := attach (t826 D).val 122478320 rfl
def t832 := attach (t828 D).val 35721584 rfl
def t833 := attach (t831 D).val 122474224 rfl
def t834 := attach (t833 D).val 122441456 rfl
def t835 := attach (t833 D).val 122473200 rfl
def t836 := attach (t835 D).val 122440432 rfl

theorem f0 : Fact (t533 D).val (t497 D).val :=
  Fact.quad (t533 D).property.rev (t498 D).property.rev (t497 D).property rfl
theorem f1 : Fact (t786 D).val (t770 D).val :=
  Fact.quad (t786 D).property.rev (t771 D).property.rev (t770 D).property rfl
theorem f2 : Fact (t566 D).val (t533 D).val :=
  Fact.quad (t566 D).property.rev (t534 D).property.rev (t533 D).property rfl
theorem f3 : Fact (t819 D).val (t825 D).val :=
  Fact.quad (t819 D).property.rev (t820 D).property (t825 D).property rfl
theorem f4 : Fact (t819 D).val (t812 D).val :=
  Fact.quad (t819 D).property.rev (t813 D).property.rev (t812 D).property rfl
theorem f5 : Fact (t831 D).val (t825 D).val :=
  Fact.quad (t831 D).property.rev (t826 D).property.rev (t825 D).property rfl
theorem f6 : Fact (t829 D).val (t831 D).val :=
  Fact.tri (t829 D).property.rev (f5 D).rev rfl
theorem f7 : Fact (t829 D).val (t833 D).val :=
  Fact.tri (f6 D) (t833 D).property rfl
theorem f8 : Fact (t830 D).val (t831 D).val :=
  Fact.tri (t830 D).property.rev (t831 D).property rfl
theorem f9 : Fact (t834 D).val (t830 D).val :=
  Fact.quad (t834 D).property.rev (t833 D).property.rev (f8 D).rev rfl
theorem f10 : Fact (t836 D).val (t834 D).val :=
  Fact.quad (t836 D).property.rev (t835 D).property.rev (t834 D).property rfl
theorem f11 : Fact (t742 D).val (t759 D).val :=
  Fact.quad (t742 D).property.rev (t743 D).property (t759 D).property rfl
theorem f12 : Fact (t742 D).val (t770 D).val :=
  Fact.tri (f11 D) (t770 D).property rfl
theorem f13 : Fact (t500 D).val (t464 D).val :=
  Fact.quad (t500 D).property.rev (t465 D).property.rev (t464 D).property rfl
theorem f14 : Fact (t500 D).val (t497 D).val :=
  Fact.tri (f13 D) (t497 D).property rfl
theorem f15 : Fact (t725 D).val (t742 D).val :=
  Fact.quad (t725 D).property.rev (t726 D).property (t742 D).property rfl
theorem f16 : Fact (t725 D).val (t784 D).val :=
  Fact.quad (f15 D) (f12 D) (t784 D).property rfl
theorem f17 : Fact (t707 D).val (t725 D).val :=
  Fact.quad (t707 D).property.rev (t708 D).property (t725 D).property rfl
theorem f18 : Fact (t707 D).val (t798 D).val :=
  Fact.quad (f17 D) (f16 D) (t798 D).property rfl
theorem f19 : Fact (t685 D).val (t707 D).val :=
  Fact.quad (t685 D).property.rev (t686 D).property (t707 D).property rfl
theorem f20 : Fact (t685 D).val (t813 D).val :=
  Fact.quad (f19 D) (f18 D) (t813 D).property rfl
theorem f21 : Fact (t685 D).val (t664 D).val :=
  Fact.quad (t685 D).property.rev (t665 D).property.rev (t664 D).property rfl
theorem f22 : Fact (t664 D).val (t820 D).val :=
  Fact.quad (f21 D).rev (f20 D) (t820 D).property rfl
theorem f23 : Fact (t643 D).val (t664 D).val :=
  Fact.quad (t643 D).property.rev (t644 D).property (t664 D).property rfl
theorem f24 : Fact (t643 D).val (t826 D).val :=
  Fact.quad (f23 D) (f22 D) (t826 D).property rfl
theorem f25 : Fact (t619 D).val (t643 D).val :=
  Fact.quad (t619 D).property.rev (t620 D).property (t643 D).property rfl
theorem f26 : Fact (t619 D).val (t830 D).val :=
  Fact.quad (f25 D) (f24 D) (t830 D).property rfl
theorem f27 : Fact (t595 D).val (t619 D).val :=
  Fact.quad (t595 D).property.rev (t596 D).property (t619 D).property rfl
theorem f28 : Fact (t595 D).val (t834 D).val :=
  Fact.quad (f27 D) (f26 D) (f9 D).rev rfl
theorem f29 : Fact (t568 D).val (t595 D).val :=
  Fact.quad (t568 D).property.rev (t569 D).property (t595 D).property rfl
theorem f30 : Fact (t568 D).val (t836 D).val :=
  Fact.quad (f29 D) (f28 D) (f10 D).rev rfl
theorem f31 : Fact (t536 D).val (t500 D).val :=
  Fact.quad (t536 D).property.rev (t501 D).property.rev (t500 D).property rfl
theorem f32 : Fact (t536 D).val (t531 D).val :=
  Fact.quad (f31 D) (f14 D) (t531 D).property rfl
theorem f33 : Fact (t536 D).val (t568 D).val :=
  Fact.quad (t536 D).property.rev (t537 D).property (t568 D).property rfl
theorem f34 : Fact (t531 D).val (t836 D).val :=
  Fact.quad (f32 D).rev (f33 D) (f30 D) rfl
theorem f35 : Fact (t564 D).val (t835 D).val :=
  Fact.hex (t564 D).property.rev (f0 D) (t531 D).property (f34 D) (t836 D).property.rev 200976 4 false rfl
theorem f36 : Fact (t564 D).val (t829 D).val :=
  Fact.quad (f35 D) (t835 D).property.rev (f7 D).rev rfl
theorem f37 : Fact (t800 D).val (t812 D).val :=
  Fact.hex (t800 D).property.rev (f1 D) (t784 D).property (t798 D).property (t812 D).property 203192 4 false rfl
theorem f38 : Fact (t593 D).val (t564 D).val :=
  Fact.quad (t593 D).property.rev (f2 D) (t564 D).property rfl
theorem f39 : Fact (t593 D).val (t829 D).val :=
  Fact.tri (f38 D) (f36 D) rfl
theorem f40 : Fact (t593 D).val (t819 D).val :=
  Fact.quad (f39 D) (t829 D).property.rev (f3 D).rev rfl
theorem f41 : Fact (t593 D).val (t800 D).val :=
  Fact.quad (f40 D) (f4 D) (f37 D).rev rfl
theorem f42 : Fact (t566 D).val (t786 D).val :=
  Fact.quad (t593 D).property (f41 D) (t800 D).property.rev rfl
theorem f43 : Fact (t534 D).val (t771 D).val :=
  Fact.quad (t566 D).property (f42 D) (t786 D).property.rev rfl
theorem f44 : Fact (t243 D).val (t262 D).val :=
  Fact.quad (t243 D).property.rev (t244 D).property (t262 D).property rfl
theorem f45 : Fact (t189 D).val (t243 D).val :=
  Fact.quad (t207 D).property (t226 D).property (t243 D).property rfl
theorem f46 : Fact (t281 D).val (t298 D).val :=
  Fact.hex (t281 D).property.rev (t263 D).property.rev (t262 D).property (t279 D).property (t298 D).property 203192 2 false rfl
theorem f47 : Fact (t260 D).val (t278 D).val :=
  Fact.quad (t260 D).property.rev (f44 D) (t278 D).property rfl
theorem f48 : Fact (t173 D).val (t260 D).val :=
  Fact.quad (t189 D).property (f45 D) (t260 D).property rfl
theorem f49 : Fact (t297 D).val (t278 D).val :=
  Fact.quad (t297 D).property.rev (t279 D).property.rev (t278 D).property rfl
theorem f50 : Fact (t317 D).val (t297 D).val :=
  Fact.quad (t317 D).property.rev (t298 D).property.rev (t297 D).property rfl
theorem f51 : Fact (t300 D).val (t317 D).val :=
  Fact.quad (t300 D).property.rev (f46 D) (t317 D).property rfl
theorem f52 : Fact (t551 D).val (t518 D).val :=
  Fact.hex (t551 D).property.rev (t520 D).property.rev (t487 D).property.rev (t486 D).property (t518 D).property 197378 1 false rfl
theorem f53 : Fact (t758 D).val (t759 D).val :=
  Fact.tri (t758 D).property.rev (t759 D).property rfl
theorem f54 : Fact (t555 D).val (t522 D).val :=
  Fact.quad (t555 D).property.rev (t523 D).property.rev (t522 D).property rfl
theorem f55 : Fact (t555 D).val (t552 D).val :=
  Fact.tri (f54 D) (t552 D).property rfl
theorem f56 : Fact (t489 D).val (t522 D).val :=
  Fact.quad (t489 D).property.rev (t490 D).property (t522 D).property rfl
theorem f57 : Fact (t489 D).val (t585 D).val :=
  Fact.quad (f56 D) (t552 D).property (t585 D).property rfl
theorem f58 : Fact (t457 D).val (t437 D).val :=
  Fact.quad (t457 D).property.rev (t438 D).property.rev (t437 D).property rfl
theorem f59 : Fact (t457 D).val (t489 D).val :=
  Fact.quad (t457 D).property.rev (t458 D).property (t489 D).property rfl
theorem f60 : Fact (t457 D).val (t485 D).val :=
  Fact.quad (f58 D) (t455 D).property (t485 D).property rfl
theorem f61 : Fact (t485 D).val (t585 D).val :=
  Fact.quad (f60 D).rev (f59 D) (f57 D) rfl
theorem f62 : Fact (t463 D).val (t464 D).val :=
  Fact.tri (t463 D).property.rev (t464 D).property rfl
theorem f63 : Fact (t277 D).val (t296 D).val :=
  Fact.quad (t277 D).property.rev (f47 D) (t296 D).property rfl
theorem f64 : Fact (t372 D).val (t315 D).val :=
  Fact.quad (t372 D).property.rev (t351 D).property.rev (t333 D).property.rev rfl
theorem f65 : Fact (t372 D).val (t277 D).val :=
  Fact.quad (f64 D) (t315 D).property.rev (f63 D).rev rfl
theorem f66 : Fact (t392 D).val (t372 D).val :=
  Fact.quad (t392 D).property.rev (t373 D).property.rev (t372 D).property rfl
theorem f67 : Fact (t392 D).val (t277 D).val :=
  Fact.tri (f66 D) (f65 D) rfl
theorem f68 : Fact (t392 D).val (t173 D).val :=
  Fact.quad (f67 D) (t277 D).property.rev (f48 D).rev rfl
theorem f69 : Fact (t316 D).val (t296 D).val :=
  Fact.quad (t316 D).property.rev (f49 D) (t296 D).property rfl
theorem f70 : Fact (t369 D).val (t315 D).val :=
  Fact.quad (t369 D).property.rev (t350 D).property.rev (t333 D).property.rev rfl
theorem f71 : Fact (t369 D).val (t316 D).val :=
  Fact.quad (f70 D) (t315 D).property.rev (f69 D).rev rfl
theorem f72 : Fact (t388 D).val (t369 D).val :=
  Fact.quad (t388 D).property.rev (t370 D).property.rev (t369 D).property rfl
theorem f73 : Fact (t388 D).val (t334 D).val :=
  Fact.quad (f72 D) (f71 D) (t334 D).property rfl
theorem f74 : Fact (t405 D).val (t388 D).val :=
  Fact.quad (t405 D).property.rev (t389 D).property.rev (t388 D).property rfl
theorem f75 : Fact (t484 D).val (t519 D).val :=
  Fact.quad (t484 D).property.rev (t487 D).property (t519 D).property rfl
theorem f76 : Fact (t421 D).val (t437 D).val :=
  Fact.quad (t421 D).property.rev (t422 D).property (t437 D).property rfl
theorem f77 : Fact (t421 D).val (t405 D).val :=
  Fact.quad (t421 D).property.rev (t406 D).property.rev (t405 D).property rfl
theorem f78 : Fact (t421 D).val (t484 D).val :=
  Fact.quad (f76 D) (t455 D).property (t484 D).property rfl
theorem f79 : Fact (t405 D).val (t519 D).val :=
  Fact.quad (f77 D).rev (f78 D) (f75 D) rfl
theorem f80 : Fact (t519 D).val (t334 D).val :=
  Fact.quad (f79 D).rev (f74 D) (f73 D) rfl
theorem f81 : Fact (t519 D).val (t550 D).val :=
  Fact.quad (t519 D).property.rev (t520 D).property (t550 D).property rfl
theorem f82 : Fact (t550 D).val (t316 D).val :=
  Fact.quad (f81 D).rev (f80 D) (t334 D).property.rev rfl
theorem f83 : Fact (t582 D).val (t550 D).val :=
  Fact.quad (t582 D).property.rev (t551 D).property.rev (t550 D).property rfl
theorem f84 : Fact (t335 D).val (t316 D).val :=
  Fact.quad (t335 D).property.rev (f50 D) (t316 D).property rfl
theorem f85 : Fact (t335 D).val (t550 D).val :=
  Fact.tri (f84 D) (f82 D).rev rfl
theorem f86 : Fact (t318 D).val (t335 D).val :=
  Fact.quad (t318 D).property.rev (f51 D) (t335 D).property rfl
theorem f87 : Fact (t318 D).val (t582 D).val :=
  Fact.quad (f86 D) (f85 D) (f83 D).rev rfl
theorem f88 : Fact (t318 D).val (t583 D).val :=
  Fact.quad (f87 D) (t582 D).property.rev (t583 D).property rfl
theorem f89 : Fact (t532 D).val (t463 D).val :=
  Fact.quad (t532 D).property.rev (t498 D).property.rev (f62 D).rev rfl
theorem f90 : Fact (t785 D).val (t758 D).val :=
  Fact.quad (t785 D).property.rev (t771 D).property.rev (f53 D).rev rfl
theorem f91 : Fact (t565 D).val (t532 D).val :=
  Fact.quad (t565 D).property.rev (t534 D).property.rev (t532 D).property rfl
theorem f92 : Fact (t565 D).val (t785 D).val :=
  Fact.quad (t565 D).property.rev (f43 D) (t785 D).property rfl
theorem f93 : Fact (t483 D).val (t517 D).val :=
  Fact.quad (t483 D).property.rev (t486 D).property (t517 D).property rfl
theorem f94 : Fact (t549 D).val (t517 D).val :=
  Fact.quad (t549 D).property.rev (t518 D).property.rev (t517 D).property rfl
theorem f95 : Fact (t581 D).val (t549 D).val :=
  Fact.quad (t581 D).property.rev (f52 D) (t549 D).property rfl
theorem f96 : Fact (t588 D).val (t584 D).val :=
  Fact.quad (t588 D).property.rev (f55 D) (t584 D).property rfl
theorem f97 : Fact (t613 D).val (t584 D).val :=
  Fact.quad (t613 D).property.rev (t585 D).property.rev (t584 D).property rfl
theorem f98 : Fact (t516 D).val (t483 D).val :=
  Fact.quad (t516 D).property.rev (t485 D).property.rev (t483 D).property rfl
theorem f99 : Fact (t516 D).val (t613 D).val :=
  Fact.quad (t516 D).property.rev (f61 D) (t613 D).property rfl
theorem f100 : Fact (t611 D).val (t581 D).val :=
  Fact.quad (t611 D).property.rev (t583 D).property.rev (t581 D).property rfl
theorem f101 : Fact (t611 D).val (t580 D).val :=
  Fact.quad (f100 D) (f95 D) (t580 D).property rfl
theorem f102 : Fact (t242 D).val (t261 D).val :=
  Fact.quad (t242 D).property.rev (t244 D).property (t261 D).property rfl
theorem f103 : Fact (t225 D).val (t242 D).val :=
  Fact.quad (t225 D).property.rev (t226 D).property (t242 D).property rfl
theorem f104 : Fact (t241 D).val (t259 D).val :=
  Fact.quad (t241 D).property.rev (f103 D) (t259 D).property rfl
theorem f105 : Fact (t280 D).val (t261 D).val :=
  Fact.quad (t280 D).property.rev (t263 D).property.rev (t261 D).property rfl
theorem f106 : Fact (t280 D).val (t295 D).val :=
  Fact.hex (f105 D) (f102 D).rev (t259 D).property (t276 D).property (t295 D).property 230666 1 false rfl
theorem f107 : Fact (t299 D).val (t611 D).val :=
  Fact.hex (t299 D).property.rev (t300 D).property (t318 D).property (f88 D) (t611 D).property 253395 4 false rfl
theorem f108 : Fact (t299 D).val (t280 D).val :=
  Fact.quad (t299 D).property.rev (t281 D).property.rev (t280 D).property rfl
theorem f109 : Fact (t299 D).val (t610 D).val :=
  Fact.quad (f107 D) (f101 D) (t610 D).property rfl
theorem f110 : Fact (t610 D).val (t295 D).val :=
  Fact.quad (f109 D).rev (f108 D) (f106 D) rfl
theorem f111 : Fact (t515 D).val (t548 D).val :=
  Fact.quad (t515 D).property.rev (f93 D) (t548 D).property rfl
theorem f112 : Fact (t579 D).val (t548 D).val :=
  Fact.quad (t579 D).property.rev (f94 D) (t548 D).property rfl
theorem f113 : Fact (t579 D).val (t608 D).val :=
  Fact.quad (f112 D) (t578 D).property (t608 D).property rfl
theorem f114 : Fact (t617 D).val (t612 D).val :=
  Fact.quad (t617 D).property.rev (f96 D) (t612 D).property rfl
theorem f115 : Fact (t637 D).val (t612 D).val :=
  Fact.quad (t637 D).property.rev (f97 D) (t612 D).property rfl
theorem f116 : Fact (t637 D).val (t636 D).val :=
  Fact.tri (f115 D) (t636 D).property rfl
theorem f117 : Fact (t547 D).val (t515 D).val :=
  Fact.quad (t547 D).property.rev (f98 D) (t515 D).property rfl
theorem f118 : Fact (t547 D).val (t637 D).val :=
  Fact.quad (t547 D).property.rev (f99 D) (t637 D).property rfl
theorem f119 : Fact (t547 D).val (t577 D).val :=
  Fact.quad (f117 D) (f111 D) (t577 D).property rfl
theorem f120 : Fact (t577 D).val (t636 D).val :=
  Fact.quad (f119 D).rev (f118 D) (f116 D) rfl
theorem f121 : Fact (t577 D).val (t607 D).val :=
  Fact.quad (t577 D).property.rev (t578 D).property (t607 D).property rfl
theorem f122 : Fact (t609 D).val (t579 D).val :=
  Fact.quad (t609 D).property.rev (t580 D).property.rev (t579 D).property rfl
theorem f123 : Fact (t609 D).val (t633 D).val :=
  Fact.quad (f122 D) (f113 D) (t633 D).property rfl
theorem f124 : Fact (t719 D).val (t701 D).val :=
  Fact.quad (t719 D).property.rev (t702 D).property.rev (t701 D).property rfl
theorem f125 : Fact (t719 D).val (t733 D).val :=
  Fact.quad (f124 D) (t718 D).property (t733 D).property rfl
theorem f126 : Fact (t735 D).val (t719 D).val :=
  Fact.quad (t735 D).property.rev (t720 D).property.rev (t719 D).property rfl
theorem f127 : Fact (t735 D).val (t733 D).val :=
  Fact.tri (f126 D) (f125 D) rfl
theorem f128 : Fact (t700 D).val (t701 D).val :=
  Fact.tri (t700 D).property.rev (t701 D).property rfl
theorem f129 : Fact (t700 D).val (t732 D).val :=
  Fact.quad (f128 D) (t718 D).property (t732 D).property rfl
theorem f130 : Fact (t635 D).val (t659 D).val :=
  Fact.quad (t635 D).property.rev (t636 D).property (t659 D).property rfl
theorem f131 : Fact (t635 D).val (t702 D).val :=
  Fact.quad (f130 D) (t680 D).property (t702 D).property rfl
theorem f132 : Fact (t641 D).val (t635 D).val :=
  Fact.quad (t641 D).property.rev (f114 D) (t635 D).property rfl
theorem f133 : Fact (t641 D).val (t720 D).val :=
  Fact.quad (f132 D) (f131 D) (t720 D).property rfl
theorem f134 : Fact (t605 D).val (t659 D).val :=
  Fact.quad (t605 D).property.rev (f120 D) (t659 D).property rfl
theorem f135 : Fact (t605 D).val (t700 D).val :=
  Fact.quad (f134 D) (t680 D).property (t700 D).property rfl
theorem f136 : Fact (t605 D).val (t631 D).val :=
  Fact.quad (t605 D).property.rev (f121 D) (t631 D).property rfl
theorem f137 : Fact (t631 D).val (t732 D).val :=
  Fact.quad (f136 D).rev (f135 D) (f129 D) rfl
theorem f138 : Fact (t275 D).val (t294 D).val :=
  Fact.quad (t275 D).property.rev (t276 D).property (t294 D).property rfl
theorem f139 : Fact (t275 D).val (t332 D).val :=
  Fact.quad (f138 D) (t313 D).property (t332 D).property rfl
theorem f140 : Fact (t258 D).val (t275 D).val :=
  Fact.quad (t258 D).property.rev (f104 D) (t275 D).property rfl
theorem f141 : Fact (t258 D).val (t332 D).val :=
  Fact.tri (f140 D) (f139 D) rfl
theorem f142 : Fact (t314 D).val (t294 D).val :=
  Fact.quad (t314 D).property.rev (t295 D).property.rev (t294 D).property rfl
theorem f143 : Fact (t314 D).val (t331 D).val :=
  Fact.quad (f142 D) (t313 D).property (t331 D).property rfl
theorem f144 : Fact (t634 D).val (t609 D).val :=
  Fact.quad (t634 D).property.rev (t610 D).property.rev (t609 D).property rfl
theorem f145 : Fact (t634 D).val (t314 D).val :=
  Fact.quad (t634 D).property.rev (f110 D) (t314 D).property rfl
theorem f146 : Fact (t634 D).val (t658 D).val :=
  Fact.quad (f144 D) (f123 D) (t658 D).property rfl
theorem f147 : Fact (t658 D).val (t331 D).val :=
  Fact.quad (f146 D).rev (f145 D) (f143 D) rfl
theorem f148 : Fact (t292 D).val (t253 D).val :=
  Fact.tri (t292 D).property.rev (t273 D).property.rev rfl
theorem f149 : Fact (t272 D).val (t252 D).val :=
  Fact.quad (t272 D).property.rev (t253 D).property.rev (t252 D).property rfl
theorem f150 : Fact (t272 D).val (t291 D).val :=
  Fact.quad (t272 D).property.rev (t273 D).property (t291 D).property rfl
theorem f151 : Fact (t312 D).val (t291 D).val :=
  Fact.quad (t312 D).property.rev (t292 D).property.rev (t291 D).property rfl
theorem f152 : Fact (t290 D).val (t310 D).val :=
  Fact.quad (t290 D).property.rev (f150 D) (t310 D).property rfl
theorem f153 : Fact (t329 D).val (t310 D).val :=
  Fact.quad (t329 D).property.rev (f151 D) (t310 D).property rfl
theorem f154 : Fact (t329 D).val (t290 D).val :=
  Fact.tri (f153 D) (f152 D).rev rfl
theorem f155 : Fact (t628 D).val (t603 D).val :=
  Fact.quad (t628 D).property.rev (t604 D).property.rev (t603 D).property rfl
theorem f156 : Fact (t454 D).val (t603 D).val :=
  Fact.hex (t482 D).property (t514 D).property (t546 D).property (t576 D).property (t603 D).property 203192 1 false rfl
theorem f157 : Fact (t554 D).val (t521 D).val :=
  Fact.quad (t554 D).property.rev (t523 D).property.rev (t521 D).property rfl
theorem f158 : Fact (t488 D).val (t521 D).val :=
  Fact.quad (t488 D).property.rev (t490 D).property (t521 D).property rfl
theorem f159 : Fact (t639 D).val (t488 D).val :=
  Fact.hex (t639 D).property.rev (t615 D).property.rev (t586 D).property.rev (f157 D) (f158 D).rev 197378 0 false rfl
theorem f160 : Fact (t456 D).val (t436 D).val :=
  Fact.quad (t456 D).property.rev (t438 D).property.rev (t436 D).property rfl
theorem f161 : Fact (t456 D).val (t488 D).val :=
  Fact.quad (t456 D).property.rev (t458 D).property (t488 D).property rfl
theorem f162 : Fact (t481 D).val (t456 D).val :=
  Fact.quad (t481 D).property.rev (t454 D).property.rev (f160 D).rev rfl
theorem f163 : Fact (t481 D).val (t639 D).val :=
  Fact.quad (f162 D) (f161 D) (f159 D).rev rfl
theorem f164 : Fact (t481 D).val (t625 D).val :=
  Fact.quad (t481 D).property.rev (f156 D) (t625 D).property rfl
theorem f165 : Fact (t625 D).val (t615 D).val :=
  Fact.quad (f164 D).rev (f163 D) (t639 D).property.rev rfl
theorem f166 : Fact (t653 D).val (t625 D).val :=
  Fact.quad (t653 D).property.rev (f155 D) (t625 D).property rfl
theorem f167 : Fact (t653 D).val (t586 D).val :=
  Fact.quad (f166 D) (f165 D) (t615 D).property.rev rfl
theorem f168 : Fact (t575 D).val (t545 D).val :=
  Fact.quad (t575 D).property.rev (t546 D).property.rev (t545 D).property rfl
theorem f169 : Fact (t575 D).val (t574 D).val :=
  Fact.tri (f168 D) (t574 D).property rfl
theorem f170 : Fact (t602 D).val (t575 D).val :=
  Fact.quad (t602 D).property.rev (t576 D).property.rev (t575 D).property rfl
theorem f171 : Fact (t602 D).val (t601 D).val :=
  Fact.quad (f170 D) (f169 D) (t601 D).property rfl
theorem f172 : Fact (t627 D).val (t602 D).val :=
  Fact.quad (t627 D).property.rev (t604 D).property.rev (t602 D).property rfl
theorem f173 : Fact (t627 D).val (t624 D).val :=
  Fact.quad (f172 D) (f171 D) (t624 D).property rfl
theorem f174 : Fact (t385 D).val (t386 D).val :=
  Fact.tri (t385 D).property.rev (t386 D).property rfl
theorem f175 : Fact (t403 D).val (t349 D).val :=
  Fact.quad (t403 D).property.rev (t386 D).property.rev (t367 D).property.rev rfl
theorem f176 : Fact (t371 D).val (t349 D).val :=
  Fact.quad (t371 D).property.rev (t351 D).property.rev (t349 D).property rfl
theorem f177 : Fact (t371 D).val (t367 D).val :=
  Fact.tri (f176 D) (t367 D).property rfl
theorem f178 : Fact (t391 D).val (t371 D).val :=
  Fact.quad (t391 D).property.rev (t373 D).property.rev (t371 D).property rfl
theorem f179 : Fact (t391 D).val (t385 D).val :=
  Fact.quad (f178 D) (f177 D) (t385 D).property rfl
theorem f180 : Fact (t368 D).val (t349 D).val :=
  Fact.quad (t368 D).property.rev (t350 D).property.rev (t349 D).property rfl
theorem f181 : Fact (t419 D).val (t368 D).val :=
  Fact.quad (t419 D).property.rev (f175 D) (f180 D).rev rfl
theorem f182 : Fact (t387 D).val (t368 D).val :=
  Fact.quad (t387 D).property.rev (t370 D).property.rev (t368 D).property rfl
theorem f183 : Fact (t479 D).val (t387 D).val :=
  Fact.hex (t479 D).property.rev (t453 D).property.rev (t435 D).property.rev (f181 D) (f182 D).rev 230666 0 false rfl
theorem f184 : Fact (t452 D).val (t478 D).val :=
  Fact.quad (t452 D).property.rev (t453 D).property (t478 D).property rfl
theorem f185 : Fact (t402 D).val (t452 D).val :=
  Fact.hex (t402 D).property.rev (t403 D).property (t419 D).property (t435 D).property (t452 D).property 253395 1 false rfl
theorem f186 : Fact (t401 D).val (t402 D).val :=
  Fact.quad (t401 D).property.rev (f174 D) (t402 D).property rfl
theorem f187 : Fact (t401 D).val (t543 D).val :=
  Fact.hex (f186 D) (f185 D) (f184 D) (t512 D).property (t543 D).property 226882 0 true rfl
theorem f188 : Fact (t404 D).val (t387 D).val :=
  Fact.quad (t404 D).property.rev (t389 D).property.rev (t387 D).property rfl
theorem f189 : Fact (t420 D).val (t436 D).val :=
  Fact.quad (t420 D).property.rev (t422 D).property (t436 D).property rfl
theorem f190 : Fact (t420 D).val (t404 D).val :=
  Fact.quad (t420 D).property.rev (t406 D).property.rev (t404 D).property rfl
theorem f191 : Fact (t480 D).val (t513 D).val :=
  Fact.quad (t480 D).property.rev (t482 D).property (t513 D).property rfl
theorem f192 : Fact (t480 D).val (t420 D).val :=
  Fact.quad (t480 D).property.rev (t454 D).property.rev (f189 D).rev rfl
theorem f193 : Fact (t513 D).val (t404 D).val :=
  Fact.quad (f191 D).rev (f192 D) (f190 D) rfl
theorem f194 : Fact (t513 D).val (t479 D).val :=
  Fact.quad (f193 D) (f188 D) (f183 D).rev rfl
theorem f195 : Fact (t513 D).val (t544 D).val :=
  Fact.quad (t513 D).property.rev (t514 D).property (t544 D).property rfl
theorem f196 : Fact (t544 D).val (t453 D).val :=
  Fact.quad (f195 D).rev (f194 D) (t479 D).property.rev rfl
theorem f197 : Fact (t573 D).val (t544 D).val :=
  Fact.quad (t573 D).property.rev (t545 D).property.rev (t544 D).property rfl
theorem f198 : Fact (t573 D).val (t453 D).val :=
  Fact.tri (f197 D) (f196 D) rfl
theorem f199 : Fact (t600 D).val (t573 D).val :=
  Fact.quad (t600 D).property.rev (t574 D).property.rev (t573 D).property rfl
theorem f200 : Fact (t600 D).val (t478 D).val :=
  Fact.quad (f199 D) (f198 D) (t478 D).property rfl
theorem f201 : Fact (t623 D).val (t600 D).val :=
  Fact.quad (t623 D).property.rev (t601 D).property.rev (t600 D).property rfl
theorem f202 : Fact (t623 D).val (t512 D).val :=
  Fact.quad (f201 D) (f200 D) (t512 D).property rfl
theorem f203 : Fact (t649 D).val (t623 D).val :=
  Fact.quad (t649 D).property.rev (t624 D).property.rev (t623 D).property rfl
theorem f204 : Fact (t649 D).val (t543 D).val :=
  Fact.quad (f203 D) (f202 D) (t543 D).property rfl
theorem f205 : Fact (t108 D).val (t91 D).val :=
  Fact.tri (t108 D).property.rev (t99 D).property.rev rfl
theorem f206 : Fact (t78 D).val (t119 D).val :=
  Fact.hex (t81 D).property (t85 D).property (t91 D).property (f205 D).rev (t119 D).property 212560 0 false rfl
theorem f207 : Fact (t450 D).val (t397 D).val :=
  Fact.quad (t450 D).property.rev (t433 D).property.rev (t415 D).property.rev rfl
theorem f208 : Fact (t475 D).val (t511 D).val :=
  Fact.quad (t475 D).property.rev (t477 D).property (t511 D).property rfl
theorem f209 : Fact (t475 D).val (t450 D).val :=
  Fact.quad (t475 D).property.rev (t451 D).property.rev (t450 D).property rfl
theorem f210 : Fact (t200 D).val (t217 D).val :=
  Fact.quad (t200 D).property.rev (t201 D).property (t217 D).property rfl
theorem f211 : Fact (t182 D).val (t200 D).val :=
  Fact.quad (t182 D).property.rev (t183 D).property (t200 D).property rfl
theorem f212 : Fact (t182 D).val (t162 D).val :=
  Fact.quad (t182 D).property.rev (t163 D).property.rev (t162 D).property rfl
theorem f213 : Fact (t214 D).val (t233 D).val :=
  Fact.quad (t214 D).property.rev (f210 D) (t233 D).property rfl
theorem f214 : Fact (t214 D).val (t270 D).val :=
  Fact.quad (f213 D) (t250 D).property (t270 D).property rfl
theorem f215 : Fact (t198 D).val (t214 D).val :=
  Fact.quad (t198 D).property.rev (f211 D) (t214 D).property rfl
theorem f216 : Fact (t198 D).val (t289 D).val :=
  Fact.quad (f215 D) (f214 D) (t289 D).property rfl
theorem f217 : Fact (t198 D).val (t180 D).val :=
  Fact.quad (t198 D).property.rev (f212 D) (t180 D).property rfl
theorem f218 : Fact (t180 D).val (t309 D).val :=
  Fact.quad (f217 D).rev (f216 D) (t309 D).property rfl
theorem f219 : Fact (t308 D).val (t288 D).val :=
  Fact.quad (t308 D).property.rev (t289 D).property.rev (t288 D).property rfl
theorem f220 : Fact (t308 D).val (t326 D).val :=
  Fact.quad (f219 D) (t307 D).property (t326 D).property rfl
theorem f221 : Fact (t308 D).val (t328 D).val :=
  Fact.quad (t308 D).property.rev (t309 D).property (t328 D).property rfl
theorem f222 : Fact (t328 D).val (t344 D).val :=
  Fact.quad (f221 D).rev (f220 D) (t344 D).property rfl
theorem f223 : Fact (t343 D).val (t325 D).val :=
  Fact.quad (t343 D).property.rev (t326 D).property.rev (t325 D).property rfl
theorem f224 : Fact (t343 D).val (t362 D).val :=
  Fact.quad (t343 D).property.rev (t344 D).property (t362 D).property rfl
theorem f225 : Fact (t473 D).val (t381 D).val :=
  Fact.quad (t473 D).property.rev (f207 D) (t397 D).property.rev rfl
theorem f226 : Fact (t507 D).val (t542 D).val :=
  Fact.quad (t507 D).property.rev (f208 D) (t542 D).property rfl
theorem f227 : Fact (t507 D).val (t473 D).val :=
  Fact.quad (t507 D).property.rev (f209 D) (t473 D).property rfl
theorem f228 : Fact (t542 D).val (t381 D).val :=
  Fact.quad (f226 D).rev (f227 D) (f225 D) rfl
theorem f229 : Fact (t542 D).val (t343 D).val :=
  Fact.quad (f228 D) (t381 D).property.rev (f224 D).rev rfl
theorem f230 : Fact (t216 D).val (t217 D).val :=
  Fact.tri (t216 D).property.rev (t217 D).property rfl
theorem f231 : Fact (t287 D).val (t269 D).val :=
  Fact.quad (t287 D).property.rev (t270 D).property.rev (t269 D).property rfl
theorem f232 : Fact (t249 D).val (t216 D).val :=
  Fact.quad (t249 D).property.rev (t233 D).property.rev (f230 D).rev rfl
theorem f233 : Fact (t249 D).val (t269 D).val :=
  Fact.quad (t249 D).property.rev (t250 D).property (t269 D).property rfl
theorem f234 : Fact (t306 D).val (t287 D).val :=
  Fact.quad (t306 D).property.rev (t288 D).property.rev (t287 D).property rfl
theorem f235 : Fact (t306 D).val (t324 D).val :=
  Fact.quad (t306 D).property.rev (t307 D).property (t324 D).property rfl
theorem f236 : Fact (t342 D).val (t324 D).val :=
  Fact.quad (t342 D).property.rev (t325 D).property.rev (t324 D).property rfl
theorem f237 : Fact (t360 D).val (t342 D).val :=
  Fact.quad (t360 D).property.rev (f223 D) (t342 D).property rfl
theorem f238 : Fact (t510 D).val (t360 D).val :=
  Fact.hex (t510 D).property.rev (t511 D).property (t542 D).property (f229 D) (t360 D).property 197378 6 false rfl
theorem f239 : Fact (t75 D).val (t84 D).val :=
  Fact.quad (t78 D).property (t81 D).property (t84 D).property rfl
theorem f240 : Fact (t652 D).val (t626 D).val :=
  Fact.quad (t652 D).property.rev (t628 D).property.rev (t626 D).property rfl
theorem f241 : Fact (t553 D).val (t554 D).val :=
  Fact.tri (t553 D).property.rev (t554 D).property rfl
theorem f242 : Fact (t553 D).val (t614 D).val :=
  Fact.quad (f241 D) (t586 D).property (t614 D).property rfl
theorem f243 : Fact (t674 D).val (t652 D).val :=
  Fact.quad (t674 D).property.rev (t653 D).property.rev (t652 D).property rfl
theorem f244 : Fact (t674 D).val (t614 D).val :=
  Fact.quad (t674 D).property.rev (f167 D) (t614 D).property rfl
theorem f245 : Fact (t651 D).val (t626 D).val :=
  Fact.quad (t651 D).property.rev (t627 D).property.rev (t626 D).property rfl
theorem f246 : Fact (t651 D).val (t648 D).val :=
  Fact.quad (t651 D).property.rev (f173 D) (t648 D).property rfl
theorem f247 : Fact (t390 D).val (t391 D).val :=
  Fact.tri (t390 D).property.rev (t391 D).property rfl
theorem f248 : Fact (t390 D).val (t400 D).val :=
  Fact.quad (f247 D) (f179 D) (t400 D).property rfl
theorem f249 : Fact (t418 D).val (t400 D).val :=
  Fact.quad (t418 D).property.rev (t401 D).property.rev (t400 D).property rfl
theorem f250 : Fact (t418 D).val (t572 D).val :=
  Fact.quad (t418 D).property.rev (f187 D) (t572 D).property rfl
theorem f251 : Fact (t670 D).val (t648 D).val :=
  Fact.quad (t670 D).property.rev (t649 D).property.rev (t648 D).property rfl
theorem f252 : Fact (t670 D).val (t572 D).val :=
  Fact.quad (t670 D).property.rev (f204 D) (t572 D).property rfl
theorem f253 : Fact (t741 D).val (t757 D).val :=
  Fact.quad (t741 D).property.rev (t743 D).property (t757 D).property rfl
theorem f254 : Fact (t499 D).val (t426 D).val :=
  Fact.quad (t499 D).property.rev (t465 D).property.rev (t443 D).property.rev rfl
theorem f255 : Fact (t783 D).val (t741 D).val :=
  Fact.quad (t783 D).property.rev (t768 D).property.rev (f253 D).rev rfl
theorem f256 : Fact (t724 D).val (t741 D).val :=
  Fact.quad (t724 D).property.rev (t726 D).property (t741 D).property rfl
theorem f257 : Fact (t724 D).val (t783 D).val :=
  Fact.tri (f256 D) (f255 D).rev rfl
theorem f258 : Fact (t706 D).val (t724 D).val :=
  Fact.quad (t706 D).property.rev (t708 D).property (t724 D).property rfl
theorem f259 : Fact (t684 D).val (t663 D).val :=
  Fact.quad (t684 D).property.rev (t665 D).property.rev (t663 D).property rfl
theorem f260 : Fact (t684 D).val (t706 D).val :=
  Fact.quad (t684 D).property.rev (t686 D).property (t706 D).property rfl
theorem f261 : Fact (t642 D).val (t663 D).val :=
  Fact.quad (t642 D).property.rev (t644 D).property (t663 D).property rfl
theorem f262 : Fact (t535 D).val (t499 D).val :=
  Fact.quad (t535 D).property.rev (t501 D).property.rev (t499 D).property rfl
theorem f263 : Fact (t535 D).val (t445 D).val :=
  Fact.hex (f262 D) (f254 D) (t426 D).property.rev (t427 D).property (t445 D).property 213895 5 true rfl
theorem f264 : Fact (t535 D).val (t567 D).val :=
  Fact.quad (t535 D).property.rev (t537 D).property (t567 D).property rfl
theorem f265 : Fact (t567 D).val (t469 D).val :=
  Fact.quad (f264 D).rev (f263 D) (t469 D).property rfl
theorem f266 : Fact (t567 D).val (t594 D).val :=
  Fact.quad (t567 D).property.rev (t569 D).property (t594 D).property rfl
theorem f267 : Fact (t594 D).val (t505 D).val :=
  Fact.quad (f266 D).rev (f265 D) (t505 D).property rfl
theorem f268 : Fact (t594 D).val (t618 D).val :=
  Fact.quad (t594 D).property.rev (t596 D).property (t618 D).property rfl
theorem f269 : Fact (t618 D).val (t540 D).val :=
  Fact.quad (f268 D).rev (f267 D) (t540 D).property rfl
theorem f270 : Fact (t618 D).val (t642 D).val :=
  Fact.quad (t618 D).property.rev (t620 D).property (t642 D).property rfl
theorem f271 : Fact (t782 D).val (t783 D).val :=
  Fact.tri (t782 D).property.rev (t783 D).property rfl
theorem f272 : Fact (t740 D).val (t782 D).val :=
  Fact.quad (t740 D).property.rev (f257 D) (f271 D).rev rfl
theorem f273 : Fact (t723 D).val (t740 D).val :=
  Fact.quad (t723 D).property.rev (f258 D) (t740 D).property rfl
theorem f274 : Fact (t705 D).val (t683 D).val :=
  Fact.quad (t705 D).property.rev (f259 D) (t683 D).property rfl
theorem f275 : Fact (t705 D).val (t723 D).val :=
  Fact.quad (t705 D).property.rev (f260 D) (t723 D).property rfl
theorem f276 : Fact (t662 D).val (t683 D).val :=
  Fact.quad (t662 D).property.rev (f261 D) (t683 D).property rfl
theorem f277 : Fact (t598 D).val (t662 D).val :=
  Fact.hex (t598 D).property.rev (t571 D).property.rev (f269 D).rev (f270 D) (t662 D).property 197378 5 false rfl
theorem f278 : Fact (t95 D).val (t96 D).val :=
  Fact.tri (t95 D).property.rev (t96 D).property rfl
theorem f279 : Fact (t88 D).val (t95 D).val :=
  Fact.quad (t88 D).property.rev (t89 D).property (t95 D).property rfl
theorem f280 : Fact (t74 D).val (t69 D).val :=
  Fact.tri (t74 D).property.rev (t72 D).property.rev rfl
theorem f281 : Fact (t77 D).val (t88 D).val :=
  Fact.quad (t77 D).property.rev (f239 D) (t88 D).property rfl
theorem f282 : Fact (t77 D).val (t74 D).val :=
  Fact.quad (t77 D).property.rev (t75 D).property.rev (t74 D).property rfl
theorem f283 : Fact (t26 D).val (t20 D).val :=
  Fact.quad (t26 D).property.rev (t21 D).property.rev (t20 D).property rfl
theorem f284 : Fact (t11 D).val (t12 D).val :=
  Fact.tri (t11 D).property.rev (t12 D).property rfl
theorem f285 : Fact (t11 D).val (t20 D).val :=
  Fact.quad (f284 D) (t16 D).property (t20 D).property rfl
theorem f286 : Fact (t1 D).val (t11 D).val :=
  Fact.quad (t4 D).property (t8 D).property (t11 D).property rfl
theorem f287 : Fact (t570 D).val (t597 D).val :=
  Fact.quad (t570 D).property.rev (t571 D).property (t597 D).property rfl
theorem f288 : Fact (t539 D).val (t570 D).val :=
  Fact.quad (t539 D).property.rev (t540 D).property (t570 D).property rfl
theorem f289 : Fact (t539 D).val (t621 D).val :=
  Fact.quad (f288 D) (f287 D) (t621 D).property rfl
theorem f290 : Fact (t504 D).val (t539 D).val :=
  Fact.quad (t504 D).property.rev (t505 D).property (t539 D).property rfl
theorem f291 : Fact (t504 D).val (t646 D).val :=
  Fact.quad (f290 D) (f289 D) (t646 D).property rfl
theorem f292 : Fact (t468 D).val (t444 D).val :=
  Fact.quad (t468 D).property.rev (t445 D).property.rev (t444 D).property rfl
theorem f293 : Fact (t468 D).val (t504 D).val :=
  Fact.quad (t468 D).property.rev (t469 D).property (t504 D).property rfl
theorem f294 : Fact (t503 D).val (t646 D).val :=
  Fact.hex (t503 D).property.rev (t467 D).property.rev (f292 D).rev (f293 D) (f291 D) 237841 4 false rfl
theorem f295 : Fact (t113 D).val (t95 D).val :=
  Fact.quad (t113 D).property.rev (t103 D).property.rev (f278 D).rev rfl
theorem f296 : Fact (t68 D).val (t74 D).val :=
  Fact.quad (t68 D).property.rev (t69 D).property (f280 D).rev rfl
theorem f297 : Fact (t50 D).val (t42 D).val :=
  Fact.quad (t50 D).property.rev (t43 D).property.rev (t42 D).property rfl
theorem f298 : Fact (t56 D).val (t50 D).val :=
  Fact.quad (t56 D).property.rev (t51 D).property.rev (t50 D).property rfl
theorem f299 : Fact (t56 D).val (t48 D).val :=
  Fact.quad (f298 D) (f297 D) (t48 D).property rfl
theorem f300 : Fact (t62 D).val (t68 D).val :=
  Fact.quad (t62 D).property.rev (t63 D).property (t68 D).property rfl
theorem f301 : Fact (t62 D).val (t56 D).val :=
  Fact.quad (t62 D).property.rev (t57 D).property.rev (t56 D).property rfl
theorem f302 : Fact (t68 D).val (t48 D).val :=
  Fact.quad (f300 D).rev (f301 D) (f299 D) rfl
theorem f303 : Fact (t34 D).val (t26 D).val :=
  Fact.quad (t34 D).property.rev (t27 D).property.rev (t26 D).property rfl
theorem f304 : Fact (t34 D).val (t42 D).val :=
  Fact.quad (t34 D).property.rev (t35 D).property (t42 D).property rfl
theorem f305 : Fact (t128 D).val (t113 D).val :=
  Fact.quad (t128 D).property.rev (t114 D).property.rev (t113 D).property rfl
theorem f306 : Fact (t179 D).val (t129 D).val :=
  Fact.quad (t179 D).property.rev (t162 D).property.rev (t147 D).property.rev rfl
theorem f307 : Fact (t179 D).val (t128 D).val :=
  Fact.quad (f306 D) (t129 D).property.rev (t128 D).property rfl
theorem f308 : Fact (t179 D).val (t126 D).val :=
  Fact.quad (f307 D) (f305 D) (t126 D).property rfl
theorem f309 : Fact (t409 D).val (t530 D).val :=
  Fact.hex (t425 D).property (t442 D).property (t462 D).property (t495 D).property (t530 D).property 203192 0 false rfl
theorem f310 : Fact (t529 D).val (t494 D).val :=
  Fact.quad (t529 D).property.rev (t495 D).property.rev (t494 D).property rfl
theorem f311 : Fact (t562 D).val (t529 D).val :=
  Fact.quad (t562 D).property.rev (t530 D).property.rev (t529 D).property rfl
theorem f312 : Fact (t393 D).val (t562 D).val :=
  Fact.quad (t409 D).property (f309 D) (t562 D).property rfl
theorem f313 : Fact (t493 D).val (t494 D).val :=
  Fact.tri (t493 D).property.rev (t494 D).property rfl
theorem f314 : Fact (t493 D).val (t461 D).val :=
  Fact.quad (t493 D).property.rev (t462 D).property.rev (t461 D).property rfl
theorem f315 : Fact (t493 D).val (t560 D).val :=
  Fact.quad (f313 D) (t528 D).property (t560 D).property rfl
theorem f316 : Fact (t560 D).val (t461 D).val :=
  Fact.tri (f315 D).rev (f314 D) rfl
theorem f317 : Fact (t441 D).val (t460 D).val :=
  Fact.quad (t441 D).property.rev (t442 D).property (t460 D).property rfl
theorem f318 : Fact (t441 D).val (t526 D).val :=
  Fact.quad (f317 D) (t491 D).property (t526 D).property rfl
theorem f319 : Fact (t492 D).val (t460 D).val :=
  Fact.quad (t492 D).property.rev (t461 D).property.rev (t460 D).property rfl
theorem f320 : Fact (t492 D).val (t491 D).val :=
  Fact.tri (f319 D) (t491 D).property rfl
theorem f321 : Fact (t492 D).val (t525 D).val :=
  Fact.tri (f320 D) (t525 D).property rfl
theorem f322 : Fact (t590 D).val (t492 D).val :=
  Fact.quad (t590 D).property.rev (f316 D) (t492 D).property rfl
theorem f323 : Fact (t590 D).val (t557 D).val :=
  Fact.quad (f322 D) (f321 D) (t557 D).property rfl
theorem f324 : Fact (t558 D).val (t524 D).val :=
  Fact.quad (t558 D).property.rev (t526 D).property.rev (t524 D).property rfl
theorem f325 : Fact (t556 D).val (t524 D).val :=
  Fact.quad (t556 D).property.rev (t525 D).property.rev (t524 D).property rfl
theorem f326 : Fact (t589 D).val (t556 D).val :=
  Fact.quad (t589 D).property.rev (t557 D).property.rev (t556 D).property rfl
theorem f327 : Fact (t559 D).val (t589 D).val :=
  Fact.hex (t559 D).property.rev (t560 D).property (t590 D).property (f323 D) (t589 D).property 230666 2 false rfl
theorem f328 : Fact (t527 D).val (t559 D).val :=
  Fact.quad (t527 D).property.rev (t528 D).property (t559 D).property rfl
theorem f329 : Fact (t561 D).val (t527 D).val :=
  Fact.quad (t561 D).property.rev (f310 D) (t527 D).property rfl
theorem f330 : Fact (t591 D).val (t561 D).val :=
  Fact.quad (t591 D).property.rev (f311 D) (t561 D).property rfl
theorem f331 : Fact (t408 D).val (t591 D).val :=
  Fact.quad (t408 D).property.rev (f312 D) (t591 D).property rfl
theorem f332 : Fact (t374 D).val (t424 D).val :=
  Fact.quad (t393 D).property (t409 D).property (t424 D).property rfl
theorem f333 : Fact (t439 D).val (t353 D).val :=
  Fact.hex (t439 D).property.rev (f332 D).rev (t374 D).property.rev (t354 D).property.rev (t353 D).property 253395 2 false rfl
theorem f334 : Fact (t303 D).val (t321 D).val :=
  Fact.quad (t303 D).property.rev (t304 D).property (t321 D).property rfl
theorem f335 : Fact (t303 D).val (t354 D).val :=
  Fact.quad (f334 D) (t337 D).property (t354 D).property rfl
theorem f336 : Fact (t339 D).val (t321 D).val :=
  Fact.quad (t339 D).property.rev (t322 D).property.rev (t321 D).property rfl
theorem f337 : Fact (t339 D).val (t353 D).val :=
  Fact.quad (f336 D) (t337 D).property (t353 D).property rfl
theorem f338 : Fact (t357 D).val (t339 D).val :=
  Fact.quad (t357 D).property.rev (t340 D).property.rev (t339 D).property rfl
theorem f339 : Fact (t357 D).val (t439 D).val :=
  Fact.quad (f338 D) (f337 D) (f333 D).rev rfl
theorem f340 : Fact (t357 D).val (t376 D).val :=
  Fact.quad (t357 D).property.rev (t358 D).property (t376 D).property rfl
theorem f341 : Fact (t284 D).val (t303 D).val :=
  Fact.quad (t284 D).property.rev (t285 D).property (t303 D).property rfl
theorem f342 : Fact (t284 D).val (t408 D).val :=
  Fact.hex (f341 D) (f335 D) (t374 D).property (t393 D).property (t408 D).property 213895 3 true rfl
theorem f343 : Fact (t284 D).val (t266 D).val :=
  Fact.quad (t284 D).property.rev (t267 D).property.rev (t266 D).property rfl
theorem f344 : Fact (t266 D).val (t591 D).val :=
  Fact.quad (f343 D).rev (f342 D) (f331 D) rfl
theorem f345 : Fact (t266 D).val (t247 D).val :=
  Fact.quad (t266 D).property.rev (t248 D).property.rev (t247 D).property rfl
theorem f346 : Fact (t247 D).val (t561 D).val :=
  Fact.quad (f345 D).rev (f344 D) (f330 D) rfl
theorem f347 : Fact (t247 D).val (t229 D).val :=
  Fact.quad (t247 D).property.rev (t230 D).property.rev (t229 D).property rfl
theorem f348 : Fact (t229 D).val (t527 D).val :=
  Fact.quad (f347 D).rev (f346 D) (f329 D) rfl
theorem f349 : Fact (t229 D).val (t210 D).val :=
  Fact.quad (t229 D).property.rev (t211 D).property.rev (t210 D).property rfl
theorem f350 : Fact (t210 D).val (t559 D).val :=
  Fact.quad (f349 D).rev (f348 D) (f328 D) rfl
theorem f351 : Fact (t210 D).val (t192 D).val :=
  Fact.quad (t210 D).property.rev (t193 D).property.rev (t192 D).property rfl
theorem f352 : Fact (t192 D).val (t589 D).val :=
  Fact.quad (f351 D).rev (f350 D) (f327 D) rfl
theorem f353 : Fact (t192 D).val (t175 D).val :=
  Fact.quad (t192 D).property.rev (t176 D).property.rev (t175 D).property rfl
theorem f354 : Fact (t175 D).val (t556 D).val :=
  Fact.quad (f353 D).rev (f352 D) (f326 D) rfl
theorem f355 : Fact (t175 D).val (t158 D).val :=
  Fact.quad (t175 D).property.rev (t159 D).property.rev (t158 D).property rfl
theorem f356 : Fact (t158 D).val (t524 D).val :=
  Fact.quad (f355 D).rev (f354 D) (f325 D) rfl
theorem f357 : Fact (t143 D).val (t158 D).val :=
  Fact.quad (t143 D).property.rev (t144 D).property (t158 D).property rfl
theorem f358 : Fact (t143 D).val (t558 D).val :=
  Fact.quad (f357 D) (f356 D) (f324 D).rev rfl
theorem f359 : Fact (t143 D).val (t124 D).val :=
  Fact.quad (t143 D).property.rev (t125 D).property.rev (t124 D).property rfl
theorem f360 : Fact (t423 D).val (t424 D).val :=
  Fact.tri (t423 D).property.rev (t424 D).property rfl
theorem f361 : Fact (t423 D).val (t440 D).val :=
  Fact.quad (t423 D).property.rev (t425 D).property (t440 D).property rfl
theorem f362 : Fact (t428 D).val (t376 D).val :=
  Fact.hex (t428 D).property.rev (t411 D).property.rev (t395 D).property.rev (t377 D).property.rev (t376 D).property 212560 4 false rfl
theorem f363 : Fact (t459 D).val (t357 D).val :=
  Fact.tri (t459 D).property.rev (f339 D).rev rfl
theorem f364 : Fact (t459 D).val (t423 D).val :=
  Fact.quad (t459 D).property.rev (t439 D).property.rev (f360 D).rev rfl
theorem f365 : Fact (t459 D).val (t428 D).val :=
  Fact.quad (f363 D) (f340 D) (f362 D).rev rfl
theorem f366 : Fact (t428 D).val (t440 D).val :=
  Fact.quad (f365 D).rev (f364 D) (f361 D) rfl
theorem f367 : Fact (t139 D).val (t124 D).val :=
  Fact.hex (t139 D).property.rev (t122 D).property.rev (t110 D).property.rev (t111 D).property (t124 D).property 212560 4 false rfl
theorem f368 : Fact (t156 D).val (t139 D).val :=
  Fact.quad (t156 D).property.rev (t140 D).property.rev (t139 D).property rfl
theorem f369 : Fact (t156 D).val (t526 D).val :=
  Fact.hex (f368 D) (f367 D) (f359 D).rev (f358 D) (t558 D).property.rev 200976 3 true rfl
theorem f370 : Fact (t446 D).val (t428 D).val :=
  Fact.quad (t446 D).property.rev (t429 D).property.rev (t428 D).property rfl
theorem f371 : Fact (t446 D).val (t440 D).val :=
  Fact.tri (f370 D) (f366 D) rfl
theorem f372 : Fact (t446 D).val (t441 D).val :=
  Fact.quad (f371 D) (t440 D).property.rev (t441 D).property rfl
theorem f373 : Fact (t446 D).val (t156 D).val :=
  Fact.quad (f372 D) (f318 D) (f369 D).rev rfl
theorem f374 : Fact (t429 D).val (t140 D).val :=
  Fact.quad (t446 D).property (f373 D) (t156 D).property.rev rfl
theorem f375 : Fact (t206 D).val (t224 D).val :=
  Fact.quad (t206 D).property.rev (t207 D).property (t224 D).property rfl
theorem f376 : Fact (t394 D).val (t444 D).val :=
  Fact.quad (t410 D).property (t427 D).property (t444 D).property rfl
theorem f377 : Fact (t155 D).val (t206 D).val :=
  Fact.quad (t173 D).property (t189 D).property (t206 D).property rfl
theorem f378 : Fact (t673 D).val (t650 D).val :=
  Fact.quad (t673 D).property.rev (f240 D) (t650 D).property rfl
theorem f379 : Fact (t769 D).val (t757 D).val :=
  Fact.quad (t769 D).property.rev (t758 D).property.rev (t757 D).property rfl
theorem f380 : Fact (t587 D).val (t553 D).val :=
  Fact.quad (t587 D).property.rev (t555 D).property.rev (t553 D).property rfl
theorem f381 : Fact (t587 D).val (t638 D).val :=
  Fact.quad (f380 D) (f242 D) (t638 D).property rfl
theorem f382 : Fact (t695 D).val (t673 D).val :=
  Fact.quad (t695 D).property.rev (f243 D) (t673 D).property rfl
theorem f383 : Fact (t695 D).val (t638 D).val :=
  Fact.quad (t695 D).property.rev (f244 D) (t638 D).property rfl
theorem f384 : Fact (t496 D).val (t426 D).val :=
  Fact.quad (t496 D).property.rev (t463 D).property.rev (t443 D).property.rev rfl
theorem f385 : Fact (t496 D).val (t394 D).val :=
  Fact.quad (f384 D) (t426 D).property.rev (t410 D).property.rev rfl
theorem f386 : Fact (t496 D).val (t395 D).val :=
  Fact.quad (f385 D) (t394 D).property.rev (t395 D).property rfl
theorem f387 : Fact (t407 D).val (t390 D).val :=
  Fact.quad (t407 D).property.rev (t392 D).property.rev (t390 D).property rfl
theorem f388 : Fact (t407 D).val (t155 D).val :=
  Fact.quad (t407 D).property.rev (f68 D) (t173 D).property.rev rfl
theorem f389 : Fact (t407 D).val (t417 D).val :=
  Fact.quad (f387 D) (f248 D) (t417 D).property rfl
theorem f390 : Fact (t417 D).val (t137 D).val :=
  Fact.quad (f389 D).rev (f388 D) (t155 D).property.rev rfl
theorem f391 : Fact (t434 D).val (t417 D).val :=
  Fact.quad (t434 D).property.rev (f249 D) (t417 D).property rfl
theorem f392 : Fact (t434 D).val (t121 D).val :=
  Fact.quad (f391 D) (f390 D) (t137 D).property.rev rfl
theorem f393 : Fact (t434 D).val (t599 D).val :=
  Fact.quad (t434 D).property.rev (f250 D) (t599 D).property rfl
theorem f394 : Fact (t599 D).val (t109 D).val :=
  Fact.quad (f393 D).rev (f392 D) (t121 D).property.rev rfl
theorem f395 : Fact (t599 D).val (t110 D).val :=
  Fact.quad (f394 D) (t109 D).property.rev (t110 D).property rfl
theorem f396 : Fact (t691 D).val (t669 D).val :=
  Fact.quad (t691 D).property.rev (f251 D) (t669 D).property rfl
theorem f397 : Fact (t691 D).val (t599 D).val :=
  Fact.quad (t691 D).property.rev (f252 D) (t599 D).property rfl
theorem f398 : Fact (t563 D).val (t496 D).val :=
  Fact.quad (t563 D).property.rev (f89 D) (t496 D).property rfl
theorem f399 : Fact (t563 D).val (t411 D).val :=
  Fact.quad (f398 D) (f386 D) (t411 D).property rfl
theorem f400 : Fact (t138 D).val (t599 D).val :=
  Fact.quad (t138 D).property.rev (t122 D).property.rev (f395 D).rev rfl
theorem f401 : Fact (t592 D).val (t563 D).val :=
  Fact.quad (t592 D).property.rev (f91 D) (t563 D).property rfl
theorem f402 : Fact (t592 D).val (t429 D).val :=
  Fact.quad (f401 D) (f399 D) (t429 D).property rfl
theorem f403 : Fact (t592 D).val (t799 D).val :=
  Fact.quad (t592 D).property.rev (f92 D) (t799 D).property rfl
theorem f404 : Fact (t799 D).val (t140 D).val :=
  Fact.quad (f403 D).rev (f402 D) (f374 D) rfl
theorem f405 : Fact (t799 D).val (t769 D).val :=
  Fact.quad (t799 D).property.rev (f90 D) (t769 D).property rfl
theorem f406 : Fact (t799 D).val (t138 D).val :=
  Fact.quad (f404 D) (t140 D).property.rev (t138 D).property rfl
theorem f407 : Fact (t669 D).val (t769 D).val :=
  Fact.hex (f396 D).rev (f397 D) (f400 D).rev (f406 D).rev (f405 D) 94369 3 false rfl
theorem f408 : Fact (t672 D).val (t650 D).val :=
  Fact.quad (t672 D).property.rev (f245 D) (t650 D).property rfl
theorem f409 : Fact (t672 D).val (t669 D).val :=
  Fact.quad (t672 D).property.rev (f246 D) (t669 D).property rfl
theorem f410 : Fact (t197 D).val (t179 D).val :=
  Fact.quad (t197 D).property.rev (t180 D).property.rev (t179 D).property rfl
theorem f411 : Fact (t197 D).val (t146 D).val :=
  Fact.quad (f410 D) (f308 D) (t146 D).property rfl
theorem f412 : Fact (t197 D).val (t327 D).val :=
  Fact.quad (t197 D).property.rev (f218 D) (t327 D).property rfl
theorem f413 : Fact (t691 D).val (t120 D).val :=
  Fact.quad (f397 D) (f394 D) (t120 D).property rfl
theorem f414 : Fact (t694 D).val (t671 D).val :=
  Fact.quad (t694 D).property.rev (f378 D) (t671 D).property rfl
theorem f415 : Fact (t781 D).val (t769 D).val :=
  Fact.quad (t781 D).property.rev (t768 D).property.rev (f379 D).rev rfl
theorem f416 : Fact (t616 D).val (t587 D).val :=
  Fact.quad (t616 D).property.rev (t588 D).property.rev (t587 D).property rfl
theorem f417 : Fact (t616 D).val (t660 D).val :=
  Fact.quad (f416 D) (f381 D) (t660 D).property rfl
theorem f418 : Fact (t714 D).val (t694 D).val :=
  Fact.quad (t714 D).property.rev (f382 D) (t694 D).property rfl
theorem f419 : Fact (t714 D).val (t660 D).val :=
  Fact.quad (t714 D).property.rev (f383 D) (t660 D).property rfl
theorem f420 : Fact (t345 D).val (t327 D).val :=
  Fact.quad (t345 D).property.rev (t328 D).property.rev (t327 D).property rfl
theorem f421 : Fact (t345 D).val (t361 D).val :=
  Fact.quad (t345 D).property.rev (f222 D) (t361 D).property rfl
theorem f422 : Fact (t690 D).val (t781 D).val :=
  Fact.quad (t690 D).property.rev (f407 D) (f415 D).rev rfl
theorem f423 : Fact (t693 D).val (t671 D).val :=
  Fact.quad (t693 D).property.rev (f408 D) (t671 D).property rfl
theorem f424 : Fact (t693 D).val (t690 D).val :=
  Fact.quad (t693 D).property.rev (f409 D) (t690 D).property rfl
theorem f425 : Fact (t380 D).val (t361 D).val :=
  Fact.quad (t380 D).property.rev (t362 D).property.rev (t361 D).property rfl
theorem f426 : Fact (t240 D).val (t224 D).val :=
  Fact.quad (t240 D).property.rev (t225 D).property.rev (t224 D).property rfl
theorem f427 : Fact (t257 D).val (t240 D).val :=
  Fact.quad (t257 D).property.rev (t241 D).property.rev (t240 D).property rfl
theorem f428 : Fact (t178 D).val (t345 D).val :=
  Fact.hex (t178 D).property.rev (t160 D).property.rev (f411 D).rev (f412 D) (f420 D).rev 253395 4 false rfl
theorem f429 : Fact (t153 D).val (t690 D).val :=
  Fact.hex (t153 D).property.rev (t136 D).property.rev (f413 D).rev (f396 D) (t690 D).property 253395 4 false rfl
theorem f430 : Fact (t223 D).val (t239 D).val :=
  Fact.quad (t223 D).property.rev (f375 D) (t239 D).property rfl
theorem f431 : Fact (t466 D).val (t394 D).val :=
  Fact.tri (t466 D).property.rev (f376 D).rev rfl
theorem f432 : Fact (t466 D).val (t377 D).val :=
  Fact.tri (f431 D) (t394 D).property.rev rfl
theorem f433 : Fact (t54 D).val (t47 D).val :=
  Fact.quad (t54 D).property.rev (t48 D).property.rev (t47 D).property rfl
theorem f434 : Fact (t172 D).val (t223 D).val :=
  Fact.quad (t172 D).property.rev (f377 D) (t223 D).property rfl
theorem f435 : Fact (t172 D).val (t154 D).val :=
  Fact.quad (t172 D).property.rev (t155 D).property.rev (t154 D).property rfl
theorem f436 : Fact (t101 D).val (t113 D).val :=
  Fact.tri (t101 D).property.rev (f295 D).rev rfl
theorem f437 : Fact (t145 D).val (t146 D).val :=
  Fact.tri (t145 D).property.rev (t146 D).property rfl
theorem f438 : Fact (t145 D).val (t177 D).val :=
  Fact.quad (f437 D) (t160 D).property (t177 D).property rfl
theorem f439 : Fact (t145 D).val (t101 D).val :=
  Fact.quad (t145 D).property.rev (t126 D).property.rev (f436 D).rev rfl
theorem f440 : Fact (t101 D).val (t195 D).val :=
  Fact.quad (f439 D).rev (f438 D) (t195 D).property rfl
theorem f441 : Fact (t93 D).val (t109 D).val :=
  Fact.tri (t100 D).property (t109 D).property rfl
theorem f442 : Fact (t135 D).val (t152 D).val :=
  Fact.quad (t135 D).property.rev (t136 D).property (t152 D).property rfl
theorem f443 : Fact (t135 D).val (t93 D).val :=
  Fact.quad (t135 D).property.rev (t120 D).property.rev (f441 D).rev rfl
theorem f444 : Fact (t93 D).val (t169 D).val :=
  Fact.quad (f443 D).rev (f442 D) (t169 D).property rfl
theorem f445 : Fact (t93 D).val (t101 D).val :=
  Fact.quad (t93 D).property.rev (f279 D) (t101 D).property rfl
theorem f446 : Fact (t76 D).val (t68 D).val :=
  Fact.tri (t76 D).property.rev (f296 D).rev rfl
theorem f447 : Fact (t76 D).val (t54 D).val :=
  Fact.quad (f446 D) (f302 D) (t54 D).property rfl
theorem f448 : Fact (t80 D).val (t93 D).val :=
  Fact.quad (t80 D).property.rev (f281 D) (t93 D).property rfl
theorem f449 : Fact (t80 D).val (t121 D).val :=
  Fact.quad (f448 D) (f441 D) (t121 D).property rfl
theorem f450 : Fact (t80 D).val (t154 D).val :=
  Fact.quad (f449 D) (t137 D).property (t154 D).property rfl
theorem f451 : Fact (t80 D).val (t76 D).val :=
  Fact.quad (t80 D).property.rev (f282 D) (t76 D).property rfl
theorem f452 : Fact (t302 D).val (t320 D).val :=
  Fact.quad (t302 D).property.rev (t304 D).property (t320 D).property rfl
theorem f453 : Fact (t32 D).val (t34 D).val :=
  Fact.tri (t32 D).property.rev (f303 D).rev rfl
theorem f454 : Fact (t32 D).val (t47 D).val :=
  Fact.quad (f453 D) (f304 D) (t47 D).property rfl
theorem f455 : Fact (t32 D).val (t24 D).val :=
  Fact.quad (t32 D).property.rev (f283 D) (t24 D).property rfl
theorem f456 : Fact (t338 D).val (t320 D).val :=
  Fact.quad (t338 D).property.rev (t322 D).property.rev (t320 D).property rfl
theorem f457 : Fact (t502 D).val (t466 D).val :=
  Fact.quad (t502 D).property.rev (t467 D).property.rev (t466 D).property rfl
theorem f458 : Fact (t502 D).val (t358 D).val :=
  Fact.quad (f457 D) (f432 D) (t377 D).property.rev rfl
theorem f459 : Fact (t356 D).val (t338 D).val :=
  Fact.quad (t356 D).property.rev (t340 D).property.rev (t338 D).property rfl
theorem f460 : Fact (t356 D).val (t502 D).val :=
  Fact.quad (t356 D).property.rev (t358 D).property (f458 D).rev rfl
theorem f461 : Fact (t60 D).val (t32 D).val :=
  Fact.quad (t60 D).property.rev (f433 D) (f454 D).rev rfl
theorem f462 : Fact (t238 D).val (t172 D).val :=
  Fact.tri (t238 D).property.rev (f434 D).rev rfl
theorem f463 : Fact (t238 D).val (t171 D).val :=
  Fact.quad (f462 D) (f435 D) (t171 D).property rfl
theorem f464 : Fact (t213 D).val (t101 D).val :=
  Fact.tri (t213 D).property.rev (f440 D).rev rfl
theorem f465 : Fact (t123 D).val (t93 D).val :=
  Fact.quad (t123 D).property.rev (t111 D).property.rev (t100 D).property.rev rfl
theorem f466 : Fact (t123 D).val (t169 D).val :=
  Fact.tri (f465 D) (f444 D) rfl
theorem f467 : Fact (t123 D).val (t213 D).val :=
  Fact.quad (f465 D) (f445 D) (f464 D).rev rfl
theorem f468 : Fact (t79 D).val (t60 D).val :=
  Fact.quad (t79 D).property.rev (f447 D) (t60 D).property rfl
theorem f469 : Fact (t83 D).val (t171 D).val :=
  Fact.quad (t83 D).property.rev (f450 D) (t171 D).property rfl
theorem f470 : Fact (t83 D).val (t79 D).val :=
  Fact.quad (t83 D).property.rev (f451 D) (t79 D).property rfl
theorem f471 : Fact (t142 D).val (t123 D).val :=
  Fact.quad (t142 D).property.rev (t125 D).property.rev (t123 D).property rfl
theorem f472 : Fact (t142 D).val (t157 D).val :=
  Fact.quad (t142 D).property.rev (t144 D).property (t157 D).property rfl
theorem f473 : Fact (t174 D).val (t157 D).val :=
  Fact.quad (t174 D).property.rev (t159 D).property.rev (t157 D).property rfl
theorem f474 : Fact (t191 D).val (t174 D).val :=
  Fact.quad (t191 D).property.rev (t176 D).property.rev (t174 D).property rfl
theorem f475 : Fact (t209 D).val (t191 D).val :=
  Fact.quad (t209 D).property.rev (t193 D).property.rev (t191 D).property rfl
theorem f476 : Fact (t228 D).val (t209 D).val :=
  Fact.quad (t228 D).property.rev (t211 D).property.rev (t209 D).property rfl
theorem f477 : Fact (t246 D).val (t228 D).val :=
  Fact.quad (t246 D).property.rev (t230 D).property.rev (t228 D).property rfl
theorem f478 : Fact (t265 D).val (t246 D).val :=
  Fact.quad (t265 D).property.rev (t248 D).property.rev (t246 D).property rfl
theorem f479 : Fact (t283 D).val (t302 D).val :=
  Fact.quad (t283 D).property.rev (t285 D).property (t302 D).property rfl
theorem f480 : Fact (t283 D).val (t265 D).val :=
  Fact.quad (t283 D).property.rev (t267 D).property.rev (t265 D).property rfl
theorem f481 : Fact (t713 D).val (t692 D).val :=
  Fact.quad (t713 D).property.rev (f414 D) (t692 D).property rfl
theorem f482 : Fact (t678 D).val (t629 D).val :=
  Fact.tri (t678 D).property.rev (t655 D).property.rev rfl
theorem f483 : Fact (t632 D).val (t606 D).val :=
  Fact.quad (t632 D).property.rev (t608 D).property.rev (t606 D).property rfl
theorem f484 : Fact (t632 D).val (t678 D).val :=
  Fact.quad (f483 D) (t629 D).property (f482 D).rev rfl
theorem f485 : Fact (t797 D).val (t781 D).val :=
  Fact.quad (t797 D).property.rev (t782 D).property.rev (t781 D).property rfl
theorem f486 : Fact (t710 D).val (t797 D).val :=
  Fact.quad (t710 D).property.rev (f422 D) (f485 D).rev rfl
theorem f487 : Fact (t712 D).val (t692 D).val :=
  Fact.quad (t712 D).property.rev (f423 D) (t692 D).property rfl
theorem f488 : Fact (t712 D).val (t711 D).val :=
  Fact.tri (f487 D) (t711 D).property rfl
theorem f489 : Fact (t712 D).val (t710 D).val :=
  Fact.quad (t712 D).property.rev (f424 D) (t710 D).property rfl
theorem f490 : Fact (t711 D).val (t797 D).val :=
  Fact.quad (f488 D).rev (f489 D) (f486 D) rfl
theorem f491 : Fact (t640 D).val (t616 D).val :=
  Fact.quad (t640 D).property.rev (t617 D).property.rev (t616 D).property rfl
theorem f492 : Fact (t640 D).val (t681 D).val :=
  Fact.quad (f491 D) (f417 D) (t681 D).property rfl
theorem f493 : Fact (t728 D).val (t713 D).val :=
  Fact.quad (t728 D).property.rev (f418 D) (t713 D).property rfl
theorem f494 : Fact (t728 D).val (t711 D).val :=
  Fact.quad (f493 D) (f481 D) (t711 D).property rfl
theorem f495 : Fact (t728 D).val (t797 D).val :=
  Fact.tri (f494 D) (f490 D) rfl
theorem f496 : Fact (t728 D).val (t681 D).val :=
  Fact.quad (t728 D).property.rev (f419 D) (t681 D).property rfl
theorem f497 : Fact (t654 D).val (t677 D).val :=
  Fact.quad (t654 D).property.rev (t655 D).property (t677 D).property rfl
theorem f498 : Fact (t630 D).val (t606 D).val :=
  Fact.quad (t630 D).property.rev (t607 D).property.rev (t606 D).property rfl
theorem f499 : Fact (t630 D).val (t654 D).val :=
  Fact.quad (f498 D) (t629 D).property (t654 D).property rfl
theorem f500 : Fact (t363 D).val (t379 D).val :=
  Fact.quad (t363 D).property.rev (f421 D) (t379 D).property rfl
theorem f501 : Fact (t676 D).val (t677 D).val :=
  Fact.tri (t676 D).property.rev (t677 D).property rfl
theorem f502 : Fact (t698 D).val (t676 D).val :=
  Fact.quad (t698 D).property.rev (t678 D).property.rev (t676 D).property rfl
theorem f503 : Fact (t657 D).val (t632 D).val :=
  Fact.quad (t657 D).property.rev (t633 D).property.rev (t632 D).property rfl
theorem f504 : Fact (t657 D).val (t698 D).val :=
  Fact.quad (f503 D) (f484 D) (t698 D).property rfl
theorem f505 : Fact (t734 D).val (t805 D).val :=
  Fact.hex (t751 D).property (t764 D).property (t775 D).property (t791 D).property (t805 D).property 203192 0 false rfl
theorem f506 : Fact (t752 D).val (t734 D).val :=
  Fact.quad (t752 D).property.rev (t735 D).property.rev (t734 D).property rfl
theorem f507 : Fact (t752 D).val (t750 D).val :=
  Fact.quad (t752 D).property.rev (f127 D) (t750 D).property rfl
theorem f508 : Fact (t750 D).val (t805 D).val :=
  Fact.quad (f507 D).rev (f506 D) (f505 D) rfl
theorem f509 : Fact (t750 D).val (t731 D).val :=
  Fact.quad (t750 D).property.rev (t733 D).property.rev (t731 D).property rfl
theorem f510 : Fact (t731 D).val (t791 D).val :=
  Fact.quad (f509 D).rev (f508 D) (t805 D).property.rev rfl
theorem f511 : Fact (t731 D).val (t790 D).val :=
  Fact.quad (f510 D) (t791 D).property.rev (t790 D).property rfl
theorem f512 : Fact (t763 D).val (t774 D).val :=
  Fact.quad (t763 D).property.rev (t764 D).property (t774 D).property rfl
theorem f513 : Fact (t789 D).val (t790 D).val :=
  Fact.tri (t789 D).property.rev (t790 D).property rfl
theorem f514 : Fact (t789 D).val (t774 D).val :=
  Fact.quad (t789 D).property.rev (t775 D).property.rev (t774 D).property rfl
theorem f515 : Fact (t789 D).val (t816 D).val :=
  Fact.quad (f513 D) (t804 D).property (t816 D).property rfl
theorem f516 : Fact (t816 D).val (t774 D).val :=
  Fact.tri (f515 D).rev (f514 D) rfl
theorem f517 : Fact (t749 D).val (t731 D).val :=
  Fact.quad (t749 D).property.rev (t732 D).property.rev (t731 D).property rfl
theorem f518 : Fact (t749 D).val (t762 D).val :=
  Fact.quad (f517 D) (t748 D).property (t762 D).property rfl
theorem f519 : Fact (t396 D).val (t380 D).val :=
  Fact.quad (t396 D).property.rev (t381 D).property.rev (t380 D).property rfl
theorem f520 : Fact (t396 D).val (t379 D).val :=
  Fact.quad (f519 D) (f425 D) (t379 D).property rfl
theorem f521 : Fact (t196 D).val (t177 D).val :=
  Fact.quad (t196 D).property.rev (t178 D).property.rev (t177 D).property rfl
theorem f522 : Fact (t196 D).val (t363 D).val :=
  Fact.quad (t196 D).property.rev (f428 D) (t363 D).property rfl
theorem f523 : Fact (t170 D).val (t152 D).val :=
  Fact.quad (t170 D).property.rev (t153 D).property.rev (t152 D).property rfl
theorem f524 : Fact (t170 D).val (t710 D).val :=
  Fact.quad (t170 D).property.rev (f429 D) (t710 D).property rfl
theorem f525 : Fact (t430 D).val (t196 D).val :=
  Fact.hex (t430 D).property.rev (t413 D).property.rev (f520 D) (f500 D).rev (f522 D).rev 212560 3 false rfl
theorem f526 : Fact (t824 D).val (t170 D).val :=
  Fact.hex (t824 D).property.rev (t818 D).property.rev (t811 D).property.rev (f486 D).rev (f524 D).rev 212560 3 false rfl
theorem f527 : Fact (t194 D).val (t196 D).val :=
  Fact.tri (t194 D).property.rev (f521 D).rev rfl
theorem f528 : Fact (t194 D).val (t212 D).val :=
  Fact.quad (t194 D).property.rev (t195 D).property (t212 D).property rfl
theorem f529 : Fact (t168 D).val (t170 D).val :=
  Fact.tri (t168 D).property.rev (f523 D).rev rfl
theorem f530 : Fact (t168 D).val (t187 D).val :=
  Fact.quad (t168 D).property.rev (t169 D).property (t187 D).property rfl
theorem f531 : Fact (t447 D).val (t194 D).val :=
  Fact.quad (t447 D).property.rev (f525 D) (f527 D).rev rfl
theorem f532 : Fact (t447 D).val (t212 D).val :=
  Fact.tri (f531 D) (f528 D) rfl
theorem f533 : Fact (t828 D).val (t168 D).val :=
  Fact.quad (t828 D).property.rev (f526 D) (f529 D).rev rfl
theorem f534 : Fact (t828 D).val (t187 D).val :=
  Fact.tri (f533 D) (f530 D) rfl
theorem f535 : Fact (t231 D).val (t212 D).val :=
  Fact.quad (t231 D).property.rev (t213 D).property.rev (t212 D).property rfl
theorem f536 : Fact (t141 D).val (t187 D).val :=
  Fact.quad (t141 D).property.rev (f466 D) (t187 D).property rfl
theorem f537 : Fact (t141 D).val (t231 D).val :=
  Fact.quad (t141 D).property.rev (f467 D) (t231 D).property rfl
theorem f538 : Fact (t470 D).val (t231 D).val :=
  Fact.quad (t470 D).property.rev (f532 D) (f535 D).rev rfl
theorem f539 : Fact (t832 D).val (t141 D).val :=
  Fact.quad (t832 D).property.rev (f534 D) (f536 D).rev rfl
theorem f540 : Fact (t832 D).val (t470 D).val :=
  Fact.quad (f539 D) (f537 D) (f538 D).rev rfl
theorem f541 : Fact (t828 D).val (t447 D).val :=
  Fact.quad (t832 D).property (f540 D) (t470 D).property.rev rfl
theorem f542 : Fact (t824 D).val (t430 D).val :=
  Fact.quad (t828 D).property (f541 D) (t447 D).property.rev rfl
theorem f543 : Fact (t818 D).val (t413 D).val :=
  Fact.quad (t824 D).property (f542 D) (t430 D).property.rev rfl
theorem f544 : Fact (t811 D).val (t396 D).val :=
  Fact.quad (t818 D).property (f543 D) (t413 D).property.rev rfl
theorem f545 : Fact (t661 D).val (t640 D).val :=
  Fact.quad (t661 D).property.rev (t641 D).property.rev (t640 D).property rfl
theorem f546 : Fact (t661 D).val (t734 D).val :=
  Fact.quad (t661 D).property.rev (f133 D) (t734 D).property rfl
theorem f547 : Fact (t661 D).val (t703 D).val :=
  Fact.quad (f545 D) (f492 D) (t703 D).property rfl
theorem f548 : Fact (t703 D).val (t751 D).val :=
  Fact.quad (f547 D).rev (f546 D) (t751 D).property rfl
theorem f549 : Fact (t745 D).val (t703 D).val :=
  Fact.quad (t745 D).property.rev (f496 D) (t703 D).property rfl
theorem f550 : Fact (t745 D).val (t763 D).val :=
  Fact.quad (f549 D) (f548 D) (t763 D).property rfl
theorem f551 : Fact (t745 D).val (t811 D).val :=
  Fact.quad (t745 D).property.rev (f495 D) (t811 D).property rfl
theorem f552 : Fact (t745 D).val (t788 D).val :=
  Fact.quad (f550 D) (f512 D) (t788 D).property rfl
theorem f553 : Fact (t788 D).val (t396 D).val :=
  Fact.quad (f552 D).rev (f551 D) (f544 D) rfl
theorem f554 : Fact (t788 D).val (t414 D).val :=
  Fact.tri (f553 D) (t414 D).property rfl
theorem f555 : Fact (t823 D).val (t788 D).val :=
  Fact.quad (t823 D).property.rev (f516 D) (t788 D).property rfl
theorem f556 : Fact (t823 D).val (t432 D).val :=
  Fact.quad (f555 D) (f554 D) (t432 D).property rfl
theorem f557 : Fact (t656 D).val (t630 D).val :=
  Fact.quad (t656 D).property.rev (t631 D).property.rev (t630 D).property rfl
theorem f558 : Fact (t656 D).val (t749 D).val :=
  Fact.quad (t656 D).property.rev (f137 D) (t749 D).property rfl
theorem f559 : Fact (t656 D).val (t675 D).val :=
  Fact.quad (f557 D) (f499 D) (t675 D).property rfl
theorem f560 : Fact (t675 D).val (t762 D).val :=
  Fact.quad (f559 D).rev (f558 D) (f518 D) rfl
theorem f561 : Fact (t675 D).val (t697 D).val :=
  Fact.quad (t675 D).property.rev (f497 D) (t697 D).property rfl
theorem f562 : Fact (t431 D).val (t413 D).val :=
  Fact.quad (t431 D).property.rev (t414 D).property.rev (t413 D).property rfl
theorem f563 : Fact (t449 D).val (t431 D).val :=
  Fact.quad (t449 D).property.rev (t432 D).property.rev (t431 D).property rfl
theorem f564 : Fact (t815 D).val (t449 D).val :=
  Fact.hex (t815 D).property.rev (t816 D).property (t823 D).property (f556 D) (t449 D).property 230666 2 false rfl
theorem f565 : Fact (t761 D).val (t716 D).val :=
  Fact.hex (t761 D).property.rev (t762 D).property (f560 D).rev (f561 D) (t716 D).property 230666 2 false rfl
theorem f566 : Fact (t803 D).val (t815 D).val :=
  Fact.quad (t803 D).property.rev (t804 D).property (t815 D).property rfl
theorem f567 : Fact (t747 D).val (t761 D).val :=
  Fact.quad (t747 D).property.rev (t748 D).property (t761 D).property rfl
theorem f568 : Fact (t747 D).val (t803 D).val :=
  Fact.quad (t747 D).property.rev (f511 D) (t803 D).property rfl
theorem f569 : Fact (t256 D).val (t239 D).val :=
  Fact.quad (t256 D).property.rev (f426 D) (t239 D).property rfl
theorem f570 : Fact (t348 D).val (t330 D).val :=
  Fact.quad (t348 D).property.rev (t332 D).property.rev (t330 D).property rfl
theorem f571 : Fact (t274 D).val (t257 D).val :=
  Fact.quad (t274 D).property.rev (t258 D).property.rev (t257 D).property rfl
theorem f572 : Fact (t274 D).val (t256 D).val :=
  Fact.quad (f571 D) (f427 D) (t256 D).property rfl
theorem f573 : Fact (t274 D).val (t348 D).val :=
  Fact.quad (t274 D).property.rev (f141 D) (t348 D).property rfl
theorem f574 : Fact (t347 D).val (t330 D).val :=
  Fact.quad (t347 D).property.rev (t331 D).property.rev (t330 D).property rfl
theorem f575 : Fact (t717 D).val (t696 D).val :=
  Fact.quad (t717 D).property.rev (f502 D) (t696 D).property rfl
theorem f576 : Fact (t679 D).val (t657 D).val :=
  Fact.quad (t679 D).property.rev (t658 D).property.rev (t657 D).property rfl
theorem f577 : Fact (t679 D).val (t347 D).val :=
  Fact.quad (t679 D).property.rev (f147 D) (t347 D).property rfl
theorem f578 : Fact (t679 D).val (t717 D).val :=
  Fact.quad (f576 D) (f504 D) (t717 D).property rfl
theorem f579 : Fact (t448 D).val (t430 D).val :=
  Fact.quad (t448 D).property.rev (f562 D) (t430 D).property rfl
theorem f580 : Fact (t472 D).val (t448 D).val :=
  Fact.quad (t472 D).property.rev (f563 D) (t448 D).property rfl
theorem f581 : Fact (t729 D).val (t696 D).val :=
  Fact.hex (t729 D).property.rev (t716 D).property.rev (t697 D).property.rev (f501 D).rev (t696 D).property 212560 3 false rfl
theorem f582 : Fact (t822 D).val (t472 D).val :=
  Fact.quad (t822 D).property.rev (f564 D) (t472 D).property rfl
theorem f583 : Fact (t773 D).val (t729 D).val :=
  Fact.quad (t773 D).property.rev (f565 D) (t729 D).property rfl
theorem f584 : Fact (t814 D).val (t822 D).val :=
  Fact.quad (t814 D).property.rev (f566 D) (t822 D).property rfl
theorem f585 : Fact (t760 D).val (t773 D).val :=
  Fact.quad (t760 D).property.rev (f567 D) (t773 D).property rfl
theorem f586 : Fact (t760 D).val (t814 D).val :=
  Fact.quad (t760 D).property.rev (f568 D) (t814 D).property rfl
theorem f587 : Fact (t756 D).val (t797 D).val :=
  Fact.quad (t756 D).property.rev (f272 D) (t797 D).property rfl
theorem f588 : Fact (t739 D).val (t756 D).val :=
  Fact.quad (t739 D).property.rev (f273 D) (t756 D).property rfl
theorem f589 : Fact (t739 D).val (t811 D).val :=
  Fact.quad (f588 D) (f587 D) (t811 D).property rfl
theorem f590 : Fact (t739 D).val (t412 D).val :=
  Fact.quad (f589 D) (f544 D) (t412 D).property rfl
theorem f591 : Fact (t722 D).val (t704 D).val :=
  Fact.quad (t722 D).property.rev (f274 D) (t704 D).property rfl
theorem f592 : Fact (t722 D).val (t739 D).val :=
  Fact.quad (t722 D).property.rev (f275 D) (t739 D).property rfl
theorem f593 : Fact (t722 D).val (t737 D).val :=
  Fact.quad (f591 D) (t721 D).property (t737 D).property rfl
theorem f594 : Fact (t737 D).val (t412 D).val :=
  Fact.quad (f593 D).rev (f592 D) (f590 D) rfl
theorem f595 : Fact (t802 D).val (t412 D).val :=
  Fact.quad (t802 D).property.rev (f553 D) (t412 D).property rfl
theorem f596 : Fact (t802 D).val (t737 D).val :=
  Fact.tri (f595 D) (f594 D).rev rfl
theorem f597 : Fact (t802 D).val (t738 D).val :=
  Fact.quad (f596 D) (t737 D).property.rev (t738 D).property rfl
theorem f598 : Fact (t682 D).val (t704 D).val :=
  Fact.quad (t682 D).property.rev (f276 D) (t704 D).property rfl
theorem f599 : Fact (t682 D).val (t736 D).val :=
  Fact.quad (f598 D) (t721 D).property (t736 D).property rfl
theorem f600 : Fact (t754 D).val (t736 D).val :=
  Fact.quad (t754 D).property.rev (t738 D).property.rev (t736 D).property rfl
theorem f601 : Fact (t767 D).val (t754 D).val :=
  Fact.quad (t767 D).property.rev (t755 D).property.rev (t754 D).property rfl
theorem f602 : Fact (t622 D).val (t597 D).val :=
  Fact.quad (t622 D).property.rev (t598 D).property.rev (t597 D).property rfl
theorem f603 : Fact (t622 D).val (t682 D).val :=
  Fact.quad (t622 D).property.rev (f277 D) (t682 D).property rfl
theorem f604 : Fact (t622 D).val (t753 D).val :=
  Fact.quad (f603 D) (f599 D) (t753 D).property rfl
theorem f605 : Fact (t647 D).val (t794 D).val :=
  Fact.hex (t647 D).property.rev (f604 D) (t765 D).property (t778 D).property (t794 D).property 203192 0 false rfl
theorem f606 : Fact (t766 D).val (t753 D).val :=
  Fact.quad (t766 D).property.rev (f600 D) (t753 D).property rfl
theorem f607 : Fact (t779 D).val (t795 D).val :=
  Fact.quad (t779 D).property.rev (t780 D).property (t795 D).property rfl
theorem f608 : Fact (t779 D).val (t766 D).val :=
  Fact.quad (t779 D).property.rev (f601 D) (t766 D).property rfl
theorem f609 : Fact (t776 D).val (t777 D).val :=
  Fact.tri (t776 D).property.rev (t777 D).property rfl
theorem f610 : Fact (t776 D).val (t766 D).val :=
  Fact.quad (t776 D).property.rev (t765 D).property.rev (f606 D).rev rfl
theorem f611 : Fact (t776 D).val (t779 D).val :=
  Fact.tri (f610 D) (f608 D).rev rfl
theorem f612 : Fact (t777 D).val (t795 D).val :=
  Fact.quad (f609 D).rev (f611 D) (f607 D) rfl
theorem f613 : Fact (t793 D).val (t777 D).val :=
  Fact.quad (t793 D).property.rev (t778 D).property.rev (t777 D).property rfl
theorem f614 : Fact (t808 D).val (t793 D).val :=
  Fact.quad (t808 D).property.rev (t794 D).property.rev (t793 D).property rfl
theorem f615 : Fact (t668 D).val (t808 D).val :=
  Fact.quad (t668 D).property.rev (f605 D) (t808 D).property rfl
theorem f616 : Fact (t809 D).val (t795 D).val :=
  Fact.quad (t809 D).property.rev (t796 D).property.rev (t795 D).property rfl
theorem f617 : Fact (t792 D).val (t809 D).val :=
  Fact.quad (t792 D).property.rev (f612 D) (f616 D).rev rfl
theorem f618 : Fact (t807 D).val (t792 D).val :=
  Fact.quad (t807 D).property.rev (f613 D) (t792 D).property rfl
theorem f619 : Fact (t645 D).val (t622 D).val :=
  Fact.quad (t645 D).property.rev (t621 D).property.rev (f602 D).rev rfl
theorem f620 : Fact (t667 D).val (t645 D).val :=
  Fact.quad (t667 D).property.rev (t647 D).property.rev (f619 D).rev rfl
theorem f621 : Fact (t688 D).val (t667 D).val :=
  Fact.quad (t688 D).property.rev (t668 D).property.rev (t667 D).property rfl
theorem f622 : Fact (t709 D).val (t688 D).val :=
  Fact.quad (t709 D).property.rev (t689 D).property.rev (t688 D).property rfl
theorem f623 : Fact (t666 D).val (t645 D).val :=
  Fact.quad (t666 D).property.rev (t646 D).property.rev (t645 D).property rfl
theorem f624 : Fact (t687 D).val (t744 D).val :=
  Fact.hex (t687 D).property.rev (f621 D).rev (f622 D).rev (t727 D).property (t744 D).property 253395 2 false rfl
theorem f625 : Fact (t687 D).val (t666 D).val :=
  Fact.quad (t687 D).property.rev (f620 D) (f623 D).rev rfl
theorem f626 : Fact (t255 D).val (t256 D).val :=
  Fact.tri (t255 D).property.rev (f569 D).rev rfl
theorem f627 : Fact (t366 D).val (t346 D).val :=
  Fact.quad (t366 D).property.rev (f570 D) (t346 D).property rfl
theorem f628 : Fact (t293 D).val (t255 D).val :=
  Fact.quad (t293 D).property.rev (f572 D) (f626 D).rev rfl
theorem f629 : Fact (t293 D).val (t366 D).val :=
  Fact.quad (t293 D).property.rev (f573 D) (t366 D).property rfl
theorem f630 : Fact (t365 D).val (t346 D).val :=
  Fact.quad (t365 D).property.rev (f574 D) (t346 D).property rfl
theorem f631 : Fact (t237 D).val (t255 D).val :=
  Fact.quad (t237 D).property.rev (f430 D) (t255 D).property rfl
theorem f632 : Fact (t699 D).val (t365 D).val :=
  Fact.quad (t699 D).property.rev (f577 D) (t365 D).property rfl
theorem f633 : Fact (t699 D).val (t730 D).val :=
  Fact.quad (t699 D).property.rev (f578 D) (t730 D).property rfl
theorem f634 : Fact (t730 D).val (t383 D).val :=
  Fact.quad (f633 D).rev (f632 D) (t383 D).property rfl
theorem f635 : Fact (t730 D).val (t715 D).val :=
  Fact.quad (t730 D).property.rev (f575 D) (t715 D).property rfl
theorem f636 : Fact (t471 D).val (t447 D).val :=
  Fact.quad (t471 D).property.rev (f579 D) (t447 D).property rfl
theorem f637 : Fact (t506 D).val (t471 D).val :=
  Fact.quad (t506 D).property.rev (f580 D) (t471 D).property rfl
theorem f638 : Fact (t746 D).val (t715 D).val :=
  Fact.quad (t746 D).property.rev (f581 D) (t715 D).property rfl
theorem f639 : Fact (t827 D).val (t506 D).val :=
  Fact.quad (t827 D).property.rev (f582 D) (t506 D).property rfl
theorem f640 : Fact (t787 D).val (t746 D).val :=
  Fact.quad (t787 D).property.rev (f583 D) (t746 D).property rfl
theorem f641 : Fact (t787 D).val (t399 D).val :=
  Fact.hex (f640 D) (f638 D) (f635 D).rev (f634 D) (t399 D).property 200976 2 true rfl
theorem f642 : Fact (t821 D).val (t827 D).val :=
  Fact.quad (t821 D).property.rev (f584 D) (t827 D).property rfl
theorem f643 : Fact (t772 D).val (t787 D).val :=
  Fact.quad (t772 D).property.rev (f585 D) (t787 D).property rfl
theorem f644 : Fact (t772 D).val (t821 D).val :=
  Fact.quad (t772 D).property.rev (f586 D) (t821 D).property rfl
theorem f645 : Fact (t14 D).val (t24 D).val :=
  Fact.quad (t14 D).property.rev (f285 D) (t24 D).property rfl
theorem f646 : Fact (t538 D).val (t502 D).val :=
  Fact.quad (t538 D).property.rev (t503 D).property.rev (t502 D).property rfl
theorem f647 : Fact (t538 D).val (t666 D).val :=
  Fact.quad (t538 D).property.rev (f294 D) (t666 D).property rfl
theorem f648 : Fact (t375 D).val (t538 D).val :=
  Fact.quad (t375 D).property.rev (f460 D) (f646 D).rev rfl
theorem f649 : Fact (t375 D).val (t687 D).val :=
  Fact.quad (f648 D) (f647 D) (f625 D).rev rfl
theorem f650 : Fact (t375 D).val (t355 D).val :=
  Fact.quad (t375 D).property.rev (f459 D) (t355 D).property rfl
theorem f651 : Fact (t355 D).val (t744 D).val :=
  Fact.quad (f650 D).rev (f649 D) (f624 D) rfl
theorem f652 : Fact (t355 D).val (t336 D).val :=
  Fact.quad (t355 D).property.rev (f456 D) (t336 D).property rfl
theorem f653 : Fact (t336 D).val (t727 D).val :=
  Fact.quad (f652 D).rev (f651 D) (t744 D).property.rev rfl
theorem f654 : Fact (t398 D).val (t416 D).val :=
  Fact.quad (t398 D).property.rev (t399 D).property (t416 D).property rfl
theorem f655 : Fact (t382 D).val (t364 D).val :=
  Fact.quad (t382 D).property.rev (f630 D) (t364 D).property rfl
theorem f656 : Fact (t382 D).val (t398 D).val :=
  Fact.quad (t382 D).property.rev (t383 D).property (t398 D).property rfl
theorem f657 : Fact (t364 D).val (t416 D).val :=
  Fact.quad (f655 D).rev (f656 D) (f654 D) rfl
theorem f658 : Fact (t384 D).val (t364 D).val :=
  Fact.quad (t384 D).property.rev (f627 D) (t364 D).property rfl
theorem f659 : Fact (t832 D).val (t142 D).val :=
  Fact.quad (f539 D) (t141 D).property.rev (f471 D).rev rfl
theorem f660 : Fact (t470 D).val (t157 D).val :=
  Fact.quad (f540 D).rev (f659 D) (f472 D) rfl
theorem f661 : Fact (t190 D).val (t470 D).val :=
  Fact.quad (t190 D).property.rev (f473 D) (f660 D).rev rfl
theorem f662 : Fact (t190 D).val (t471 D).val :=
  Fact.quad (f661 D) (t470 D).property.rev (f636 D).rev rfl
theorem f663 : Fact (t208 D).val (t190 D).val :=
  Fact.quad (t208 D).property.rev (f474 D) (t190 D).property rfl
theorem f664 : Fact (t208 D).val (t506 D).val :=
  Fact.quad (f663 D) (f662 D) (f637 D).rev rfl
theorem f665 : Fact (t227 D).val (t208 D).val :=
  Fact.quad (t227 D).property.rev (f475 D) (t208 D).property rfl
theorem f666 : Fact (t227 D).val (t827 D).val :=
  Fact.quad (f665 D) (f664 D) (f639 D).rev rfl
theorem f667 : Fact (t801 D).val (t416 D).val :=
  Fact.quad (t801 D).property.rev (f641 D) (t416 D).property rfl
theorem f668 : Fact (t245 D).val (t227 D).val :=
  Fact.quad (t245 D).property.rev (f476 D) (t227 D).property rfl
theorem f669 : Fact (t245 D).val (t821 D).val :=
  Fact.quad (f668 D) (f666 D) (f642 D).rev rfl
theorem f670 : Fact (t264 D).val (t245 D).val :=
  Fact.quad (t264 D).property.rev (f477 D) (t245 D).property rfl
theorem f671 : Fact (t264 D).val (t772 D).val :=
  Fact.quad (f670 D) (f669 D) (f644 D).rev rfl
theorem f672 : Fact (t264 D).val (t801 D).val :=
  Fact.quad (f671 D) (f643 D) (t801 D).property rfl
theorem f673 : Fact (t264 D).val (t364 D).val :=
  Fact.quad (f672 D) (f667 D) (f657 D).rev rfl
theorem f674 : Fact (t282 D).val (t264 D).val :=
  Fact.quad (t282 D).property.rev (f478 D) (t264 D).property rfl
theorem f675 : Fact (t282 D).val (t384 D).val :=
  Fact.quad (f674 D) (f673 D) (f658 D).rev rfl
theorem f676 : Fact (t301 D).val (t319 D).val :=
  Fact.quad (t301 D).property.rev (f479 D) (t319 D).property rfl
theorem f677 : Fact (t301 D).val (t282 D).val :=
  Fact.quad (t301 D).property.rev (f480 D) (t282 D).property rfl
theorem f678 : Fact (t319 D).val (t384 D).val :=
  Fact.quad (f676 D).rev (f677 D) (f675 D) rfl
theorem f679 : Fact (t319 D).val (t293 D).val :=
  Fact.quad (f678 D) (t384 D).property.rev (f629 D).rev rfl
theorem f680 : Fact (t319 D).val (t336 D).val :=
  Fact.quad (t319 D).property.rev (f452 D) (t336 D).property rfl
theorem f681 : Fact (t336 D).val (t255 D).val :=
  Fact.quad (f680 D).rev (f679 D) (f628 D) rfl
theorem f682 : Fact (t3 D).val (t14 D).val :=
  Fact.quad (t3 D).property.rev (f286 D) (t14 D).property rfl
theorem f683 : Fact (t40 D).val (t14 D).val :=
  Fact.quad (t40 D).property.rev (f455 D) (f645 D).rev rfl
theorem f684 : Fact (t66 D).val (t40 D).val :=
  Fact.quad (t66 D).property.rev (f461 D) (t40 D).property rfl
theorem f685 : Fact (t254 D).val (t237 D).val :=
  Fact.quad (t254 D).property.rev (t238 D).property.rev (t237 D).property rfl
theorem f686 : Fact (t254 D).val (t336 D).val :=
  Fact.quad (f685 D) (f631 D) (f681 D).rev rfl
theorem f687 : Fact (t254 D).val (t188 D).val :=
  Fact.quad (t254 D).property.rev (f463 D) (t188 D).property rfl
theorem f688 : Fact (t82 D).val (t66 D).val :=
  Fact.quad (t82 D).property.rev (f468 D) (t66 D).property rfl
theorem f689 : Fact (t87 D).val (t188 D).val :=
  Fact.quad (t87 D).property.rev (f469 D) (t188 D).property rfl
theorem f690 : Fact (t87 D).val (t82 D).val :=
  Fact.quad (t87 D).property.rev (f470 D) (t82 D).property rfl
theorem f691 : Fact (t18 D).val (t40 D).val :=
  Fact.tri (t18 D).property.rev (f683 D).rev rfl
theorem f692 : Fact (t18 D).val (t66 D).val :=
  Fact.tri (f691 D) (f684 D).rev rfl
theorem f693 : Fact (t352 D).val (t254 D).val :=
  Fact.tri (t352 D).property.rev (f686 D).rev rfl
theorem f694 : Fact (t352 D).val (t205 D).val :=
  Fact.quad (f693 D) (f687 D) (t205 D).property rfl
theorem f695 : Fact (t86 D).val (t18 D).val :=
  Fact.quad (t86 D).property.rev (f688 D) (f692 D).rev rfl
theorem f696 : Fact (t92 D).val (t205 D).val :=
  Fact.quad (t92 D).property.rev (f689 D) (t205 D).property rfl
theorem f697 : Fact (t92 D).val (t86 D).val :=
  Fact.quad (t92 D).property.rev (f690 D) (t86 D).property rfl
theorem f698 : Fact (t7 D).val (t18 D).val :=
  Fact.quad (t7 D).property.rev (f682 D) (t18 D).property rfl
theorem f699 : Fact (t7 D).val (t86 D).val :=
  Fact.tri (f698 D) (f695 D).rev rfl
theorem f700 : Fact (t222 D).val (t92 D).val :=
  Fact.tri (t222 D).property.rev (f696 D).rev rfl
theorem f701 : Fact (t222 D).val (t7 D).val :=
  Fact.quad (f700 D) (f697 D) (f699 D).rev rfl
theorem f702 : Fact (t301 D).val (t352 D).val :=
  Fact.quad (f676 D) (f680 D) (t352 D).property rfl
theorem f703 : Fact (t301 D).val (t222 D).val :=
  Fact.quad (f702 D) (f694 D) (t222 D).property rfl
theorem f704 : Fact (t282 D).val (t7 D).val :=
  Fact.quad (f677 D).rev (f703 D) (f701 D) rfl
theorem f705 : Fact (t384 D).val (t3 D).val :=
  Fact.quad (f675 D).rev (f704 D) (t7 D).property.rev rfl
theorem f706 : Fact (t384 D).val (t0 D) :=
  Fact.quad (f705 D) (t3 D).property.rev (t1 D).property.rev rfl
theorem f707 : Fact (t384 D).val (t5 D).val :=
  Fact.quad (f706 D) (t2 D).property (t5 D).property rfl
theorem f708 : Fact (t319 D).val (t709 D).val :=
  Fact.quad (f680 D) (f653 D) (t727 D).property.rev rfl
theorem f709 : Fact (t319 D).val (t689 D).val :=
  Fact.tri (f708 D) (t709 D).property.rev rfl
theorem f710 : Fact (t689 D).val (t5 D).val :=
  Fact.quad (f709 D).rev (f678 D) (f707 D) rfl
theorem f711 : Fact (t5 D).val (t808 D).val :=
  Fact.quad (f710 D).rev (t689 D).property.rev (f615 D) rfl
theorem f712 : Fact (t5 D).val (t9 D).val :=
  Fact.quad (t5 D).property.rev (t6 D).property (t9 D).property rfl
theorem f713 : Fact (t5 D).val (t807 D).val :=
  Fact.quad (f711 D) (f614 D) (t807 D).property rfl
theorem f714 : Fact (t282 D).val (t801 D).val :=
  Fact.tri (f674 D) (f672 D) rfl
theorem f715 : Fact (t384 D).val (t416 D).val :=
  Fact.quad (f675 D).rev (f714 D) (f667 D) rfl
theorem f716 : Fact (t416 D).val (t9 D).val :=
  Fact.quad (f715 D).rev (f707 D) (f712 D) rfl
theorem f717 : Fact (t806 D).val (t817 D).val :=
  Fact.quad (t806 D).property.rev (f617 D) (t817 D).property rfl
theorem f718 : Fact (t364 D).val (t807 D).val :=
  Fact.quad (f658 D).rev (f707 D) (f713 D) rfl
theorem f719 : Fact (t364 D).val (t806 D).val :=
  Fact.quad (f718 D) (f618 D) (t806 D).property rfl
theorem f720 : Fact (t245 D).val (t806 D).val :=
  Fact.quad (f670 D).rev (f673 D) (f719 D) rfl
theorem f721 : Fact (t227 D).val (t817 D).val :=
  Fact.quad (f668 D).rev (f720 D) (f717 D) rfl
theorem f722 : Fact (t801 D).val (t227 D).val :=
  Fact.quad (f672 D).rev (f670 D) (f668 D) rfl
theorem f723 : Fact (t416 D).val (t817 D).val :=
  Fact.quad (f667 D).rev (f722 D) (f721 D) rfl
theorem f724 : Fact (t9 D).val (t809 D).val :=
  Fact.quad (f716 D).rev (f723 D) (t817 D).property.rev rfl
theorem f725 : Fact (t9 D).val (t810 D).val :=
  Fact.quad (f724 D) (t809 D).property.rev (t810 D).property rfl
theorem f726 : Fact (t474 D).val (t509 D).val :=
  Fact.quad (t474 D).property.rev (t477 D).property (t509 D).property rfl
theorem f727 : Fact (t508 D).val (t474 D).val :=
  Fact.quad (t508 D).property.rev (t476 D).property.rev (t474 D).property rfl
theorem f728 : Fact (t98 D).val (t107 D).val :=
  Fact.quad (t98 D).property.rev (t99 D).property (t107 D).property rfl
theorem f729 : Fact (t90 D).val (t98 D).val :=
  Fact.quad (t90 D).property.rev (t91 D).property (t98 D).property rfl
theorem f730 : Fact (t90 D).val (t94 D).val :=
  Fact.hex (t90 D).property.rev (t85 D).property.rev (t84 D).property (t89 D).property (t94 D).property 230666 8 true rfl
theorem f731 : Fact (t105 D).val (t117 D).val :=
  Fact.quad (t105 D).property.rev (f728 D) (t117 D).property rfl
theorem f732 : Fact (t102 D).val (t94 D).val :=
  Fact.quad (t102 D).property.rev (t96 D).property.rev (t94 D).property rfl
theorem f733 : Fact (t97 D).val (t105 D).val :=
  Fact.quad (t97 D).property.rev (f729 D) (t105 D).property rfl
theorem f734 : Fact (t97 D).val (t102 D).val :=
  Fact.quad (t97 D).property.rev (f730 D) (f732 D).rev rfl
theorem f735 : Fact (t116 D).val (t132 D).val :=
  Fact.quad (t116 D).property.rev (f731 D) (t132 D).property rfl
theorem f736 : Fact (t112 D).val (t102 D).val :=
  Fact.quad (t112 D).property.rev (t103 D).property.rev (t102 D).property rfl
theorem f737 : Fact (t104 D).val (t116 D).val :=
  Fact.quad (t104 D).property.rev (f733 D) (t116 D).property rfl
theorem f738 : Fact (t104 D).val (t112 D).val :=
  Fact.quad (t104 D).property.rev (f734 D) (f736 D).rev rfl
theorem f739 : Fact (t221 D).val (t165 D).val :=
  Fact.quad (t221 D).property.rev (t204 D).property.rev (t185 D).property.rev rfl
theorem f740 : Fact (t130 D).val (t149 D).val :=
  Fact.quad (t130 D).property.rev (f735 D) (t149 D).property rfl
theorem f741 : Fact (t130 D).val (t221 D).val :=
  Fact.quad (f740 D) (t165 D).property (f739 D).rev rfl
theorem f742 : Fact (t127 D).val (t112 D).val :=
  Fact.quad (t127 D).property.rev (t114 D).property.rev (t112 D).property rfl
theorem f743 : Fact (t115 D).val (t130 D).val :=
  Fact.quad (t115 D).property.rev (f737 D) (t130 D).property rfl
theorem f744 : Fact (t115 D).val (t127 D).val :=
  Fact.quad (t115 D).property.rev (f738 D) (f742 D).rev rfl
theorem f745 : Fact (t161 D).val (t129 D).val :=
  Fact.tri (t161 D).property.rev (t147 D).property.rev rfl
theorem f746 : Fact (t161 D).val (t127 D).val :=
  Fact.quad (f745 D) (t129 D).property.rev (t127 D).property rfl
theorem f747 : Fact (t181 D).val (t161 D).val :=
  Fact.quad (t181 D).property.rev (t163 D).property.rev (t161 D).property rfl
theorem f748 : Fact (t181 D).val (t115 D).val :=
  Fact.quad (f747 D) (f746 D) (f744 D).rev rfl
theorem f749 : Fact (t181 D).val (t199 D).val :=
  Fact.quad (t181 D).property.rev (t183 D).property (t199 D).property rfl
theorem f750 : Fact (t199 D).val (t130 D).val :=
  Fact.quad (f749 D).rev (f748 D) (f743 D) rfl
theorem f751 : Fact (t199 D).val (t215 D).val :=
  Fact.quad (t199 D).property.rev (t201 D).property (t215 D).property rfl
theorem f752 : Fact (t215 D).val (t221 D).val :=
  Fact.quad (f751 D).rev (f750 D) (f741 D) rfl
theorem f753 : Fact (t215 D).val (t204 D).val :=
  Fact.tri (f752 D) (t221 D).property.rev rfl
theorem f754 : Fact (t220 D).val (t203 D).val :=
  Fact.quad (t220 D).property.rev (t204 D).property.rev (t203 D).property rfl
theorem f755 : Fact (t232 D).val (t215 D).val :=
  Fact.quad (t232 D).property.rev (t216 D).property.rev (t215 D).property rfl
theorem f756 : Fact (t232 D).val (t220 D).val :=
  Fact.quad (f755 D) (f753 D) (t220 D).property rfl
theorem f757 : Fact (t305 D).val (t286 D).val :=
  Fact.quad (t305 D).property.rev (f231 D) (t286 D).property rfl
theorem f758 : Fact (t268 D).val (t232 D).val :=
  Fact.quad (t268 D).property.rev (f232 D) (t232 D).property rfl
theorem f759 : Fact (t268 D).val (t286 D).val :=
  Fact.quad (t268 D).property.rev (f233 D) (t286 D).property rfl
theorem f760 : Fact (t323 D).val (t305 D).val :=
  Fact.quad (t323 D).property.rev (f234 D) (t305 D).property rfl
theorem f761 : Fact (t323 D).val (t341 D).val :=
  Fact.quad (t323 D).property.rev (f235 D) (t341 D).property rfl
theorem f762 : Fact (t359 D).val (t341 D).val :=
  Fact.quad (t359 D).property.rev (f236 D) (t341 D).property rfl
theorem f763 : Fact (t378 D).val (t359 D).val :=
  Fact.quad (t378 D).property.rev (f237 D) (t359 D).property rfl
theorem f764 : Fact (t541 D).val (t509 D).val :=
  Fact.quad (t541 D).property.rev (t510 D).property.rev (t509 D).property rfl
theorem f765 : Fact (t541 D).val (t378 D).val :=
  Fact.quad (t541 D).property.rev (f238 D) (t378 D).property rfl
theorem f766 : Fact (t106 D).val (t107 D).val :=
  Fact.tri (t106 D).property.rev (t107 D).property rfl
theorem f767 : Fact (t118 D).val (t106 D).val :=
  Fact.quad (t118 D).property.rev (t108 D).property.rev (t106 D).property rfl
theorem f768 : Fact (t134 D).val (t118 D).val :=
  Fact.quad (t134 D).property.rev (t119 D).property.rev (t118 D).property rfl
theorem f769 : Fact (t134 D).val (t73 D).val :=
  Fact.hex (t134 D).property.rev (f206 D).rev (t78 D).property.rev (t75 D).property.rev (t73 D).property 197378 8 true rfl
theorem f770 : Fact (t10 D).val (t17 D).val :=
  Fact.quad (t10 D).property.rev (t13 D).property (t17 D).property rfl
theorem f771 : Fact (t28 D).val (t10 D).val :=
  Fact.quad (t28 D).property.rev (t22 D).property.rev (f770 D).rev rfl
theorem f772 : Fact (t37 D).val (t28 D).val :=
  Fact.quad (t37 D).property.rev (t29 D).property.rev (t28 D).property rfl
theorem f773 : Fact (t131 D).val (t106 D).val :=
  Fact.quad (t131 D).property.rev (t117 D).property.rev (f766 D).rev rfl
theorem f774 : Fact (t133 D).val (t131 D).val :=
  Fact.quad (t133 D).property.rev (f767 D) (f773 D).rev rfl
theorem f775 : Fact (t71 D).val (t73 D).val :=
  Fact.quad (t71 D).property.rev (t72 D).property (t73 D).property rfl
theorem f776 : Fact (t151 D).val (t133 D).val :=
  Fact.quad (t151 D).property.rev (f768 D) (t133 D).property rfl
theorem f777 : Fact (t151 D).val (t71 D).val :=
  Fact.quad (t151 D).property.rev (f769 D) (f775 D).rev rfl
theorem f778 : Fact (t25 D).val (t19 D).val :=
  Fact.quad (t25 D).property.rev (t21 D).property.rev (t19 D).property rfl
theorem f779 : Fact (t30 D).val (t25 D).val :=
  Fact.quad (t30 D).property.rev (t23 D).property.rev (f778 D).rev rfl
theorem f780 : Fact (t39 D).val (t30 D).val :=
  Fact.quad (t39 D).property.rev (t31 D).property.rev (t30 D).property rfl
theorem f781 : Fact (t15 D).val (t10 D).val :=
  Fact.quad (t15 D).property.rev (t12 D).property.rev (t10 D).property rfl
theorem f782 : Fact (t15 D).val (t19 D).val :=
  Fact.quad (t15 D).property.rev (t16 D).property (t19 D).property rfl
theorem f783 : Fact (t36 D).val (t15 D).val :=
  Fact.quad (t36 D).property.rev (f771 D) (f781 D).rev rfl
theorem f784 : Fact (t36 D).val (t23 D).val :=
  Fact.quad (f783 D) (f782 D) (t23 D).property rfl
theorem f785 : Fact (t44 D).val (t36 D).val :=
  Fact.quad (t44 D).property.rev (f772 D) (t36 D).property rfl
theorem f786 : Fact (t44 D).val (t31 D).val :=
  Fact.quad (f785 D) (f784 D) (t31 D).property rfl
theorem f787 : Fact (t148 D).val (t131 D).val :=
  Fact.quad (t148 D).property.rev (t132 D).property.rev (t131 D).property rfl
theorem f788 : Fact (t150 D).val (t148 D).val :=
  Fact.quad (t150 D).property.rev (f774 D) (f787 D).rev rfl
theorem f789 : Fact (t67 D).val (t71 D).val :=
  Fact.quad (t67 D).property.rev (t69 D).property (t71 D).property rfl
theorem f790 : Fact (t167 D).val (t150 D).val :=
  Fact.quad (t167 D).property.rev (f776 D) (t150 D).property rfl
theorem f791 : Fact (t167 D).val (t67 D).val :=
  Fact.quad (t167 D).property.rev (f777 D) (f789 D).rev rfl
theorem f792 : Fact (t33 D).val (t25 D).val :=
  Fact.quad (t33 D).property.rev (t27 D).property.rev (t25 D).property rfl
theorem f793 : Fact (t33 D).val (t41 D).val :=
  Fact.quad (t33 D).property.rev (t35 D).property (t41 D).property rfl
theorem f794 : Fact (t38 D).val (t33 D).val :=
  Fact.quad (t38 D).property.rev (f779 D) (f792 D).rev rfl
theorem f795 : Fact (t38 D).val (t46 D).val :=
  Fact.quad (f794 D) (f793 D) (t46 D).property rfl
theorem f796 : Fact (t45 D).val (t38 D).val :=
  Fact.quad (t45 D).property.rev (f780 D) (t38 D).property rfl
theorem f797 : Fact (t45 D).val (t53 D).val :=
  Fact.quad (f796 D) (f795 D) (t53 D).property rfl
theorem f798 : Fact (t49 D).val (t41 D).val :=
  Fact.quad (t49 D).property.rev (t43 D).property.rev (t41 D).property rfl
theorem f799 : Fact (t52 D).val (t49 D).val :=
  Fact.quad (t52 D).property.rev (t46 D).property.rev (f798 D).rev rfl
theorem f800 : Fact (t59 D).val (t52 D).val :=
  Fact.quad (t59 D).property.rev (t53 D).property.rev (t52 D).property rfl
theorem f801 : Fact (t55 D).val (t49 D).val :=
  Fact.quad (t55 D).property.rev (t51 D).property.rev (t49 D).property rfl
theorem f802 : Fact (t58 D).val (t55 D).val :=
  Fact.quad (t58 D).property.rev (f799 D) (f801 D).rev rfl
theorem f803 : Fact (t64 D).val (t58 D).val :=
  Fact.quad (t64 D).property.rev (f800 D) (t58 D).property rfl
theorem f804 : Fact (t184 D).val (t202 D).val :=
  Fact.quad (t184 D).property.rev (t185 D).property (t202 D).property rfl
theorem f805 : Fact (t235 D).val (t184 D).val :=
  Fact.quad (t235 D).property.rev (t218 D).property.rev (f804 D).rev rfl
theorem f806 : Fact (t70 D).val (t64 D).val :=
  Fact.quad (t70 D).property.rev (t65 D).property.rev (t64 D).property rfl
theorem f807 : Fact (t164 D).val (t148 D).val :=
  Fact.quad (t164 D).property.rev (t149 D).property.rev (t148 D).property rfl
theorem f808 : Fact (t164 D).val (t184 D).val :=
  Fact.quad (t164 D).property.rev (t165 D).property (t184 D).property rfl
theorem f809 : Fact (t166 D).val (t164 D).val :=
  Fact.quad (t166 D).property.rev (f788 D) (f807 D).rev rfl
theorem f810 : Fact (t166 D).val (t235 D).val :=
  Fact.quad (f809 D) (f808 D) (f805 D).rev rfl
theorem f811 : Fact (t61 D).val (t67 D).val :=
  Fact.quad (t61 D).property.rev (t63 D).property (t67 D).property rfl
theorem f812 : Fact (t61 D).val (t55 D).val :=
  Fact.quad (t61 D).property.rev (t57 D).property.rev (t55 D).property rfl
theorem f813 : Fact (t186 D).val (t61 D).val :=
  Fact.quad (t186 D).property.rev (f791 D) (f811 D).rev rfl
theorem f814 : Fact (t186 D).val (t58 D).val :=
  Fact.quad (f813 D) (f812 D) (f802 D).rev rfl
theorem f815 : Fact (t186 D).val (t166 D).val :=
  Fact.quad (t186 D).property.rev (f790 D) (t166 D).property rfl
theorem f816 : Fact (t70 D).val (t235 D).val :=
  Fact.hex (f806 D) (f803 D) (f814 D).rev (f815 D) (f810 D) 256986 1 false rfl
theorem f817 : Fact (t65 D).val (t218 D).val :=
  Fact.quad (t70 D).property (f816 D) (t235 D).property.rev rfl
theorem f818 : Fact (t251 D).val (t202 D).val :=
  Fact.hex (t251 D).property.rev (t236 D).property.rev (t219 D).property.rev (t203 D).property.rev (t202 D).property 197378 7 false rfl
theorem f819 : Fact (t234 D).val (t251 D).val :=
  Fact.quad (t234 D).property.rev (t218 D).property.rev (f818 D).rev rfl
theorem f820 : Fact (t271 D).val (t251 D).val :=
  Fact.quad (t271 D).property.rev (t253 D).property.rev (t251 D).property rfl
theorem f821 : Fact (t311 D).val (t271 D).val :=
  Fact.quad (t311 D).property.rev (f148 D) (t271 D).property rfl
theorem f822 : Fact (t311 D).val (t234 D).val :=
  Fact.quad (f821 D) (f820 D) (f819 D).rev rfl
theorem f823 : Fact (t311 D).val (t65 D).val :=
  Fact.quad (f822 D) (t234 D).property.rev (f817 D).rev rfl

theorem row0 : Trip (t0 D) (t508 D).val (t329 D).val (t0 D) (t508 D).val (t329 D).val :=
  beginTrip (t0 D) (t508 D).val (t329 D).val rfl
theorem row1 : Trip (t0 D) (t508 D).val (t329 D).val (t2 D).val (t474 D).val (t312 D).val :=
  Trip.more (row0 D) (t2 D).property (f727 D) (t329 D).property.rev rfl
theorem row2 : Trip (t0 D) (t508 D).val (t329 D).val (t6 D).val (t509 D).val (t292 D).val :=
  Trip.more (row1 D) (t6 D).property (f726 D) (t312 D).property.rev rfl
theorem row3 : Trip (t0 D) (t508 D).val (t329 D).val (t9 D).val (t541 D).val (t311 D).val :=
  Trip.more (row2 D) (t9 D).property (f764 D).rev (t311 D).property rfl
theorem row4 : Trip (t0 D) (t508 D).val (t329 D).val (t810 D).val (t378 D).val (t65 D).val :=
  Trip.more (row3 D) (f725 D) (f765 D) (f823 D) rfl
theorem row5 : Trip (t0 D) (t508 D).val (t329 D).val (t796 D).val (t359 D).val (t59 D).val :=
  Trip.more (row4 D) (t810 D).property.rev (f763 D) (t65 D).property.rev rfl
theorem row6 : Trip (t0 D) (t508 D).val (t329 D).val (t780 D).val (t341 D).val (t53 D).val :=
  Trip.more (row5 D) (t796 D).property.rev (f762 D) (t59 D).property.rev rfl
theorem row7 : Trip (t0 D) (t508 D).val (t329 D).val (t767 D).val (t323 D).val (t45 D).val :=
  Trip.more (row6 D) (t780 D).property.rev (f761 D).rev (f797 D).rev rfl
theorem row8 : Trip (t0 D) (t508 D).val (t329 D).val (t755 D).val (t305 D).val (t39 D).val :=
  Trip.more (row7 D) (t767 D).property.rev (f760 D) (t45 D).property.rev rfl
theorem row9 : Trip (t0 D) (t508 D).val (t329 D).val (t738 D).val (t286 D).val (t31 D).val :=
  Trip.more (row8 D) (t755 D).property.rev (f757 D) (t39 D).property.rev rfl
theorem row10 : Trip (t0 D) (t508 D).val (t329 D).val (t802 D).val (t268 D).val (t44 D).val :=
  Trip.more (row9 D) (f597 D).rev (f759 D).rev (f786 D).rev rfl
theorem row11 : Trip (t0 D) (t508 D).val (t329 D).val (t788 D).val (t232 D).val (t37 D).val :=
  Trip.more (row10 D) (t802 D).property.rev (f758 D) (t44 D).property.rev rfl
theorem row12 : Trip (t0 D) (t508 D).val (t329 D).val (t396 D).val (t220 D).val (t29 D).val :=
  Trip.more (row11 D) (f553 D) (f756 D) (t37 D).property.rev rfl
theorem row13 : Trip (t0 D) (t508 D).val (t329 D).val (t381 D).val (t203 D).val (t22 D).val :=
  Trip.more (row12 D) (t396 D).property.rev (f754 D) (t29 D).property.rev rfl
theorem row14 : Trip (t0 D) (t508 D).val (t329 D).val (t397 D).val (t219 D).val (t17 D).val :=
  Trip.more (row13 D) (t397 D).property (t219 D).property (t22 D).property.rev rfl
theorem row15 : Trip (t0 D) (t508 D).val (t329 D).val (t415 D).val (t236 D).val (t13 D).val :=
  Trip.more (row14 D) (t415 D).property (t236 D).property (t17 D).property.rev rfl
theorem row16 : Trip (t0 D) (t508 D).val (t329 D).val (t433 D).val (t252 D).val (t8 D).val :=
  Trip.more (row15 D) (t433 D).property (t252 D).property (t13 D).property.rev rfl
theorem row17 : Trip (t0 D) (t508 D).val (t329 D).val (t451 D).val (t272 D).val (t4 D).val :=
  Trip.more (row16 D) (t451 D).property (f149 D).rev (t8 D).property.rev rfl
theorem row18 : Trip (t0 D) (t508 D).val (t329 D).val (t476 D).val (t290 D).val (t1 D).val :=
  Trip.more (row17 D) (t476 D).property (t290 D).property (t4 D).property.rev rfl
theorem row19 : Trip (t0 D) (t508 D).val (t329 D).val (t508 D).val (t329 D).val (t0 D) :=
  Trip.more (row18 D) (t508 D).property (f154 D).rev (t1 D).property.rev rfl

theorem upper (D : Dial d) : ContinuousTo d T8 := finish (row19 D)

end Nine.Certificate
end
end Circuit

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution (d : ℕ) (_hd : 3 ≤ d) : ContinuousTo d T8 := by
  obtain ⟨D⟩ := Circuit.Dial.exists_dial d
  exact Circuit.Nine.Certificate.upper D
