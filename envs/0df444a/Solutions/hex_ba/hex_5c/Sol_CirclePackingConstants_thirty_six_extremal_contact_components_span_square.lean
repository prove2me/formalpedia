-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_extremal_contact_components_span_square
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:38:15.665458+00:00
-- url     : https://prove2.me/submissions/47fb7d64-789a-4465-8033-f2f4503b4085

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace CirclePackingConstants.SpanningContacts

variable {n : ℕ}

def axis (a : Bool) (z : Point) : ℝ := if a then z.1 else z.2

def put (a : Bool) (z : Point) (u : ℝ) : Point :=
  if a then (u,z.2) else (z.1,u)

@[simp] theorem axis_put (a : Bool) (z : Point) (u : ℝ) :
    axis a (put a z u)=u := by cases a <;> rfl

@[simp] theorem other_put (a : Bool) (z : Point) (u : ℝ) :
    axis (!a) (put a z u)=axis (!a) z := by cases a <;> rfl

@[simp] theorem unchanged (a : Bool) (z : Point) : put a z (axis a z)=z := by
  cases a <;> rfl

theorem decompose (a : Bool) (z w : Point) :
    sqDist z w=(axis a z-axis a w)^2+(axis (!a) z-axis (!a) w)^2 := by
  cases a <;> simp [axis,sqDist,add_comm]

def InBox (p : Fin n → Point) := ∀ i a, axis a (p i) ∈ Icc (0:ℝ) 1
def Feasible (s : ℝ) (p : Fin n → Point) :=
  InBox p ∧ ∀ i j, i≠j → s^2 ≤ sqDist (p i) (p j)
def Edge (s : ℝ) (p : Fin n → Point) (i j : Fin n) :=
  i≠j ∧ sqDist (p i) (p j)=s^2
noncomputable def edges (s : ℝ) (p : Fin n → Point) : Finset (Fin n × Fin n) := by
  classical exact Finset.univ.filter fun ij => Edge s p ij.1 ij.2
@[simp] theorem mem_edges (s : ℝ) (p : Fin n → Point) (ij : Fin n × Fin n) :
    ij ∈ edges s p ↔ Edge s p ij.1 ij.2 := by classical simp [edges]

def Fewest (s : ℝ) (p : Fin n → Point) :=
  ∀ q : Fin n → Point, Feasible s q → (edges s p).card ≤ (edges s q).card

theorem choose_fewest {s : ℝ} {p : Fin n → Point} (hp : Feasible s p) :
    ∃ q : Fin n → Point, Feasible s q ∧ Fewest s q := by
  classical
  let P (k : ℕ) := ∃ q : Fin n → Point, Feasible s q ∧ (edges s q).card=k
  have ex : ∃ k, P k := ⟨_,p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec ex
  refine ⟨q,hq,fun r hr => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨r,hr,rfl⟩

private def stretch (a : Bool) (U : Fin n → Prop) [DecidablePred U] (c : ℝ)
    (p : Fin n → Point) (t : ℝ) (i : Fin n) : Point :=
  if U i then put a (p i) (axis a (p i)+t*(axis a (p i)-c)) else p i

private theorem safe_coordinate (x c : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (fixed : x=0 ∨ x=1 → x=c) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t*(x-c) ∈ Icc (0:ℝ) 1 := by
  by_cases wall : x=0 ∨ x=1
  · have same := fixed wall
    filter_upwards with t
    simpa [← same] using hx
  · have inside : x ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1 (fun h => wall (.inl h.symm)),
       lt_of_le_of_ne hx.2 (fun h => wall (.inr h))⟩
    have cont : Continuous (fun t : ℝ => x+t*(x-c)) := by fun_prop
    have start : (fun t : ℝ => x+t*(x-c)) 0 ∈ Ioo (0:ℝ) 1 := by simpa
    filter_upwards [cont.continuousAt (isOpen_Ioo.mem_nhds start)] with t h
    exact ⟨h.1.le,h.2.le⟩

private theorem distance_stretch {s : ℝ} (p : Fin n → Point) (a : Bool)
    (U : Fin n → Prop) [DecidablePred U] (c t : ℝ) (i j : Fin n)
    (inside : U i) (inside' : U j) (touch : Edge s p i j) :
    sqDist (stretch a U c p t i) (stretch a U c p t j) =
    s^2 + (2*t+t^2)*(axis a (p i)-axis a (p j))^2 := by
  have start := (decompose a (p i) (p j)).symm.trans touch.2
  rw [decompose a]
  simp only [stretch,if_pos inside,if_pos inside',axis_put,other_put]
  rw [← start]
  ring

/-- A union of contact components containing an edge with nonzero projection
    must reach both supporting sides in that direction in a contact-minimal packing. -/
theorem touches_both {s : ℝ} {p : Fin n → Point} (hp : Feasible s p) (minimal : Fewest s p)
    (a : Bool) (U : Fin n → Prop) (closed : ∀ i j, Edge s p i j → (U i ↔ U j))
    {i j : Fin n} (hij : Edge s p i j) (ui : U i)
    (varies : axis a (p i) ≠ axis a (p j)) :
    (∃ k, U k ∧ axis a (p k)=0) ∧ (∃ k, U k ∧ axis a (p k)=1) := by
  classical
  by_contra missing
  let c : ℝ := if ∃ k, U k ∧ axis a (p k)=1 then 1 else 0
  have fixed (k : Fin n) (uk : U k) (wall : axis a (p k)=0 ∨ axis a (p k)=1) :
      axis a (p k)=c := by
    dsimp only [c]
    split_ifs with one
    · rcases wall with h | h
      · exact (missing ⟨⟨k,uk,h⟩,one⟩).elim
      · exact h
    · rcases wall with h | h
      · exact h
      · exact (one ⟨k,uk,h⟩).elim
  let q := stretch a U c p
  have base (k) : q 0 k=p k := by simp [q,stretch]
  have boxed : ∀ᶠ t : ℝ in 𝓝 0, InBox (q t) := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro b
    by_cases inU : U k
    · by_cases same : b=a
      · subst b
        simpa [q,stretch,inU] using safe_coordinate _ c (hp.1 k a) (fixed k inU)
      · have eq : b=(!a) := by cases b <;> cases a <;> simp_all
        apply Filter.Eventually.of_forall
        intro t
        simpa [eq,q,stretch,inU] using hp.1 k (!a)
    · exact Filter.Eventually.of_forall fun t => by simpa [q,stretch,inU] using hp.1 k b
  have keep : ∀ᶠ t : ℝ in 𝓝 0, ∀ k l, k≠l → ¬Edge s p k l →
      s^2 < sqDist (q t k) (q t l) := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro l
    by_cases good : k≠l ∧ ¬Edge s p k l
    · have strict : s^2 < sqDist (p k) (p l) :=
        lt_of_le_of_ne (hp.2 k l good.1) (fun h => good.2 ⟨good.1,h.symm⟩)
      have cont : Continuous (fun t : ℝ => sqDist (q t k) (q t l)) := by
        unfold q stretch put sqDist axis
        split_ifs <;> fun_prop
      have start : (fun t : ℝ => sqDist (q t k) (q t l)) 0 ∈ Ioi (s^2) := by
        simpa only [base,mem_Ioi] using strict
      filter_upwards [cont.continuousAt (isOpen_Ioi.mem_nhds start)] with t h
      exact fun _ _ => h
    · exact Filter.Eventually.of_forall fun _ ne inactive => (good ⟨ne,inactive⟩).elim
  obtain ⟨ε,pos,ball⟩ := Metric.eventually_nhds_iff.mp (boxed.and keep)
  let t := ε/2
  have ht : 0< t := by dsimp [t]; positivity
  have ht' : dist t 0<ε := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith
  obtain ⟨hbox,hinactive⟩ := ball ht'
  have nonneg : 0 < 2*t+t^2 := by positivity
  have qual : Feasible s (q t) := by
    refine ⟨hbox,?_⟩
    intro k l ne
    by_cases touch : Edge s p k l
    · by_cases tag : U k
      · rw [show q=stretch a U c p from rfl,distance_stretch p a U c t k l tag ((closed _ _ touch).mp tag) touch]
        exact le_add_of_nonneg_right (by positivity)
      · have no : ¬U l := fun h => tag ((closed _ _ touch).mpr h)
        simpa [q,stretch,tag,no,touch.2]
    · exact (hinactive k l ne touch).le
  have sub : edges s (q t) ⊆ edges s p := by
    intro kl hk
    obtain ⟨klne,eq⟩ := (mem_edges _ _ _).mp hk
    apply (mem_edges _ _ _).mpr
    by_contra absent
    exact (ne_of_lt (hinactive kl.1 kl.2 klne absent)) eq.symm
  have sets := Finset.eq_of_subset_of_card_le sub (minimal _ qual)
  have still : (i,j) ∈ edges s (q t) := by rw [sets]; exact (mem_edges _ _ _).mpr hij
  have eq := ((mem_edges _ _ _).mp still).2
  have inc := distance_stretch p a U c t i j ui ((closed _ _ hij).mp ui) hij
  have positive : 0 < (2*t+t^2)*(axis a (p i)-axis a (p j))^2 :=
    mul_pos nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr varies))
  change sqDist (stretch a U c p t i) (stretch a U c p t j)=s^2 at eq
  linarith

abbrev Reach (s : ℝ) (p : Fin n → Point) := Relation.ReflTransGen (Edge s p)

private theorem undirected {s : ℝ} {p : Fin n → Point} {i j} (e : Edge s p i j) :
    Edge s p j i := by
  refine ⟨e.1.symm,?_⟩
  calc
    sqDist (p j) (p i)=sqDist (p i) (p j) := by unfold sqDist; ring
    _ = s^2 := e.2

/-- A connected chain of equal, collinear edges has endpoint displacement
    equal to an integer multiple of the separation. -/
private theorem integral_chain {s : ℝ} {p : Fin n → Point} {root : Fin n} (a : Bool)
    (constant : ∀ i j, Reach s p root i → Edge s p i j → axis a (p i)=axis a (p j))
    {v} (path : Reach s p root v) :
    ∃ z : ℤ, axis (!a) (p v)=axis (!a) (p root)+(z:ℝ)*s := by
  induction path with
  | refl => exact ⟨0,by simp⟩
  | @tail i j path step ih =>
    obtain ⟨z,hz⟩ := ih
    have len := (decompose a (p i) (p j)).symm.trans step.2
    rw [constant i j path step,sub_self,zero_pow (by decide : 2≠0),zero_add] at len
    have factors : ((axis (!a) (p j)-axis (!a) (p i))-s)*
        ((axis (!a) (p j)-axis (!a) (p i))+s)=0 := by nlinarith only [len]
    rcases mul_eq_zero.mp factors with pos | neg
    · refine ⟨z+1,?_⟩
      push_cast
      nlinarith only [hz,pos]
    · refine ⟨z-1,?_⟩
      push_cast
      nlinarith only [hz,neg]

def Spans (s : ℝ) (p : Fin n → Point) (root : Fin n) :=
  ∀ a : Bool, (∃ k, Reach s p root k ∧ axis a (p k)=0) ∧
    (∃ k, Reach s p root k ∧ axis a (p k)=1)

theorem component_spans {s : ℝ} {p : Fin n → Point} (hp : Feasible s p)
    (minimal : Fewest s p) (hs : 0< s) (nonreciprocal : ∀ z : ℤ, (z:ℝ)*s≠1)
    {i j : Fin n} (e : Edge s p i j) : Spans s p i := by
  let U := Reach s p i
  have closed (k l : Fin n) (edge : Edge s p k l) : U k ↔ U l :=
    ⟨fun h => h.tail edge, fun h => h.tail (undirected edge)⟩
  intro a
  by_cases varies : ∃ k l, U k ∧ Edge s p k l ∧ axis a (p k)≠axis a (p l)
  · obtain ⟨k,l,hk,edge,ne⟩ := varies
    exact touches_both hp minimal a U closed edge hk ne
  · have const (k l : Fin n) (hk : U k) (edge : Edge s p k l) :
        axis a (p k)=axis a (p l) := by
      by_contra ne
      exact varies ⟨k,l,hk,edge,ne⟩
    have start : U i := Relation.ReflTransGen.refl
    have ne : axis (!a) (p i)≠axis (!a) (p j) := by
      intro same
      have len := (decompose a (p i) (p j)).symm.trans e.2
      rw [const i j start e,same] at len
      simp at len
      exact (ne_of_gt (sq_pos_of_pos hs)) len.symm
    obtain ⟨⟨bottom,pb,zero⟩,⟨top,pt,one⟩⟩ := touches_both hp minimal (!a) U closed e start ne
    obtain ⟨z,hz⟩ := integral_chain a const pb
    obtain ⟨w,hw⟩ := integral_chain a const pt
    exfalso
    apply nonreciprocal (w-z)
    push_cast
    linarith only [zero,one,hz,hw,mul_sub s (w:ℝ) (z:ℝ),sub_mul (w:ℝ) (z:ℝ) s]

theorem no_reciprocal_between {s : ℝ} (low : 1/5< s) (high : s<1/4) :
    ∀ z : ℤ, (z:ℝ)*s≠1 := by
  intro z
  by_cases small : z≤4
  · have bound : (z:ℝ)≤4 := by exact_mod_cast small
    have pos : 0≤ s := by linarith
    exact ne_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound pos) (by linarith))
  · have big : (5:ℝ)≤ z := by exact_mod_cast (show (5:ℤ)≤ z by omega)
    have pos : 0≤ s := by linarith
    exact ne_of_gt (lt_of_lt_of_le (by linarith : (1:ℝ)<5*s) (mul_le_mul_of_nonneg_right big pos))

private noncomputable def slot (k : ℕ) (x : ℝ) : Fin (k+1) :=
  ⟨min ⌊((k:ℝ)+1)*x⌋₊ k,by omega⟩

private theorem slot_bounds (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((slot k x).val:ℝ) ≤ ((k:ℝ)+1)*x ∧
      ((k:ℝ)+1)*x ≤ ((slot k x).val:ℝ)+1 := by
  have h0 := hx.1
  have h1 := hx.2
  have lo := Nat.floor_le (show 0≤ ((k:ℝ)+1)*x by positivity)
  have hi := Nat.lt_floor_add_one (((k:ℝ)+1)*x)
  unfold slot
  dsimp only
  by_cases small : ⌊((k:ℝ)+1)*x⌋₊≤ k
  · rw [min_eq_left small]
    exact ⟨lo,hi.le⟩
  · rw [min_eq_right (by omega)]
    have least : (k:ℝ)≤ (⌊((k:ℝ)+1)*x⌋₊:ℝ) := by exact_mod_cast (le_of_not_ge small)
    exact ⟨least.trans lo,by nlinarith [mul_nonneg (show 0≤ (k:ℝ) by positivity) (sub_nonneg.mpr h1)]⟩

/-- A five-by-seven rectangular partition puts a pair strictly closer than 1/4. -/
theorem separation_lt_quarter {s : ℝ} {p : Fin 36 → Point} (hp : Feasible s p) :
    s<1/4 := by
  classical
  by_contra! high
  let f (i : Fin 36) := (slot 4 ((p i).1),slot 6 ((p i).2))
  have injective : Function.Injective f := by
    intro i j eq
    by_contra ne
    have one := slot_bounds 4 (hp.1 i true)
    have two := slot_bounds 4 (hp.1 j true)
    have three := slot_bounds 6 (hp.1 i false)
    have four := slot_bounds 6 (hp.1 j false)
    have ex : slot 4 ((p i).1)=slot 4 ((p j).1) := congrArg Prod.fst eq
    have ey : slot 6 ((p i).2)=slot 6 ((p j).2) := congrArg Prod.snd eq
    simp only [axis,if_true,Bool.false_eq_true,if_false] at one two three four
    rw [ex] at one
    rw [ey] at three
    norm_num at one two three four
    have dx : |(p i).1-(p j).1|≤1/5 := abs_le.mpr ⟨by linarith,by linarith⟩
    have dy : |(p i).2-(p j).2|≤1/7 := abs_le.mpr ⟨by linarith,by linarith⟩
    have xx := pow_le_pow_left₀ (abs_nonneg _) dx 2
    have yy := pow_le_pow_left₀ (abs_nonneg _) dy 2
    rw [sq_abs] at xx yy
    have hh := hp.2 i j ne
    unfold sqDist at hh
    nlinarith [sq_nonneg (s-1/4)]
  have count := Fintype.card_le_of_injective f injective
  norm_num [Fintype.card_prod] at count

/-- If the 36-point bound fails, a maximizing configuration with a contact
    component spanning both coordinate directions witnesses the failure. -/
theorem spanning_counterexample (p : Fin 36 → Point) (box : InBox p)
    (far : ∀ i j, i≠j → 1/25 < sqDist (p i) (p j)) :
    ∃ s : ℝ, ∃ q : Fin 36 → Point, 1/5< s ∧ s<1/4 ∧ Feasible s q ∧
      Fewest s q ∧ (∃ i j, Edge s q i j ∧ Spans s q i) ∧
      ∀ r : Fin 36 → Point, InBox r → ∃ i j, i≠j ∧ sqDist (r i) (r j)≤ s^2 := by
  classical
  let pairs : Finset (Fin 36 × Fin 36) := Finset.univ.filter fun u => u.1≠u.2
  have belongs (u : Fin 36 × Fin 36) : u ∈ pairs ↔ u.1≠u.2 := by simp [pairs]
  have pairExists : pairs.Nonempty := ⟨(0,1),(belongs _).mpr (by decide)⟩
  let value (q : Fin 36 → Point) := pairs.inf' pairExists (fun u => sqDist (q u.1) (q u.2))
  have witness (q : Fin 36 → Point) :
      ∃ i j, i≠j ∧ value q=sqDist (q i) (q j) := by
    obtain ⟨⟨i,j⟩,mem,eq⟩ := Finset.exists_mem_eq_inf' pairExists (fun u => sqDist (q u.1) (q u.2))
    exact ⟨i,j,(belongs _).mp mem,eq⟩
  have cont : Continuous value := by
    apply Continuous.finset_inf'_apply pairExists
    intro u _
    unfold sqDist
    fun_prop
  let home : Set (Fin 36 → Point) := Set.pi Set.univ (fun _ => Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  have compact : IsCompact home := isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)
  have member (q : Fin 36 → Point) : q ∈ home ↔ InBox q := by
    constructor
    · intro h i a
      obtain ⟨hx,hy⟩ := h i (Set.mem_univ _)
      cases a
      · exact hy
      · exact hx
    · intro h i _
      exact ⟨h i true,h i false⟩
  obtain ⟨best,hbest,maximum⟩ := compact.exists_isMaxOn ⟨p,(member _).mpr box⟩ cont.continuousOn
  obtain ⟨i,j,ne,eq⟩ := witness p
  have init : 1/25< value p := eq ▸ far i j ne
  have maximal (r : Fin 36 → Point) (hr : InBox r) : value r≤ value best := maximum ((member _).mpr hr)
  have large : 1/25< value best := init.trans_le (maximal _ box)
  let s := Real.sqrt (value best)
  have sq : s^2=value best := Real.sq_sqrt (by linarith)
  have ss : 0≤ s := Real.sqrt_nonneg _
  have low : 1/5< s := by nlinarith
  have hs : Feasible s best := by
    refine ⟨(member _).mp hbest,fun k l neq => ?_⟩
    rw [sq]
    exact Finset.inf'_le _ ((belongs (k,l)).mpr neq)
  have high := separation_lt_quarter hs
  obtain ⟨q,acc,minimal⟩ := choose_fewest hs
  obtain ⟨a,b,neq,pair⟩ := witness q
  have upper := maximal q acc.1
  have edge : Edge s q a b := ⟨neq,le_antisymm (by linarith only [sq,upper,pair]) (acc.2 a b neq)⟩
  refine ⟨s,q,low,high,acc,minimal,⟨a,b,edge,
    component_spans acc minimal (by linarith) (no_reciprocal_between low high) edge⟩,?_⟩
  intro r hr
  obtain ⟨v,w,vw,e⟩ := witness r
  exact ⟨v,w,vw,by rw [←e,sq]; exact maximal r hr⟩

end CirclePackingConstants.SpanningContacts

open CirclePackingConstants.SpanningContacts
theorem solution (p : Fin 36 → CirclePackingConstants.Point)
    (box : ∀ i, 0≤ (p i).1 ∧ (p i).1≤1 ∧ 0≤ (p i).2 ∧ (p i).2≤1)
    (far : ∀ i j, i≠j → 1/25 < CirclePackingConstants.sqDist (p i) (p j)) :
    ∃ s : ℝ, ∃ q : Fin 36 → CirclePackingConstants.Point,
      1/5< s ∧ s<1/4 ∧
      (∀ i, 0≤ (q i).1 ∧ (q i).1≤1 ∧ 0≤ (q i).2 ∧ (q i).2≤1) ∧
      (∀ i j, i≠j → s^2≤ CirclePackingConstants.sqDist (q i) (q j)) ∧
      (∀ r : Fin 36 → CirclePackingConstants.Point,
        (∀ i, 0≤ (r i).1 ∧ (r i).1≤1 ∧ 0≤ (r i).2 ∧ (r i).2≤1) →
        ∃ i j, i≠j ∧ CirclePackingConstants.sqDist (r i) (r j)≤ s^2) ∧
      let E := fun i j : Fin 36 => i≠j ∧ CirclePackingConstants.sqDist (q i) (q j)=s^2
      (∃ i j, E i j) ∧ ∀ i j, E i j →
        let R := Relation.ReflTransGen E i
        (∃ k, R k ∧ (q k).1=0) ∧ (∃ k, R k ∧ (q k).1=1) ∧
        (∃ k, R k ∧ (q k).2=0) ∧ (∃ k, R k ∧ (q k).2=1) := by
  have convertBox (z : Fin 36 → CirclePackingConstants.Point) :
      (∀ i, 0≤ (z i).1 ∧ (z i).1≤1 ∧ 0≤ (z i).2 ∧ (z i).2≤1) ↔ InBox z := by
    constructor
    · intro h i a
      cases a
      · exact (h i).2.2
      · exact ⟨(h i).1,(h i).2.1⟩
    · intro h i
      exact ⟨(h i true).1,(h i true).2,h i false⟩
  obtain ⟨s,q,low,high,hq,minimal,⟨i,j,edge,_⟩,maximal⟩ :=
    spanning_counterexample p ((convertBox _).mp box) far
  refine ⟨s,q,low,high,(convertBox _).mpr hq.1,hq.2,
    fun r hr => maximal r ((convertBox _).mp hr),⟨i,j,edge⟩,?_⟩
  intro a b active
  have h := component_spans hq minimal (by linarith) (no_reciprocal_between low high) active
  exact ⟨(h true).1,(h true).2,(h false).1,(h false).2⟩
