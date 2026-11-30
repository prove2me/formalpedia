-- Prove2me | solution 1 for CirclePackingConstants.square_packing_distinct_active_contacts
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:58:18.341734+00:00
-- url     : https://prove2.me/submissions/af689579-5cbb-4c05-83c9-26591cf7ad4f

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

namespace CirclePackingConstants

private theorem expand_coordinate {ι : Type} [Fintype ι]
    (i0 i1 : ι) (hne : i1 ≠ i0) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∃ v : ι → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
      ∀ i j, (u i - u j) ^ 2 ≤ (v i - v j) ^ 2 := by
  classical
  obtain ⟨lo, -, hlo⟩ := Finset.exists_min_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  obtain ⟨hi, -, hhi⟩ := Finset.exists_max_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  have lower (i : ι) : u lo ≤ u i := hlo i (Finset.mem_univ _)
  have upper (i : ι) : u i ≤ u hi := hhi i (Finset.mem_univ _)
  by_cases heq : u hi = u lo
  · let v (i : ι) : ℝ := if i = i0 then 0 else 1
    refine ⟨v, fun i => ?_, ⟨i0, by simp [v]⟩, ⟨i1, by simp [v, hne]⟩, fun i j => ?_⟩
    · by_cases h : i = i0 <;> simp [v, h]
    · have hu_i : u i = u lo := le_antisymm (heq ▸ upper i) (lower i)
      have hu_j : u j = u lo := le_antisymm (heq ▸ upper j) (lower j)
      rw [hu_i, hu_j, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  · let width := u hi - u lo
    have hwidth : 0 < width := sub_pos.mpr (lt_of_le_of_ne (upper lo) (Ne.symm heq))
    have hwidth' : width ≤ 1 := by dsimp [width]; linarith [(hu hi).2, (hu lo).1]
    let v (i : ι) : ℝ := (u i - u lo) / width
    refine ⟨v, fun i => ⟨div_nonneg (sub_nonneg.mpr (lower i)) hwidth.le, ?_⟩,
      ⟨lo, by simp [v]⟩, ⟨hi, div_self (ne_of_gt hwidth)⟩, fun i j => ?_⟩
    · exact (div_le_one hwidth).mpr (sub_le_sub_right (upper i) _)
    · have habs : |u i - u j| ≤ |v i - v j| := by
        dsimp [v]
        rw [← sub_div]
        have hs : u i - u lo - (u j - u lo) = u i - u j := by ring
        rw [hs, abs_div, abs_of_pos hwidth, le_div_iff₀ hwidth]
        exact mul_le_of_le_one_right (abs_nonneg _) hwidth'
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i - u j), abs_nonneg (v i - v j)]) habs

/-- Independent coordinate expansions produce a configuration touching all four sides. -/
theorem touch_four_sides (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin n → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  obtain ⟨x, hx, hx0, hx1, hd_x⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).1) (fun i => ⟨(hp i).1, (hp i).2.1⟩)
  obtain ⟨y, hy, hy0, hy1, hd_y⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).2) (fun i => (hp i).2.2)
  exact ⟨fun i => (x i, y i), fun i => ⟨(hx i).1, (hx i).2, hy i⟩,
    hx0, hx1, hy0, hy1, fun i j => add_le_add (hd_x i j) (hd_y i j)⟩

theorem thirty_six_touch_four_sides
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin 36 → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) :=
  touch_four_sides 36 (by decide) p hp

end CirclePackingConstants

open Set
open scoped BigOperators

set_option autoImplicit false

namespace CirclePackingConstants

/-- A square configuration touching all four sides with a fixed separation. -/
structure FourSideFeasible (n : ℕ) (s : ℝ) (p : Fin n → Point) : Prop where
  box : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1
  left : ∃ i, (p i).1 = 0
  right : ∃ i, (p i).1 = 1
  bottom : ∃ i, (p i).2 = 0
  top : ∃ i, (p i).2 = 1
  separated : ∀ i j, i ≠ j → s ^ 2 ≤ sqDist (p i) (p j)

private theorem wall_closed (n : ℕ) (coord : Point → ℝ) (hc : Continuous coord) (v : ℝ) :
    IsClosed {p : Fin n → Point | ∃ i, coord (p i) = v} := by
  have heq : {p : Fin n → Point | ∃ i, coord (p i) = v} =
      ⋃ i : Fin n, {p : Fin n → Point | coord (p i) = v} := by
    ext p
    simp
  rw [heq]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq (hc.comp (continuous_apply i)) continuous_const

theorem four_side_feasible_compact (n : ℕ) (s : ℝ) :
    IsCompact {p : Fin n → Point | FourSideFeasible n s p} := by
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let home : Set (Fin n → Point) := Set.pi Set.univ (fun _ => S)
  let left : Set (Fin n → Point) := {p | ∃ i, (p i).1 = 0}
  let right : Set (Fin n → Point) := {p | ∃ i, (p i).1 = 1}
  let bottom : Set (Fin n → Point) := {p | ∃ i, (p i).2 = 0}
  let top : Set (Fin n → Point) := {p | ∃ i, (p i).2 = 1}
  let sep : Set (Fin n → Point) := {p | ∀ i j, i ≠ j → s ^ 2 ≤ sqDist (p i) (p j)}
  have hcompact : IsCompact home :=
    isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hsep : IsClosed sep := by
    have heq : sep = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
        {p : Fin n → Point | s ^ 2 ≤ sqDist (p i) (p j)} := by
      ext p
      simp [sep]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    apply isClosed_le continuous_const
    unfold sqDist
    fun_prop
  have hleft : IsClosed left := wall_closed n Prod.fst continuous_fst 0
  have hright : IsClosed right := wall_closed n Prod.fst continuous_fst 1
  have hbottom : IsClosed bottom := wall_closed n Prod.snd continuous_snd 0
  have htop : IsClosed top := wall_closed n Prod.snd continuous_snd 1
  have heq : {p : Fin n → Point | FourSideFeasible n s p} =
      home ∩ (left ∩ (right ∩ (bottom ∩ (top ∩ sep)))) := by
    ext p
    have hbox : p ∈ home ↔
        ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1 := by
      constructor
      · intro hh i
        obtain ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ := hh i (Set.mem_univ _)
        exact ⟨hx0,hx1,hy0,hy1⟩
      · intro hh i _
        obtain ⟨hx0,hx1,hy0,hy1⟩ := hh i
        exact ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hbox]
    constructor
    · intro h
      exact ⟨h.box, h.left, h.right, h.bottom, h.top, h.separated⟩
    · rintro ⟨hb, hl, hr, hbot, ht, hs⟩
      exact ⟨hb, hl, hr, hbot, ht, hs⟩
  rw [heq]
  exact hcompact.inter_right (hleft.inter (hright.inter (hbottom.inter (htop.inter hsep))))


end CirclePackingConstants
open Set Filter
open scoped Topology BigOperators

namespace CirclePackingConstants
namespace ContactRank

variable {n : ℕ}

abbrev Move (p v : Fin n → Point) (t : ℝ) (i : Fin n) : Point :=
  ((p i).1+t*(v i).1,(p i).2+t*(v i).2)

noncomputable def Energy (p : Fin n → Point) : ℝ :=
  ∑ i, (((p i).1-1/2)^2+((p i).2-1/2)^2)

private theorem coordinate_safe (x w : ℝ) (hx : 0≤ x ∧ x≤1)
    (fixed : x=0 ∨ x=1 → w=0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0≤ x+t*w ∧ x+t*w≤1 := by
  by_cases ends : x=0 ∨ x=1
  · filter_upwards with t
    simpa [fixed ends] using hx
  · have interior : x ∈ Ioo (0:ℝ) 1 := ⟨by rcases hx with ⟨l,u⟩; by_contra! h; exact ends (Or.inl (by linarith)),
        by rcases hx with ⟨l,u⟩; by_contra! h; exact ends (Or.inr (by linarith))⟩
    have cont : Continuous (fun t : ℝ => x+t*w) := by fun_prop
    have initial : (fun t : ℝ => x+t*w) 0 ∈ Ioo (0:ℝ) 1 := by simpa using interior
    filter_upwards [cont.continuousAt (isOpen_Ioo.mem_nhds initial)] with t ht
    exact ⟨ht.1.le,ht.2.le⟩

private theorem pair_safe (p v : Fin n → Point) (s : ℝ) (i j : Fin n)
    (sep : s^2 ≤ sqDist (p i) (p j))
    (tangent : sqDist (p i) (p j)=s^2 →
      ((p i).1-(p j).1)*((v i).1-(v j).1)+((p i).2-(p j).2)*((v i).2-(v j).2)=0) :
    ∀ᶠ t : ℝ in 𝓝 0, s^2 ≤ sqDist (Move p v t i) (Move p v t j) := by
  by_cases active : sqDist (p i) (p j)=s^2
  · filter_upwards with t
    have dot := tangent active
    calc
      s^2 = sqDist (p i) (p j) := active.symm
      _ ≤ sqDist (p i) (p j) + t^2*(((v i).1-(v j).1)^2+((v i).2-(v j).2)^2) :=
        le_add_of_nonneg_right (by positivity)
      _ = sqDist (Move p v t i) (Move p v t j) := by
        unfold sqDist
        dsimp only
        have term := congrArg (fun z : ℝ => 2*t*z) dot
        nlinarith only [term]
  · have cont : Continuous (fun t : ℝ => sqDist (Move p v t i) (Move p v t j)) := by unfold sqDist; fun_prop
    have interior : sqDist (Move p v 0 i) (Move p v 0 j) ∈ Ioi (s^2) := by
      simpa [Move] using (lt_of_le_of_ne sep (Ne.symm active))
    filter_upwards [cont.continuousAt (isOpen_Ioi.mem_nhds interior)] with t ht
    exact ht.le

theorem exists_rigid {n : ℕ} {s : ℝ} {p : Fin n → Point} (h : FourSideFeasible n s p) :
    ∃ q, FourSideFeasible n s q ∧ ∀ v : Fin n → Point,
      (∀ i, (q i).1=0 ∨ (q i).1=1 → (v i).1=0) →
      (∀ i, (q i).2=0 ∨ (q i).2=1 → (v i).2=0) →
      (∀ i j, i≠j → sqDist (q i) (q j)=s^2 →
        ((q i).1-(q j).1)*((v i).1-(v j).1)+((q i).2-(q j).2)*((v i).2-(v j).2)=0) →
      ∀ i, v i=(0,0) := by
  classical
  have cont : Continuous (Energy (n:=n)) := by unfold Energy; fun_prop
  obtain ⟨q,hq,hmax⟩ := (four_side_feasible_compact n s).exists_isMaxOn ⟨p,h⟩ cont.continuousOn
  change FourSideFeasible n s q at hq
  refine ⟨q,hq,?_⟩
  intro v wallx wally tang
  have ex : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0≤ (Move q v t i).1 ∧ (Move q v t i).1≤1 :=
    Filter.eventually_all.mpr fun i => coordinate_safe _ _ ⟨(hq.box i).1,(hq.box i).2.1⟩ (wallx i)
  have ey : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0≤ (Move q v t i).2 ∧ (Move q v t i).2≤1 :=
    Filter.eventually_all.mpr fun i => coordinate_safe _ _ (hq.box i).2.2 (wally i)
  have ep : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i≠j → s^2≤ sqDist (Move q v t i) (Move q v t j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases ne : i=j
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h ne)
    · filter_upwards [pair_safe q v s i j (hq.separated i j ne) (tang i j ne)] with t ht
      exact fun _ => ht
  have good : ∀ᶠ t : ℝ in 𝓝 0, FourSideFeasible n s (Move q v t) := by
    filter_upwards [ex,ey,ep] with t xx yy ss
    refine ⟨fun i => ⟨(xx i).1,(xx i).2,yy i⟩,?_,?_,?_,?_,ss⟩
    · obtain ⟨i,hi⟩ := hq.left
      exact ⟨i,by simp [Move,hi,wallx i (Or.inl hi)]⟩
    · obtain ⟨i,hi⟩ := hq.right
      exact ⟨i,by simp [Move,hi,wallx i (Or.inr hi)]⟩
    · obtain ⟨i,hi⟩ := hq.bottom
      exact ⟨i,by simp [Move,hi,wally i (Or.inl hi)]⟩
    · obtain ⟨i,hi⟩ := hq.top
      exact ⟨i,by simp [Move,hi,wally i (Or.inr hi)]⟩
  obtain ⟨ε,hε,ball⟩ := Metric.eventually_nhds_iff.mp good
  let t := ε/2
  have ht : 0< t := by dsimp [t]; positivity
  have hp' : dist t 0 < ε := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith
  have hm' : dist (-t) 0 < ε := by simpa [Real.dist_eq,abs_neg] using hp'
  have upper (r : Fin n → Point) (hr : FourSideFeasible n s r) : Energy r ≤ Energy q := hmax hr
  have hpmax := upper _ (ball hp')
  have hmmax := upper _ (ball hm')
  let speed (i : Fin n) := (v i).1^2+(v i).2^2
  have identity : Energy (Move q v t)+Energy (Move q v (-t)) =
      2*Energy q + (2*t^2)*(∑ i, speed i) := by
    simp only [Energy,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [speed,Move]
    ring
  have nonnegative (i : Fin n) : 0≤ speed i := by dsimp [speed]; positivity
  have zero : (∑ i, speed i)≤0 := by
    by_contra! pos
    have hp : 0< (2*t^2)*(∑ i, speed i) := by positivity
    linarith
  intro i
  have small : speed i ≤ ∑ j, speed j := Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)
  have vanish := small.trans zero
  dsimp [speed] at vanish
  apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (v i).1,sq_nonneg (v i).2]

end ContactRank
end CirclePackingConstants

namespace CirclePackingContactMatching

/-- Every input coordinate of an injective linear map can be assigned
    a different output row on which that coordinate may occur. -/
theorem distinct_rows {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]
    (A : (I → K) →ₗ[K] (J → K)) (inj : Function.Injective A)
    (rows : I → Finset J)
    (zero : ∀ x j, (∀ i, j∈rows i → x i=0) → A x j=0) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, f i∈rows i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' rows).mp
  intro s
  let t := s.biUnion rows
  let ext : (s → K) →ₗ[K] (I → K) :=
    { toFun := fun x i => if h : i∈s then x ⟨i,h⟩ else 0
      map_add' := by intro x y; funext i; by_cases h : i∈s <;> simp [h]
      map_smul' := by intro c x; funext i; by_cases h : i∈s <;> simp [h] }
  let restrict : (J → K) →ₗ[K] (t → K) :=
    { toFun := fun y j => y j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let B := restrict.comp (A.comp ext)
  have full : Function.Injective B := by
    intro x y xy
    have equal : ext x=ext y := by
      apply inj
      funext j
      by_cases hj : j∈t
      · exact congrFun xy ⟨j,hj⟩
      · have outside (z : s → K) : A (ext z) j=0 := by
          apply zero
          intro i hi
          have none : i∉s := fun h => hj (Finset.mem_biUnion.mpr ⟨i,h,hi⟩)
          simp [ext,none]
        rw [outside x,outside y]
    funext i
    simpa [ext,i.property] using congrFun equal i.val
  have bound := LinearMap.finrank_le_finrank_of_injective full
  simp only [Module.finrank_pi,Fintype.card_coe] at bound
  exact bound

end CirclePackingContactMatching

namespace CirclePackingConstants.ContactRank

variable {n : ℕ}

abbrev Coordinate (n : ℕ) := Fin n × Bool
abbrev Contact (n : ℕ) := Sum (Coordinate n) (Fin n × Fin n)

def atWall (q : Fin n → Point) (a : Coordinate n) : Prop :=
  let z := if a.2 then (q a.1).2 else (q a.1).1
  z = 0 ∨ z = 1

def isEdge (q : Fin n → Point) (s : ℝ) (e : Fin n × Fin n) : Prop :=
  e.1 < e.2 ∧ sqDist (q e.1) (q e.2) = s^2

def incident (q : Fin n → Point) (s : ℝ) (a : Coordinate n) : Contact n → Prop
  | .inl b => a=b ∧ atWall q b
  | .inr e => (a.1=e.1 ∨ a.1=e.2) ∧ isEdge q s e

private noncomputable def derivative (q : Fin n → Point) (s : ℝ) :
    (Coordinate n → ℝ) →ₗ[ℝ] (Contact n → ℝ) := by
  classical
  let row (x : Coordinate n → ℝ) : Contact n → ℝ
    | .inl b => if atWall q b then x b else 0
    | .inr (i,j) => if isEdge q s (i,j) then
        ((q i).1-(q j).1)*(x (i,false)-x (j,false))+
        ((q i).2-(q j).2)*(x (i,true)-x (j,true)) else 0
  exact {
    toFun := row
    map_add' := by
      intro x y
      funext b
      rcases b with b | ⟨i,j⟩
      · by_cases h : atWall q b <;> simp [row,h]
      · by_cases h : isEdge q s (i,j) <;> simp [row,h] <;> ring
    map_smul' := by
      intro c x
      funext b
      rcases b with b | ⟨i,j⟩
      · by_cases h : atWall q b <;> simp [row,h]
      · by_cases h : isEdge q s (i,j) <;> simp [row,h] <;> ring }

theorem exists_assigned_contacts {s : ℝ} {p : Fin n → Point} (h : FourSideFeasible n s p) :
    ∃ q, FourSideFeasible n s q ∧ ∃ f : Coordinate n → Contact n,
      Function.Injective f ∧ ∀ a, incident q s a (f a) := by
  classical
  obtain ⟨q,hq,rigid⟩ := exists_rigid h
  let A := derivative q s
  have inject : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let v (i : Fin n) : Point := (x (i,false), x (i,true))
    have wall (a : Coordinate n) (ha : atWall q a) : x a = 0 := by
      have hz := congrFun hx (.inl a)
      simpa [A,derivative,ha] using hz
    have edge (i j : Fin n) (hij : i < j) (d : sqDist (q i) (q j) = s^2) :
        ((q i).1-(q j).1)*((v i).1-(v j).1)+
        ((q i).2-(q j).2)*((v i).2-(v j).2) = 0 := by
      have he : isEdge q s (i,j) := ⟨hij,d⟩
      have hz := congrFun hx (.inr (i,j))
      simpa [v,A,derivative,he] using hz
    have vanish := rigid v (fun i hi => wall (i,false) (by simpa [atWall] using hi))
        (fun i hi => wall (i,true) (by simpa [atWall] using hi)) (by
          intro i j ne d
          rcases lt_or_gt_of_ne ne with lt | gt
          · exact edge i j lt d
          · have rev : sqDist (q j) (q i) = s^2 := by
              calc
                _ = sqDist (q i) (q j) := by unfold sqDist; ring
                _ = _ := d
            have hrev := edge j i gt rev
            linarith only [hrev])
    funext a
    rcases a with ⟨i,b⟩
    cases b
    · exact congrArg Prod.fst (vanish i)
    · exact congrArg Prod.snd (vanish i)
  let rows (a : Coordinate n) := Finset.univ.filter (incident q s a)
  have member (a : Coordinate n) (b : Contact n) : b ∈ rows a ↔ incident q s a b := by
    simp [rows]
  obtain ⟨f,hf,inc⟩ := CirclePackingContactMatching.distinct_rows A inject rows (by
    intro x b hx
    rcases b with a | ⟨i,j⟩
    · by_cases active : atWall q a
      · have h0 := hx a ((member _ _).mpr ⟨rfl,active⟩)
        simp [A,derivative,active,h0]
      · simp [A,derivative,active]
    · by_cases active : isEdge q s (i,j)
      · have hi (b : Bool) := hx (i,b) ((member _ _).mpr ⟨Or.inl rfl,active⟩)
        have hj (b : Bool) := hx (j,b) ((member _ _).mpr ⟨Or.inr rfl,active⟩)
        simp [A,derivative,active,hi,hj]
      · simp [A,derivative,active])
  exact ⟨q,hq,f,hf,fun a => (member _ _).mp (inc a)⟩

end CirclePackingConstants.ContactRank

theorem solution (n : ℕ) (hn : 2 ≤ n) (s : ℝ)
    (p : Fin n → CirclePackingConstants.Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1)
    (hs : ∀ i j, i ≠ j → s^2 ≤ CirclePackingConstants.sqDist (p i) (p j)) :
    ∃ q : Fin n → CirclePackingConstants.Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      (∀ i j, i ≠ j → s^2 ≤ CirclePackingConstants.sqDist (q i) (q j)) ∧
      ∃ f : (Fin n × Bool) → (Fin n × Bool) ⊕ (Fin n × Fin n),
        Function.Injective f ∧ ∀ a, match f a with
          | .inl b => a = b ∧
              ((if b.2 then (q b.1).2 else (q b.1).1) = 0 ∨
               (if b.2 then (q b.1).2 else (q b.1).1) = 1)
          | .inr e => (a.1 = e.1 ∨ a.1 = e.2) ∧ e.1 < e.2 ∧
              CirclePackingConstants.sqDist (q e.1) (q e.2) = s^2 := by
  obtain ⟨q,b,xl,xr,yb,yt,d⟩ := CirclePackingConstants.touch_four_sides n hn p hp
  have feasible : CirclePackingConstants.FourSideFeasible n s q :=
    ⟨b,xl,xr,yb,yt,fun i j h => (hs i j h).trans (d i j)⟩
  obtain ⟨r,hr,f,hf,ha⟩ := CirclePackingConstants.ContactRank.exists_assigned_contacts feasible
  refine ⟨r,hr.box,hr.left,hr.right,hr.bottom,hr.top,hr.separated,f,hf,?_⟩
  intro a
  have h := ha a
  cases he : f a with
  | inl b => simpa [he,CirclePackingConstants.ContactRank.incident,CirclePackingConstants.ContactRank.atWall] using h
  | inr e => simpa [he,CirclePackingConstants.ContactRank.incident,CirclePackingConstants.ContactRank.isEdge] using h

