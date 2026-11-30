-- Prove2me | solution 1 for RSGPaper.QuarticAuxJoint.determines_aux
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:12:51.343779+00:00
-- url     : https://prove2.me/submissions/d23a79f0-dae4-4812-9711-a2ed0362ffa9

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_1b.hex_13.Thm_RSGPaper_QuarticContractedHyperplane_literal_membership
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

variable {k : ℕ}

theorem monomial_indicator (A B : Finset (Fin k)) :
    monomial A (indicator B) = if A ⊆ B then 1 else 0 := by
  classical
  by_cases subset : A ⊆ B
  · rw [if_pos subset]
    apply Finset.prod_eq_one
    intro i inside
    simp [indicator,subset inside]
  · rw [if_neg subset]
    obtain ⟨i,inside,outside⟩ := Finset.not_subset.mp subset
    apply Finset.prod_eq_zero inside
    simp [indicator,outside]

theorem eval_indicator (coeff : Coefficients k) (B : Finset (Fin k)) :
    eval coeff (indicator B) = ∑ A ∈ B.powerset, coeff A := by
  classical
  have regions : (Finset.univ.filter fun A : Finset (Fin k) => A ⊆ B) = B.powerset := by
    ext A
    simp [Finset.mem_powerset]
  simp only [eval, monomial_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, regions]

def flip (j : Fin k) (x : Cube k) : Cube k := x + indicator {j}

theorem flip_other (j i : Fin k) (distinct : i ≠ j) (x : Cube k) : flip j x i = x i := by
  simp [flip, indicator, distinct]

theorem flip_here (j : Fin k) (x : Cube k) : flip j x j = x j + 1 := by
  simp [flip, indicator]

theorem monomial_erase (A : Finset (Fin k)) (j : Fin k) (inside : j ∈ A) (x : Cube k) :
    monomial A x = x j * monomial (A.erase j) x := by
  unfold monomial
  exact (Finset.mul_prod_erase A x inside).symm

theorem monomial_flip (A : Finset (Fin k)) (j : Fin k) (x : Cube k) :
    monomial A (flip j x) + monomial A x =
      if j ∈ A then monomial (A.erase j) x else 0 := by
  classical
  have twice : ∀ b : Bit, b + b = 0 := by decide
  by_cases inside : j ∈ A
  · rw [if_pos inside, monomial_erase A j inside, monomial_erase A j inside, flip_here]
    have same : monomial (A.erase j) (flip j x) = monomial (A.erase j) x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (Finset.ne_of_mem_erase belongs) x
    rw [same]
    calc
      _ = (x j + x j) * monomial (A.erase j) x + monomial (A.erase j) x := by ring
      _ = _ := by rw [twice, zero_mul, zero_add]
  · rw [if_neg inside]
    have same : monomial A (flip j x) = monomial A x := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro i belongs
      exact flip_other j i (fun h => inside (h ▸ belongs)) x
    rw [same, twice]

theorem eval_flip_formula (c : Coefficients k) (j : Fin k) (x : Cube k) :
    eval c (flip j x) + eval c x =
      ∑ A : Finset (Fin k), if j ∈ A then c A * monomial (A.erase j) x else 0 := by
  simp only [eval, ← Finset.sum_add_distrib, ← mul_add, monomial_flip, mul_ite, mul_zero]

theorem derivative_eval (j : Fin k) (c : Coefficients k) (x : Cube k) :
    eval (derivative j c) x = eval c (flip j x) + eval c x := by
  classical
  rw [eval_flip_formula, ← Finset.sum_filter]
  have second : eval (derivative j c) x =
      ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin k) => j ∉ T), c (insert j T) * monomial T x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases mem : j ∈ T <;> simp [derivative, mem]
  rw [second]
  symm
  refine Finset.sum_nbij' (fun A : Finset (Fin k) => A.erase j) (insert j) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp
  · intro A _
    simp
  · intro A h
    exact Finset.insert_erase ((Finset.mem_filter.mp h).2)
  · intro A h
    exact Finset.erase_insert ((Finset.mem_filter.mp h).2)
  · intro A h
    rw [Finset.insert_erase ((Finset.mem_filter.mp h).2)]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_left_add (u v z : Cube m) : dot (u+v) z = dot u z+dot v z := by
  rw [dot_swap (u+v),dot_right_add,dot_swap z u,dot_swap z v]

theorem dot_right_smul (u v : Cube m) (w : Bit) : dot u (w•v) = w*dot u v := by
  have scalar : ∀ w : Bit, w = 0 ∨ w = 1 := by decide
  rcases scalar w with rfl | rfl
  · simp [dot]
  · simp

private theorem distribute_quadratic {A : Type} [AddCommGroup A] [Module Bit A] (x y : A) (s t : Bit) :
    (s+t) • (x+y) + s•x + t•y = s•y + t•x := by
  rw [add_smul,smul_add,smul_add]
  calc
    _ = s•y+t•x+(s•x+s•x)+(t•y+t•y) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem polar_eq (a b : Position m) : quadratic (a+b) + quadratic a + quadratic b = polar a b := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change ((s+t)•(v+y)+s•v+t•y, (s+t)•(u+x)+s•u+t•x,
    dot (u+x) (v+y)+dot u v+dot x y) = (s•y+t•v,s•x+t•u,dot u y+dot x v)
  rw [distribute_quadratic,distribute_quadratic,dot_left_add,dot_right_add,dot_right_add]
  have repeats : ∀ z : Bit, z+z=0 := by decide
  have last : dot u v + dot u y + (dot x v + dot x y) + dot u v + dot x y =
      dot u y + dot x v := by
    calc
      _ = dot u y+dot x v+(dot u v+dot u v)+(dot x y+dot x y) := by abel
      _ = _ := by rw [repeats,repeats,add_zero,add_zero]
  rw [last]

theorem clause_offset (M : Cube m →ₗ[Bit] Cube m) (u : Cube m) :
    profile M (u,0,1) = polar (u,0,1) (u+M u,0,0) := by
  change (1•(0 : Cube m)+M 0,1•u+M u,dot u 0+0) =
    (1•(0 : Cube m)+0•0,1•(u+M u)+0•u,dot u 0+dot (u+M u) 0)
  simp [dot]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

def polarization {A B : Type} [Add A] [Add B] (f : A → B) (a b : A) : B :=
  f (a+b)+f a+f b

variable {k : ℕ}

def crossMap (M : Cube k →ₗ[Bit] Cube k) : Position k →ₗ[Bit] Position k where
  toFun p := (M p.2.1, M p.1, 0)
  map_add' p q := by
    change (M (p.2.1+q.2.1), M (p.1+q.1), (0 : Bit)) =
      (M p.2.1+M q.2.1,M p.1+M q.1,(0 : Bit)+0)
    rw [map_add,map_add,add_zero]
  map_smul' a p := by
    change (M (a•p.2.1),M (a•p.1),(0 : Bit)) = (a•M p.2.1,a•M p.1,a•(0 : Bit))
    rw [map_smul,map_smul,smul_zero]

theorem profile_polar (M : Cube k →ₗ[Bit] Cube k) (a b : Position k) :
    polarization (profile M) a b = polar a b := by
  change quadratic (a+b)+crossMap M (a+b)+(quadratic a+crossMap M a)+
    (quadratic b+crossMap M b) = _
  rw [map_add]
  calc
    _ = (quadratic (a+b)+quadratic a+quadratic b) +
        (crossMap M a+crossMap M a)+(crossMap M b+crossMap M b) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,polar_eq]

end RSGPaper.QuarticNormalizeProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticComplementPairs

open QuarticChannelLayout

theorem opposite_entries (p : Pair) : entries (opposite p) = remaining p := by
  have included : entries (opposite p) ⊆ remaining p := by
    intro x member
    rcases Finset.mem_insert.mp member with h | h
    · exact h ▸ Finset.min'_mem (remaining p) (remaining_nonempty p)
    · exact (Finset.mem_singleton.mp h) ▸ Finset.max'_mem (remaining p) (remaining_nonempty p)
  apply Finset.eq_of_subset_of_card_le included
  rw [remaining_card,entries_card]

end RSGPaper.QuarticComplementPairs

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem slice_card (t : SliceTerm side) : (sliceSupport t).card = 4 := by
  have separate : (opposite t.allocation).val.1 ≠ (opposite t.allocation).val.2 := ne_of_lt (opposite t.allocation).property
  have left : leftCore t ∉ ({rightCore t} : Finset (DataIndex side)) := by
    simp [leftCore,rightCore,separate]
  have aux : auxiliary t.allocation t.squared t.aux ∉ ({leftCore t,rightCore t} : Finset (DataIndex side)) := by
    simp [auxiliary,leftCore,rightCore]
  have select : selector t.allocation ∉ ({auxiliary t.allocation t.squared t.aux,leftCore t,rightCore t} : Finset (DataIndex side)) := by
    simp [selector,auxiliary,leftCore,rightCore]
  rw [sliceSupport,Finset.card_insert_of_notMem select,Finset.card_insert_of_notMem aux,
    Finset.card_insert_of_notMem left,Finset.card_singleton]

/-- All six allocations use disjoint named auxiliary slots, with one selector and two field copies per pair. -/
theorem group_image (t : SliceTerm side) : (sliceSupport t).image dataGroup = Finset.univ := by
  have first : (sliceSupport t).image dataGroup = entries t.allocation ∪ entries (opposite t.allocation) := by
    simp [sliceSupport,Finset.image_insert,entries,dataGroup,selector,auxiliary,leftCore,rightCore]
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [first,opposite_entries,remaining]
  ext g
  simp

theorem groups_injective (t : SliceTerm side) : Set.InjOn dataGroup (sliceSupport t : Set (DataIndex side)) := by
  apply (Finset.card_image_iff.mp ?_)
  rw [group_image,slice_card]
  decide

theorem realSupport_card (slot : Slot side) : (realSupport slot).card = 4 := by
  unfold realSupport
  have inj : Function.Injective (fun g => realCoord g (slot g)) := by
    intro g h equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

end RSGPaper.QuarticSliceLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem fixed_vanishes {support : Finset (DataIndex side)}
    (absent : ∀ term : SliceTerm side, sliceSupport term ≠ support) : fixedQuartic support = 0 := by
  simp [fixedQuartic,absent]

theorem real_vanishes (weight : Slot side → Bit) {support : Finset (DataIndex side)}
    (absent : ∀ slot : Slot side, realSupport slot ≠ support) : realQuartic weight support = 0 := by
  simp [realQuartic,absent]

theorem polarity_card (side : ℕ) : (polarityTags side).card = 3 := by
  unfold polarityTags
  have inj : Function.Injective (tagCoord side) := by
    intro i j equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

theorem polarity_injective (side : ℕ) :
    Set.InjOn dataGroup (polarityTags side : Set (DataIndex side)) := by
  intro i hi j hj eq
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (tagCoord side) eq

theorem real_group_injective (slot : Slot side) :
    Set.InjOn dataGroup (realSupport slot : Set (DataIndex side)) := by
  intro i hi j hj eq
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (fun g => realCoord g (slot g)) eq

theorem allowed_support (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (nonzero : channelCoefficients weight support ≠ 0) :
    (support.card = 3 ∨ support.card = 4) ∧ Set.InjOn dataGroup (support : Set (DataIndex side)) := by
  classical
  by_cases cubic : support = polarityTags side
  · subst support
    exact ⟨Or.inl (polarity_card side),polarity_injective side⟩
  by_cases fixed : ∃ term : SliceTerm side, sliceSupport term = support
  · obtain ⟨term,rfl⟩ := fixed
    exact ⟨Or.inr (slice_card term),groups_injective term⟩
  by_cases real : ∃ slot : Slot side, realSupport slot = support
  · obtain ⟨slot,rfl⟩ := real
    exact ⟨Or.inr (realSupport_card slot),real_group_injective slot⟩
  exact False.elim (nonzero (by
    rw [channelCoefficients,fixedCubic,if_neg cubic,
      fixed_vanishes (fun term same => fixed ⟨term,same⟩),
      real_vanishes weight (fun slot same => real ⟨slot,same⟩)]
    simp))

theorem potential_read (weight : Slot side → Bit) (support : Finset (DataIndex side)) :
    potential weight (support.map (index side).toEmbedding) = channelCoefficients weight support := by
  rw [potential,Finset.map_map]
  congr 1
  ext i
  simp

end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_join (a b : Cube k) (f : Cube k → Bit) (x : Cube k) :
    direction (a+b) f x = direction a f x+direction b f x+direction a (direction b f) x := by
  simp only [direction,add_assoc]
  symm
  calc
    _ = f (x+(a+b))+f x+(f x+f x)+(f (x+a)+f (x+a))+(f (x+b)+f (x+b)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticDifferenceDegree

open BooleanMonomials

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def Kills : ℕ → (A → Bit) → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Kills n (QuarticJointGuards.delta a f)

def shift (a : A) (f : A → Bit) : A → Bit := fun x => f (x+a)

theorem delta_zero (a : A) : QuarticJointGuards.delta a (0 : A → Bit) = 0 := by
  funext x
  change (0 : Bit)+0=0
  simp

theorem kills_zero (n : ℕ) : Kills n (0 : A → Bit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro a
    rw [delta_zero]
    exact ih

theorem kills_later (n : ℕ) (f : A → Bit) (h : Kills n f) : Kills (n+1) f := by
  induction n generalizing f with
  | zero =>
    change f = 0 at h
    rw [h]
    exact kills_zero _
  | succ n ih =>
    intro a
    exact ih _ (h a)

theorem kills_mono (n m : ℕ) (h : n ≤ m) (f : A → Bit) (hf : Kills n f) : Kills m f := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => exact kills_later m f ih

theorem delta_add (a : A) (f g : A → Bit) : QuarticJointGuards.delta a (f+g) = QuarticJointGuards.delta a f+QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)+g (x+a)+(f x+g x) = f (x+a)+f x+(g (x+a)+g x)
  abel

theorem kills_add (n : ℕ) (f g : A → Bit) (hf : Kills n f) (hg : Kills n g) : Kills n (f+g) := by
  induction n generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    change f+g=0
    simp [hf,hg]
  | succ n ih =>
    intro a
    rw [delta_add]
    exact ih _ _ (hf a) (hg a)

theorem delta_shift (a b : A) (f : A → Bit) : QuarticJointGuards.delta b (shift a f) = shift a (QuarticJointGuards.delta b f) := by
  funext x
  simp only [QuarticJointGuards.delta,shift,add_assoc,add_comm a b]

theorem kills_shift (n : ℕ) (a : A) (f : A → Bit) (hf : Kills n f) : Kills n (shift a f) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro b
    rw [delta_shift]
    exact ih _ (hf b)

theorem delta_product (a : A) (f g : A → Bit) :
    QuarticJointGuards.delta a (f*g) = QuarticJointGuards.delta a f * shift a g + f * QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)*g (x+a)+f x*g x =
    (f (x+a)+f x)*g (x+a)+f x*(g (x+a)+g x)
  calc
    _ = f (x+a)*g (x+a)+f x*g x+(f x*g (x+a)+f x*g (x+a)) := by
      rw [QuarticCayley.double,add_zero]
    _ = _ := by ring

theorem kills_product (m n : ℕ) (f g : A → Bit) (hf : Kills (m+1) f) (hg : Kills (n+1) g) :
    Kills (m+n+1) (f*g) := by
  have bound (total : ℕ) : ∀ m n : ℕ, m+n = total → ∀ f g : A → Bit,
      Kills (m+1) f → Kills (n+1) g → Kills (m+n+1) (f*g) := by
    induction total using Nat.strong_induction_on with
    | h total smaller =>
      intro p q sum u v hu hv a
      rw [delta_product]
      apply kills_add
      · cases p with
        | zero =>
          have vanish : QuarticJointGuards.delta a u = 0 := hu a
          rw [vanish,zero_mul]
          exact kills_zero _
        | succ p =>
          have lower := smaller (p+q) (by omega) p q rfl (QuarticJointGuards.delta a u)
            (shift a v) (hu a) (kills_shift _ a v hv)
          simpa only [Nat.succ_add] using lower
      · cases q with
        | zero =>
          have vanish : QuarticJointGuards.delta a v = 0 := hv a
          rw [vanish,mul_zero]
          exact kills_zero _
        | succ q => exact smaller (p+q) (by omega) p q rfl u (QuarticJointGuards.delta a v) hu (hv a)
  exact bound (m+n) m n rfl f g hf hg

theorem kills_constant (c : Bit) : Kills 1 (fun _ : A => c) := by
  intro a
  funext x
  exact QuarticCayley.double c

theorem kills_linear (f : A →ₗ[Bit] Bit) : Kills 2 f := by
  intro a
  have constant : QuarticJointGuards.delta a f = fun _ => f a := by
    funext x
    simp only [QuarticJointGuards.delta,map_add]
    rw [add_right_comm,QuarticCayley.double,zero_add]
  rw [constant]
  exact kills_constant _

theorem kills_smul (n : ℕ) (c : Bit) (f : A → Bit) (h : Kills n f) : Kills n (c•f) := by
  have bit : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases bit c with rfl | rfl
  · rw [zero_smul]
    exact kills_zero _
  · rwa [one_smul]

theorem kills_sum {I : Type} (n : ℕ) (s : Finset I) (f : I → A → Bit)
    (h : ∀ i ∈ s, Kills n (f i)) : Kills n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (kills_zero n : Kills n (0 : A → Bit))
  | @insert i s outside ih =>
    rw [Finset.sum_insert outside]
    exact kills_add n _ _ (h i (Finset.mem_insert_self _ _)) (ih fun j mem => h j (Finset.mem_insert_of_mem mem))

theorem kills_product_linear {I : Type} (s : Finset I) (forms : I → A →ₗ[Bit] Bit) :
    Kills (s.card+1) (∏ i ∈ s, (forms i : A → Bit)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_add,Finset.prod_empty]
    change Kills 1 (fun _ : A => (1 : Bit))
    exact kills_constant 1
  | @insert i s outside ih =>
    rw [Finset.prod_insert outside,Finset.card_insert_of_notMem outside]
    simpa only [Nat.one_add] using kills_product 1 s.card _ _ (kills_linear (forms i)) ih

variable {k : ℕ}

theorem kills_monomial (s : Finset (Fin k)) : Kills (s.card+1) (monomial s) := by
  have expand : monomial s = ∏ i ∈ s, (LinearMap.proj i : Cube k →ₗ[Bit] Bit).toFun := by
    funext x
    simp [monomial,Finset.prod_apply,LinearMap.proj_apply]
  rw [expand]
  exact kills_product_linear s (fun i => LinearMap.proj i)

theorem kills_eval (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree < s.card → c s = 0) :
    Kills (degree+1) (eval c) := by
  have expand : eval c = ∑ s : Finset (Fin k), c s • monomial s := by
    funext x
    simp [eval,Finset.sum_apply,smul_eq_mul]
  rw [expand]
  apply kills_sum
  intro s _
  by_cases good : s.card ≤ degree
  · exact kills_smul _ _ _ (kills_mono _ _ (Nat.add_le_add_right good 1) _ (kills_monomial s))
  · rw [bound s (Nat.lt_of_not_ge good),zero_smul]
    exact kills_zero _

theorem kills_gradient (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree+1 < s.card → c s = 0)
    (i : Fin k) : Kills (degree+1) (fun x => CubicGauge.gradient c x i) := by
  change Kills (degree+1) (eval (derivative i c))
  apply kills_eval
  intro s large
  unfold derivative
  split
  · rfl
  · rename_i outside
    apply bound
    rw [Finset.card_insert_of_notMem outside]
    omega

end RSGPaper.QuarticDifferenceDegree

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticThirdDerivatives

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticTripleGuard

variable {k : ℕ}

theorem first_add (f : Cube k → Bit) (degree : Kills 4 f) (a a' b c : Cube k) :
    value f (a+a') b c = value f a b c + value f a' b c := by
  have vanish : direction a (direction a' (direction b (direction c f))) = 0 := degree c b a' a
  unfold value mixed
  rw [direction_join,vanish] <;> simp

theorem second_add (f : Cube k → Bit) (degree : Kills 4 f) (a b b' c : Cube k) :
    value f a (b+b') c = value f a b c+value f a b' c := by
  rw [first_comm f a (b+b') c,first_add f degree,first_comm f b a c,first_comm f b' a c]

theorem third_add (f : Cube k → Bit) (degree : Kills 4 f) (a b c c' : Cube k) :
    value f a b (c+c') = value f a b c+value f a b c' := by
  rw [last_comm f a b (c+c'),second_add f degree,last_comm f a c b,last_comm f a c' b]

theorem first_zero (f : Cube k → Bit) (b c : Cube k) : value f 0 b c = 0 := by
  unfold value mixed direction
  rw [add_zero,QuarticCayley.double]

theorem second_zero (f : Cube k → Bit) (a c : Cube k) : value f a 0 c = 0 := by
  rw [first_comm f a 0 c,first_zero]

theorem third_zero (f : Cube k → Bit) (a b : Cube k) : value f a b 0 = 0 := by
  rw [last_comm f a b 0,second_zero]

/-- The mixed third differences of a degree-three coordinate form a trilinear functional. -/
def functional (f : Cube k → Bit) (degree : Kills 4 f) :
    Cube k →ₗ[Bit] Cube k →ₗ[Bit] Cube k →ₗ[Bit] Bit where
  toFun a := {
    toFun b := {
      toFun c := value f a b c
      map_add' c c' := third_add f degree a b c c'
      map_smul' t c := by
        have bit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
        change value f a b (t•c) = t • value f a b c
        rcases bit t with rfl | rfl <;> simp [third_zero]
    }
    map_add' b b' := by
      apply DFunLike.ext
      intro c
      exact second_add f degree a b b' c
    map_smul' t b := by
      apply DFunLike.ext
      intro c
      have bit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
      change value f a (t•b) c = t • value f a b c
      rcases bit t with rfl | rfl <;> simp [second_zero]
  }
  map_add' a a' := by
    apply DFunLike.ext
    intro b
    apply DFunLike.ext
    intro c
    exact first_add f degree a a' b c
  map_smul' t a := by
    apply DFunLike.ext
    intro b
    apply DFunLike.ext
    intro c
    have bit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    change value f (t•a) b c = t • value f a b c
    rcases bit t with rfl | rfl <;> simp [first_zero]

end RSGPaper.QuarticThirdDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticDataTensor

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticThirdDerivatives

variable {k : ℕ}

def form (p : Coefficients k) (u a b c : Cube k) : Bit := dot u (tensor p a b c)

theorem coordinate_degree (p : Coefficients k) (bound : HomogeneousBound p) (i : Fin k) :
    Kills 4 (coordinate (gradient p) i) := kills_gradient p 3 bound i

theorem dot_basis (x : Cube k) (i : Fin k) : dot (e i) x = x i := by
  change (∑ j, indicator {i} j * x j) = _
  simp [indicator,eq_comm]

theorem basis_entry (p : Coefficients k) (i j l q : Fin k) :
    form p (e i) (e j) (e l) (e q) =
      if i ≠ j ∧ i ≠ l ∧ i ≠ q ∧ j ≠ l ∧ j ≠ q ∧ l ≠ q then p {i,q,l,j} else 0 := by
  rw [form,dot_basis]
  have reads (t : Fin k) (c : Coefficients k) : direction (e t) (eval c) = eval (derivative t c) :=
    funext (fun x => (derivative_eval t c x).symm)
  have eval_origin (c : Coefficients k) : eval c 0 = c ∅ := by
    have point : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
    simpa only [point,Finset.powerset_empty,Finset.sum_singleton] using eval_indicator c ∅
  change direction (e j) (direction (e l) (direction (e q) (eval (derivative i p)))) 0 = _
  rw [reads q,reads l,reads j,eval_origin]
  by_cases ij : i = j <;> by_cases il : i = l <;> by_cases iq : i = q <;>
    by_cases jl : j = l <;> by_cases jq : j = q <;> by_cases lq : l = q <;>
    simp_all [derivative,eq_comm]

def linearFirst (p : Coefficients k) (bound : HomogeneousBound p) (b c : Cube k) :
    Cube k →ₗ[Bit] Cube k :=
  LinearMap.pi fun i =>
    LinearMap.flip (LinearMap.flip (functional (coordinate (gradient p) i) (coordinate_degree p bound i)) b) c

def contraction (u : Cube k) : Cube k →ₗ[Bit] Bit where
  toFun := dot u
  map_add' := QuarticFirstPolar.dot_right_add u
  map_smul' t v := QuarticFirstPolar.dot_right_smul u v t

def firstForm (p : Coefficients k) (a b c : Cube k) : Cube k →ₗ[Bit] Bit where
  toFun u := form p u a b c
  map_add' u v := QuarticFirstPolar.dot_left_add u v _
  map_smul' t u := by
    change dot (t • u) (tensor p a b c) = t * dot u (tensor p a b c)
    rw [QuarticFirstPolar.dot_swap (t • u),QuarticFirstPolar.dot_right_smul,
      QuarticFirstPolar.dot_swap (tensor p a b c)]

def secondForm (p : Coefficients k) (bound : HomogeneousBound p) (u b c : Cube k) : Cube k →ₗ[Bit] Bit :=
  (contraction u).comp (linearFirst p bound b c)

theorem form_swap_inputs (p : Coefficients k) (u a b c : Cube k) :
    form p u a b c = form p u b a c := by
  rw [form,form,tensor_comm_first]

theorem form_cycle_inputs (p : Coefficients k) (u a b c : Cube k) :
    form p u a b c = form p u c a b := by
  rw [form,form,tensor_comm_last p a b c,tensor_comm_first p a c b]

theorem linear_ext (f g : Cube k →ₗ[Bit] Bit) (same : ∀ i, f (e i) = g (e i)) : f = g := by
  apply (Pi.basisFun Bit (Fin k)).ext
  intro i
  have point : Pi.basisFun Bit (Fin k) i = e i := by
    funext j
    simp [Pi.basisFun_apply,e,indicator,Pi.single_apply,eq_comm]
  rw [point,same]

end RSGPaper.QuarticDataTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticSliceRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor

variable {side : ℕ}

def named (i : DataIndex side) : Data side := e (index side i)

theorem canonical_entries (weight : Slot side → Bit) : QuarticEntries (potential weight) weight :=
  fun T _ => potential_read weight T

theorem canonical_degree (weight : Slot side → Bit) : HomogeneousBound (potential weight) := by
  intro T large
  by_contra h
  have small := (allowed_support weight (T.map (index side).symm.toEmbedding) h).1
  rw [Finset.card_map] at small
  omega

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCoreCoordinates

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

theorem read_named (i j : DataIndex side) : named i (index side j) = if i = j then 1 else 0 := by
  unfold named
  simp [indicator,eq_comm]

end RSGPaper.QuarticCoreCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

theorem canonical_difference (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    profile M (x+a)+profile M x = profile M a+polar a x := by
  have polarRead := QuarticNormalizeProfile.profile_polar M a x
  change profile M (a+x)+profile M a+profile M x = polar a x at polarRead
  calc
    _ = profile M (x+a)+profile M x+(profile M a+profile M a) := by
      rw [QuarticCayley.double,add_zero]
    _ = profile M a+(profile M (a+x)+profile M a+profile M x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [polarRead]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

theorem complement_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    (x + project keep x) i = if keep i then 0 else x i := by
  have twice : ∀ b : Bit, b+b=0 := by decide
  cases h : keep i <;> simp [project_read,h,twice]

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem first_offset {side : ℕ} (x : Data side) : firstProfile side (a x) = QuarticFirstPolar.polar (a x) (b x) :=
  QuarticFirstPolar.clause_offset (mask side) (firstInput x)

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSliceCoefficients

variable {side : ℕ}

theorem corePart_read (x : Data side) (i : DataIndex side) :
    corePart side x (index side i) = if hasCore i then x (index side i) else 0 := by
  rw [corePart,QuarticMask.project_read,(index side).symm_apply_apply]

theorem auxPart_read (x : Data side) (i : DataIndex side) :
    auxPart side x (index side i) = if hasCore i then 0 else x (index side i) := by
  change (x + (QuarticMask.project (fun j => hasCore ((index side).symm j))) x) (index side i) = _
  rw [QuarticMask.complement_read,(index side).symm_apply_apply]

end RSGPaper.QuarticCoreProjection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticTensorSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticCoreProjection
open QuarticCoreCoordinates

variable {side : ℕ}

def part (side : ℕ) (isCore : Bool) : Data side →ₗ[Bit] Data side :=
  if isCore then corePart side else auxPart side

theorem part_basis (isCore : Bool) (i : DataIndex side) :
    part side isCore (named i) = if hasCore i = isCore then named i else 0 := by
  funext j
  obtain ⟨q,rfl⟩ := (index side).surjective j
  by_cases same : q = i
  · subst q
    cases isCore <;> cases present : hasCore i <;> simp [part, corePart_read, auxPart_read, read_named,present]
  · have zero : named i (index side q) = 0 := by
      rw [read_named,if_neg (Ne.symm same)]
    by_cases selected : hasCore i = isCore <;>
      cases isCore <;> simp [part, corePart_read, auxPart_read,zero,selected]

end RSGPaper.QuarticTensorSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticFreeEntries

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead

variable {side : ℕ}

theorem real_index (g : Group) (i : Fin side) : IsReal (realCoord g i) := i.isLt

theorem real_support_all (slot : Slot side) (i : DataIndex side) (inside : i ∈ realSupport slot) : IsReal i := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
  exact real_index g (slot g)

theorem nonreal_independent (T : Finset (DataIndex side)) (not_all : ¬ ∀ i ∈ T, IsReal i)
    (w w' : Slot side → Bit) :
    channelCoefficients w T = channelCoefficients w' T := by
  have none : ∀ s : Slot side, realSupport s ≠ T := by
    intro s eq
    apply not_all
    intro i inside
    rw [← eq] at inside
    exact real_support_all _ i inside
  rw [channelCoefficients,channelCoefficients,real_vanishes w none,real_vanishes w' none]

end RSGPaper.QuarticFreeEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticAuxTensor

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead
open QuarticCoreProjection
open QuarticTensorSupport
open QuarticCoreHyperplane
open QuarticFreeEntries

variable {side : ℕ}

theorem form_agrees_of_basis (p q : Potential side) (pBound : HomogeneousBound p) (qBound : HomogeneousBound q)
    (A B C D : Data side →ₗ[Bit] Data side)
    (helpers : ∀ i j l r,
      form p (A (e i)) (B (e j)) (C (e l)) (D (e r)) =
        form q (A (e i)) (B (e j)) (C (e l)) (D (e r)))
    (a b c d : Data side) :
    form p (A a) (B b) (C c) (D d) = form q (A a) (B b) (C c) (D d) := by
  have last (i j l) :
      (secondForm p pBound (A (e i)) (B (e j)) (C (e l))).comp D =
        (secondForm q qBound (A (e i)) (B (e j)) (C (e l))).comp D := by
    apply linear_ext
    intro r
    change form p (A (e i)) (D (e r)) (B (e j)) (C (e l)) =
      form q (A (e i)) (D (e r)) (B (e j)) (C (e l))
    exact (form_cycle_inputs p _ _ _ _).symm.trans ((helpers i j l r).trans (form_cycle_inputs q _ _ _ _))
  have third (i j) :
      (secondForm p pBound (A (e i)) (B (e j)) (D d)).comp C =
        (secondForm q qBound (A (e i)) (B (e j)) (D d)).comp C := by
    apply linear_ext
    intro l
    change form p (A (e i)) (C (e l)) (B (e j)) (D d) =
      form q (A (e i)) (C (e l)) (B (e j)) (D d)
    rw [form_swap_inputs p,form_swap_inputs q,form_cycle_inputs p,form_cycle_inputs q]
    exact DFunLike.congr_fun (last i j l) d
  have second (i) :
      (secondForm p pBound (A (e i)) (C c) (D d)).comp B =
        (secondForm q qBound (A (e i)) (C c) (D d)).comp B := by
    apply linear_ext
    intro j
    change form p (A (e i)) (B (e j)) (C c) (D d) = form q (A (e i)) (B (e j)) (C c) (D d)
    rw [form_swap_inputs p,form_swap_inputs q]
    exact DFunLike.congr_fun (third i j) c
  have first : (firstForm p (B b) (C c) (D d)).comp A = (firstForm q (B b) (C c) (D d)).comp A := by
    apply linear_ext
    intro i
    exact DFunLike.congr_fun (second i) b
  exact DFunLike.congr_fun first a

def AgreeOnAux (p q : Potential side) : Prop :=
  ∀ S : Finset (Fin (dataWidth side)), S.card = 4 →
    ∀ i ∈ S, hasCore ((index side).symm i) = false → p S = q S

theorem aux_basis_agree (p q : Potential side) (agree : AgreeOnAux p q) (i j l r : Fin (dataWidth side))
    (aux : hasCore ((index side).symm i) = false) :
    form p (e i) (e j) (e l) (e r) = form q (e i) (e j) (e l) (e r) := by
  rw [basis_entry,basis_entry]
  split
  · rename_i different
    obtain ⟨ij,il,ir,jl,jr,lr⟩ := different
    apply agree {i,r,l,j} _ i (Finset.mem_insert_self _ _) aux
    rw [Finset.card_insert_of_notMem (by simp [ij,il,ir]),
      Finset.card_insert_of_notMem (by simp [Ne.symm lr,Ne.symm jr]),
      Finset.card_insert_of_notMem (by simp [Ne.symm jl]),Finset.card_singleton]
  · rfl

theorem aux_tensor_agree (p q : Potential side) (pBound : HomogeneousBound p) (qBound : HomogeneousBound q)
    (agree : AgreeOnAux p q) (a b c : Data side) :
    auxPart side (tensor p a b c) = auxPart side (tensor q a b c) := by
  have row_agrees : ∀ i j l r : Fin (dataWidth side),
    form p (auxPart side (e i)) (e j) (e l) (e r) =
      form q (auxPart side (e i)) (e j) (e l) (e r) := by
    intro i j l r
    obtain ⟨ı,rfl⟩ := (index side).surjective i
    rw [show auxPart side (e (index side ı)) = if hasCore ı = false then e (index side ı) else 0 from
      part_basis false ı]
    split
    · rename_i aux
      apply aux_basis_agree p q agree
      simpa using aux
    · exact (map_zero (firstForm p _ _ _)).trans (map_zero (firstForm q _ _ _)).symm
  have extended := form_agrees_of_basis p q pBound qBound (auxPart side) LinearMap.id LinearMap.id LinearMap.id row_agrees
  funext i
  obtain ⟨j,rfl⟩ := (index side).surjective i
  rw [auxPart_read,auxPart_read]
  cases present : hasCore j
  · have basis := extended (named j) a b c
    have kept : auxPart side (named j) = named j := by rw [← show part side false = auxPart side from rfl,part_basis,if_pos present]
    change form p (auxPart side (named j)) a b c = form q (auxPart side (named j)) a b c at basis
    rw [kept] at basis
    unfold form named at basis
    rw [dot_basis,dot_basis] at basis
    simpa only [present,Bool.false_eq_true,if_false] using basis
  · rfl

theorem prescribed_agrees (p q : Potential side) (wp wq : Slot side → Bit)
    (hp : QuarticEntries p wp) (hq : QuarticEntries q wq) : AgreeOnAux p q := by
  intro S four i inside aux
  let T := S.map (index side).symm.toEmbedding
  have card : T.card = 4 := (Finset.card_map _).trans four
  have rewrite : T.map (index side).toEmbedding = S := by
    simp [T,Finset.map_map]
  have diff : ¬ ∀ x ∈ T, IsReal x := by
    intro all
    have witness : (index side).symm i ∈ T := Finset.mem_map.mpr ⟨i,inside,rfl⟩
    have real := all _ witness
    cases h : (index side).symm i
    · simp [h,hasCore] at aux
    · simp [h,IsReal] at real
  rw [← rewrite,hp T card,hq T card,nonreal_independent T diff wp wq]

private theorem generated_images {A V W : Type} [AddCommGroup V] [Module Bit V]
    [AddCommGroup W] [Module Bit W] (L : V →ₗ[Bit] W) (f g : A → A → V)
    (agree : ∀ b c, L (f b c) = L (g b c)) :
    (Submodule.span Bit {z | ∃ b c, z = f b c}).map L =
      (Submodule.span Bit {z | ∃ b c, z = g b c}).map L := by
  let generate (t : A → A → V) : Set V := {z | ∃ b c, z = t b c}
  have images : L '' generate f = L '' generate g := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨_,⟨b,c,rfl⟩,rfl⟩
      exact ⟨g b c,⟨b,c,rfl⟩,(agree b c).symm⟩
    · rintro ⟨_,⟨b,c,rfl⟩,rfl⟩
      exact ⟨f b c,⟨b,c,rfl⟩,agree b c⟩
  change (Submodule.span Bit (generate f)).map L = (Submodule.span Bit (generate g)).map L
  rw [Submodule.map_span,Submodule.map_span,images]

theorem contracted_images (p q : Potential side) (pBound : HomogeneousBound p) (qBound : HomogeneousBound q)
    (agree : AgreeOnAux p q) (u : Data side) :
    (contracted p u).map (auxPart side) = (contracted q u).map (auxPart side) :=
  generated_images (auxPart side) (tensor p u) (tensor q u) (aux_tensor_agree p q pBound qBound agree u)

end RSGPaper.QuarticAuxTensor

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticAuxJoint

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead (Potential canonical_degree canonical_entries QuarticEntries)
open QuarticCoreProjection
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAuxTensor
open QuarticAuxSlope
open QuarticLiteralDirection

variable {side : ℕ}

theorem determines_aux (p : Potential side) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticEntries p weight) (u : Data side)
    (is_literal : ∃ slot : Slot side, ∃ sign, u = literal slot sign)
    (guards : ∀ (ℓ : Data side →ₗ[Bit] Bit) (annihilates : Ann u ℓ) (x : Position side),
      measured p u ℓ (QuarticProjectedData.read side x) +
        row u ℓ annihilates (QuarticJointGuards.delta (a u) (firstProfile side) x) = 0) :
    auxPart side (QuarticJointGuards.delta u (gradient p) (QuarticProjectedData.read side (b u))) ∈
      contracted p u := by
  let x := QuarticJointGuards.delta u (gradient p) (QuarticProjectedData.read side (b u))
  have first : QuarticJointGuards.delta (a u) (firstProfile side) (b u) = 0 := by
    calc
      _ = firstProfile side (a u)+QuarticFirstPolar.polar (a u) (b u) :=
        QuarticNativeCorrection.canonical_difference (mask side) (a u) (b u)
      _ = _ := by rw [first_offset,QuarticCayley.double]
  have target : auxPart side x ∈ auxiliarySpan u := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (auxiliarySpan u) (auxPart side x)).mp
    intro ℓ membership
    have vanishes : Ann u ℓ := (Submodule.mem_dualAnnihilator (W := auxiliarySpan u) ℓ).mp membership
    have there := guards ℓ vanishes (b u)
    rwa [first,map_zero,add_zero] at there
  have image_eq : auxiliarySpan u = (contracted p u).map (auxPart side) :=
    contracted_images (model side) p (canonical_degree 0) degree
      (prescribed_agrees (model side) p 0 weight (canonical_entries 0) entries) u
  rw [image_eq] at target
  obtain ⟨y,y_contract,same⟩ := target
  obtain ⟨slot,sign,rfl⟩ := is_literal
  exact same ▸ ((QuarticContractedHyperplane.literal_membership p degree weight entries slot sign y).mp y_contract).2

end RSGPaper.QuarticAuxJoint

end

theorem solution :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
      RSGPaper.QuarticSliceRead.QuarticEntries p weight →
        ∀ (u : RSGPaper.QuarticLiteralDirection.Data side),
          (∃ slot sign, u = RSGPaper.QuarticLiteralDirection.literal slot sign) →
            (∀
                (ℓ :
                  RSGPaper.QuarticLiteralDirection.Data side →ₗ[RSGPaper.BooleanMonomials.Bit]
                    RSGPaper.BooleanMonomials.Bit)
                (annihilates : RSGPaper.QuarticAuxJoint.Ann u ℓ) (x : RSGPaper.QuarticLiteralDirection.Position side),
                RSGPaper.QuarticAuxSlope.measured p u ℓ ((RSGPaper.QuarticProjectedData.read side) x) +
                    (RSGPaper.QuarticAuxJoint.row u ℓ annihilates)
                      (RSGPaper.QuarticJointGuards.delta (RSGPaper.QuarticLiteralDirection.a u)
                        (RSGPaper.QuarticLiteralDirection.firstProfile side) x) =
                  0) →
              (RSGPaper.QuarticCoreProjection.auxPart side)
                  (RSGPaper.QuarticJointGuards.delta u (RSGPaper.CubicGauge.gradient p)
                    ((RSGPaper.QuarticProjectedData.read side) (RSGPaper.QuarticLiteralDirection.b u))) ∈
                RSGPaper.QuarticCoreHyperplane.contracted p u := RSGPaper.QuarticAuxJoint.determines_aux
#print axioms solution
