-- Prove2me | solution 1 for RSGPaper.QuarticNecessity.canonical_needs_assignment
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:22:58.270132+00:00
-- url     : https://prove2.me/submissions/f5ea5550-64aa-4a02-bc80-51d8cd3170eb

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_ef.hex_50.Thm_RSGPaper_QuarticClauseAdjustment_adjusts_clause
import Theorems.hex_ad.hex_d2.Thm_RSGPaper_QuarticClauseOffset_false_literal
import Theorems.hex_65.hex_0f.Thm_RSGPaper_QuarticColoredEdgeKernel_derivative_zero
import Theorems.hex_c2.hex_ce.Thm_RSGPaper_QuarticGroupLifts_lift
import Theorems.hex_4c.hex_62.Thm_RSGPaper_QuarticNormalizationSecond_label_constants
import Theorems.hex_03.hex_03.Thm_RSGPaper_QuarticNormalizedModel_exists_model
import Theorems.hex_a5.hex_82.Thm_RSGPaper_QuarticSecondSupport_forced_inside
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
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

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

theorem eval_sub (a b : Coefficients k) (x : Cube k) :
    eval (a - b) x = eval a x - eval b x := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]

theorem coefficients_zero (coeff : Coefficients k) (evaluates : ∀ x, eval coeff x = 0) :
    ∀ A, coeff A = 0 := by
  classical
  have claim (n : ℕ) : ∀ A : Finset (Fin k), A.card = n → coeff A = 0 := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro A nEq
      have zero := evaluates (indicator A)
      rw [eval_indicator] at zero
      rw [Finset.sum_eq_single A] at zero
      · exact zero
      · intro B takes different
        have subset : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp takes,different⟩
        have card : B.card < A.card := Finset.card_lt_card subset
        exact smaller B.card (nEq ▸ card) B rfl
      · intro fact
        exact (fact (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
  intro A
  exact claim A.card A rfl

theorem eval_injective (k : ℕ) : Function.Injective (@eval k) := by
  intro a b equal
  have zero (x : Cube k) : eval (a - b) x = 0 := by rw [eval_sub, congrFun equal x, sub_self]
  funext A
  exact sub_eq_zero.mp (coefficients_zero (a - b) zero A)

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

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

theorem cancel_twice (u v : Pos t) : u + (u + v) = v := by rw [← add_assoc, add_self, zero_add]

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

theorem dot_single (j : Fin k) (v : Cube k) : dot (indicator {j}) v = v j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ other
    simp [indicator, other]
  · simp

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

theorem dotLinear_read (a b : Cube k) : dotLinear a b = dot a b := by
  simp [dotLinear, dot, LinearMap.sum_apply, smul_eq_mul]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticDirectionSpan

open BooleanMonomials
open CubicGauge

variable {m : ℕ}

private theorem dot_comm (x y : Cube m) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem other (enough : 2 ≤ m) (j : Fin m) : ∃ i : Fin m, i ≠ j := by
  by_cases first : j.val = 0
  · exact ⟨⟨1,by omega⟩,fun same => by have h := congrArg Fin.val same; change 1 = j.val at h; omega⟩
  · exact ⟨⟨0,by omega⟩,fun same => first (congrArg Fin.val same).symm⟩

private theorem coordinate_sum (x : Cube m) : ∑ i, x i • e i = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ ne
    simp [indicator,Ne.symm ne]
  · simp

private def leftIn (m : ℕ) : Cube m →ₗ[Bit] Position m := LinearMap.inl _ _ _
private def rightIn (m : ℕ) : Cube m →ₗ[Bit] Position m :=
  (LinearMap.inr Bit (Cube m) (Cube m × Bit)).comp (LinearMap.inl Bit (Cube m) Bit)

theorem geometry_span (enough : 2 ≤ m) : Submodule.span Bit (geometry (m := m)) = ⊤ := by
  let S : Submodule Bit (Position m) := Submodule.span Bit geometry
  have diagonal (i : Fin m) : ((e i,e i,1) : Position m) ∈ S := by
    apply Submodule.subset_span
    change (1 : Bit) = 1 ∧ dot (e i) (e i) = 1
    rw [dot_single]
    simp [indicator]
  have leftStep (j : Fin m) : ((e j,0,0) : Position m) ∈ S := by
    obtain ⟨i,ne⟩ := other enough j
    have shifted : ((e i+e j,e i,1) : Position m) ∈ S := by
      apply Submodule.subset_span
      change (1 : Bit) = 1 ∧ dot (e i+e j) (e i) = 1
      rw [dot_comm, dot_single]
      simp [indicator,ne]
    have combined := S.add_mem (diagonal i) shifted
    have eq : ((e i,e i,1) : Position m) + (e i+e j,e i,1) = (e j,0,0) := by
      change (e i+(e i+e j), e i+e i, (1 : Bit)+1) = _
      rw [ColorRemovalRigidity.cancel_twice,ColorRemovalRigidity.add_self]
      rfl
    exact eq ▸ combined
  have rightStep (j : Fin m) : ((0,e j,0) : Position m) ∈ S := by
    obtain ⟨i,ne⟩ := other enough j
    have shifted : ((e i,e i+e j,1) : Position m) ∈ S := by
      apply Submodule.subset_span
      change (1 : Bit) = 1 ∧ dot (e i) (e i+e j) = 1
      rw [dot_single]
      simp [indicator,ne]
    have combined := S.add_mem (diagonal i) shifted
    have eq : ((e i,e i,1) : Position m) + (e i,e i+e j,1) = (0,e j,0) := by
      change (e i+e i,e i+(e i+e j),(1 : Bit)+1) = _
      rw [ColorRemovalRigidity.cancel_twice,ColorRemovalRigidity.add_self]
      rfl
    exact eq ▸ combined
  have leftAll (u : Cube m) : ((u,0,0) : Position m) ∈ S := by
    have eq : leftIn m u = ∑ i, u i • leftIn m (e i) := by
      calc
        _ = leftIn m (∑ i, u i • e i) := congrArg (leftIn m) (coordinate_sum u).symm
        _ = _ := by simp only [map_sum,map_smul]
    change leftIn m u ∈ S
    rw [eq]
    exact Submodule.sum_mem S (fun j _ => S.smul_mem _ (leftStep j))
  have rightAll (v : Cube m) : ((0,v,0) : Position m) ∈ S := by
    have eq : rightIn m v = ∑ i, v i • rightIn m (e i) := by
      calc
        _ = rightIn m (∑ i, v i • e i) := congrArg (rightIn m) (coordinate_sum v).symm
        _ = _ := by simp only [map_sum,map_smul]
    change rightIn m v ∈ S
    rw [eq]
    exact Submodule.sum_mem S (fun j _ => S.smul_mem _ (rightStep j))
  let i : Fin m := ⟨0,by omega⟩
  have wOne : ((0,0,1) : Position m) ∈ S := by
    have h := S.add_mem (S.add_mem (diagonal i) (leftStep i)) (rightStep i)
    have eq : ((e i,e i,1) : Position m) + (e i,0,0) + (0,e i,0) = (0,0,1) := by
      change (e i+e i+0,e i+0+e i,(1 : Bit)+0+0) = _
      simp only [add_zero,ColorRemovalRigidity.add_self]
    exact eq ▸ h
  apply top_unique
  rintro ⟨u,v,w⟩ _
  have mem := S.add_mem (S.add_mem (leftAll u) (rightAll v)) (S.smul_mem w wOne)
  have eq : ((u,0,0) : Position m) + (0,v,0) + w • ((0,0,1) : Position m) = (u,v,w) := by
    change (u+0+w•0,0+v+w•0,(0 : Bit)+0+w•(1 : Bit)) = _
    simp [smul_eq_mul]
  exact eq ▸ mem

end RSGPaper.QuarticDirectionSpan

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

theorem kernel_of_high_bit (a b : Position m) (high : a.2.2 = 1) :
    polar a b = 0 ↔ b = 0 ∨ b = a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change s = 1 at high
  subst s
  constructor
  · intro zero
    have vEq : y + t•v = 0 := by
      have h := congrArg Prod.fst zero
      change (1 : Bit)•y + t•v = 0 at h
      simpa only [one_smul] using h
    have uEq : x + t•u = 0 := by
      have h := congrArg (fun w : Position m => w.2.1) zero
      change (1 : Bit)•x + t•u = 0 at h
      simpa only [one_smul] using h
    have first : y = t•v := add_right_cancel (vEq.trans (QuarticCayley.double (t•v)).symm)
    have second : x = t•u := add_right_cancel (uEq.trans (QuarticCayley.double (t•u)).symm)
    have scalar : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    rcases scalar t with rfl | rfl
    · left
      simp only [zero_smul] at first second
      rw [first,second]
      rfl
    · right
      simp only [one_smul] at first second
      rw [first,second]
  · rintro (eq | eq)
    · have xy : x = 0 ∧ y = 0 ∧ t = 0 := Prod.mk.inj eq |> fun h => ⟨h.1,(Prod.mk.inj h.2).1,(Prod.mk.inj h.2).2⟩
      obtain ⟨rfl,rfl,rfl⟩ := xy
      simp [polar,dot]
    · obtain ⟨rfl,remaining⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj remaining
      simp [polar, QuarticCayley.double]

theorem clause_offset (M : Cube m →ₗ[Bit] Cube m) (u : Cube m) :
    profile M (u,0,1) = polar (u,0,1) (u+M u,0,0) := by
  change (1•(0 : Cube m)+M 0,1•u+M u,dot u 0+0) =
    (1•(0 : Cube m)+0•0,1•(u+M u)+0•u,dot u 0+dot (u+M u) 0)
  simp [dot]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

theorem explicit_row_read (a : Position m) (high : a.2.2 = 1)
    (θ : Position m →ₗ[Bit] Bit) (alternating : θ a = 0) (x : Position m) :
    explicitRow θ (polar a x) = θ x := by
  have swap : swapClear (polar a x) = x+x.2.2 • a := by
    change (a.2.2•x.1+x.2.2•a.1,a.2.2•x.2.1+x.2.2•a.2.1,(0 : Bit)) =
      (x.1+x.2.2•a.1,x.2.1+x.2.2•a.2.1,x.2.2+x.2.2*a.2.2)
    rw [high,one_smul,one_smul,mul_one,QuarticCayley.double]
  change θ (swapClear (polar a x)) = θ x
  rw [swap,map_add,map_smul,alternating,smul_zero,add_zero]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {m : ℕ}

@[simp] theorem pairing_u (i : Fin m) (x : Position m) : pairing (uAxis i) x = x.1 i := by
  change dot (e i) x.1 + dot 0 x.2.1 + 0 * x.2.2 = x.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_v (i : Fin m) (x : Position m) : pairing (vAxis i) x = x.2.1 i := by
  change dot 0 x.1 + dot (e i) x.2.1 + 0 * x.2.2 = x.2.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_w (x : Position m) : pairing (wAxis m) x = x.2.2 := by
  simp [wAxis,pairing,dot]

end RSGPaper.QuarticFirstCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticDerivatives

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

theorem read_delta (a : Pos d) (f : Profile d r) (p : Pos d) (i : Fin r) :
    delta a f p i = f p i + f (p+a) i := rfl

theorem delta_zero_direction (f : Profile d r) : delta (0 : Pos d) f = 0 := by
  funext p i
  rw [read_delta,add_zero]
  exact congrFun (add_self (f p)) i

end RSGPaper.QuarticDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open QuarticDerivatives
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

theorem centered_delta {d r : ℕ} (f : Profile d r) (a c x : Pos d) :
    delta a (centered f c) x = delta a f (x+c) := by
  funext j
  simp only [read_delta, centered, Pi.add_apply, add_assoc x a c, add_assoc x c a,
    add_comm a c]
  calc
    _ = f (x+c) j + f (x+(c+a)) j + (f c j+f c j) := by abel
    _ = _ := by rw [QuarticCayley.double,add_zero]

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
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticFactors

variable {I : Type} {A : I → Type}

def Fiber (j : I) (x y : ∀ i, A i) : Prop := ∀ i ≠ j, x i = y i

section Finite

variable [Fintype I] [DecidableEq I]

private def mix (use : Finset I) (x y : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ use then y i else x i

private theorem mix_step (j : I) (use : Finset I) (x y : ∀ i, A i) :
    Fiber j (mix use x y) (mix (insert j use) x y) := by
  intro i ne
  simp [mix, ne]

theorem coordinate_preserved (g : (∀ i, A i) → (∀ i, A i))
    (preserves : ∀ j x y, Fiber j x y → Fiber j (g x) (g y))
    (i : I) (x y : ∀ i, A i) (same : x i = y i) : g x i = g y i := by
  have steps (used : Finset I) (keeps : i ∉ used) : g x i = g (mix used x y) i := by
    induction used using Finset.induction_on with
    | empty =>
      have h : mix ∅ x y = x := funext fun j => by simp [mix]
      rw [h]
    | @insert j used _ ih =>
      have available : i ≠ j := fun eq => keeps (eq ▸ Finset.mem_insert_self j used)
      have smaller : i ∉ used := fun h => keeps (Finset.mem_insert_of_mem h)
      exact (ih smaller).trans (preserves j _ _ (mix_step j used x y) i available)
  have recovered : mix ((Finset.univ : Finset I).erase i) x y = y := by
    funext j
    by_cases hi : j = i
    · subst j
      simp [mix,same]
    · simp [mix,hi]
  have eq := steps ((Finset.univ : Finset I).erase i) (Finset.notMem_erase _ _)
  rwa [recovered] at eq

def component (base : ∀ i, A i) (g : (∀ i, A i) → (∀ i, A i)) (i : I) (a : A i) : A i :=
  g (Function.update base i a) i

theorem component_read (base : ∀ i, A i) (g : (∀ i, A i) → (∀ i, A i))
    (preserves : ∀ j x y, Fiber j x y → Fiber j (g x) (g y))
    (x : ∀ i, A i) (i : I) : component base g i (x i) = g x i :=
  coordinate_preserved g preserves i (Function.update base i (x i)) x (Function.update_self i _ _)

theorem inverse_preserves (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y)
    (j : I) (x y : ∀ i, A i) (h : Fiber j x y) : Fiber j (g.symm x) (g.symm y) := by
  apply (preserves j _ _).mp
  simpa only [Equiv.apply_symm_apply] using h

def factorAction (base : ∀ i, A i) (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y) (i : I) : Equiv.Perm (A i) where
  toFun := component base g i
  invFun := component base g.symm i
  left_inv a := by
    let x := Function.update base i a
    have h : component base g i a = g x i := rfl
    rw [h, component_read base g.symm (inverse_preserves g preserves),Equiv.symm_apply_apply]
    exact Function.update_self i _ _
  right_inv a := by
    let x := Function.update base i a
    have h : component base g.symm i a = g.symm x i := rfl
    rw [h,component_read base g (fun j x y => (preserves j x y).mpr),Equiv.apply_symm_apply]
    exact Function.update_self i _ _

theorem aut_coordinatewise (base : ∀ i, A i) (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y)
    (x : ∀ i, A i) (i : I) : g x i = factorAction base g preserves i (x i) :=
  (component_read base g (fun j x y => (preserves j x y).mpr) x i).symm

end Finite

end RSGPaper.QuarticFactors

end

section

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticGraphSteps

open RSGPaper
open RSGRecognition

variable {d r : Channel → ℕ}

@[simp] theorem primary_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    primaryGeometry j copy a (primary j copy) = a := Pi.single_eq_same _ _

theorem primary_away (j : Channel) (copy : Bool) (a : Pos (d j)) (i : Factor)
    (ne : i ≠ primary j copy) : primaryGeometry j copy a i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at (extra : Bool) :
    binaryGeometry (d := d) extra (.inr extra) = (1 : Pos 1) := Pi.single_eq_same _ _

theorem binary_away (extra : Bool) (i : Factor) (ne : i ≠ .inr extra) :
    binaryGeometry (d := d) extra i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at_primary (extra : Bool) (j : Channel) (copy : Bool) :
    binaryGeometry (d := d) extra (primary j copy) = 0 := binary_away _ _ (by simp)

@[simp] theorem primary_at_extra (j : Channel) (copy : Bool) (a : Pos (d j)) (extra : Bool) :
    primaryGeometry j copy a (.inr extra) = 0 := primary_away _ _ _ _ (by simp)

end RSGPaper.QuarticGraphSteps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticStepUniqueness

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors

variable {d r : Channel → ℕ}

def activePrimaries (p : Positions d) : Finset (Channel × Bool) :=
  Finset.univ.filter fun i => p (primary i.1 i.2) ≠ 0

theorem active_primary (j : Channel) (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (primaryGeometry j copy a) = {(j,copy)} := by
  ext ⟨k,other⟩
  by_cases eq : (k,other) = (j,copy)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [activePrimaries,nz]
  · have ne : primary k other ≠ primary j copy := fun h => eq (Sum.inl.inj h)
    simp [activePrimaries,primary_away j copy a _ ne,eq]

theorem active_binary (extra : Bool) : activePrimaries (binaryGeometry (d := d) extra) = ∅ := by
  ext ⟨_,_⟩
  simp [activePrimaries]

theorem active_clause (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    activePrimaries (clause a) = Finset.univ.image (fun j : Channel => (j,false)) := by
  ext ⟨j,copy⟩
  simp only [activePrimaries,Finset.mem_filter,Finset.mem_univ,true_and]
  cases copy
  · change a j ≠ 0 ↔ (j,false) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp [nz j]
  · change (0 : Pos (d j)) ≠ 0 ↔ (j,true) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp

theorem active_comparison (j : Channel) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (comparison j a) = {(j,false),(j,true)} := by
  ext ⟨k,copy⟩
  by_cases eq : k = j
  · subst k
    cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,nz]
  · cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,eq]

theorem active_guard (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (guard high j copy a) = {(j,copy)} := by
  rw [← active_primary j copy a nz]
  ext ⟨k,other⟩
  simp [activePrimaries,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]

theorem clause_primary_count (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    (activePrimaries (clause a)).card = 7 := by
  rw [active_clause a nz,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem guards_marker (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) : guard high j copy a marker = (1 : Pos 1) := by
  simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply,binary_away (d := d) true marker (by decide)]

theorem high_nonzero {j : Channel} (high : Pos (d j) →ₗ[Bit] Bit) {a : Pos (d j)}
    (one : high a = 1) : a ≠ 0 := by
  intro zero
  rw [zero,map_zero] at one
  exact zero_ne_one one

def constructorOf (p : Positions d) : ℕ :=
  let n := (activePrimaries p).card
  if n = 0 then 0 else if n = 7 then 1 else if n = 2 then 2 else if p marker = 0 then 3 else 4

def Step.constructor : Step d → ℕ
  | .binary _ => 0
  | .clause _ => 1
  | .comparison _ _ => 2
  | .primary _ _ _ => 3
  | .guard _ _ _ => 4

theorem constructor_read (R : Rules d r) (s : Step d) (valid : Valid R s) :
    constructorOf (position R s) = Step.constructor s := by
  cases s with
  | primary j copy a =>
    have nz := high_nonzero (R.high j) (R.geometry_high j a valid)
    simp [constructorOf,position,Step.constructor,active_primary j copy a nz]
  | binary extra => simp [constructorOf,position,Step.constructor,active_binary]
  | clause a =>
    have nz (j : Channel) := high_nonzero (R.high j) (R.clauses_high a valid j)
    simp [constructorOf,position,Step.constructor,clause_primary_count a nz]
  | comparison j a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_comparison j a nz]
  | guard j copy a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_guard R.high j copy a nz,guards_marker]

theorem position_injective (R : Rules d r) (s t : Step d) (validS : Valid R s) (validT : Valid R t)
    (same : position R s = position R t) : s = t := by
  have kind := (constructor_read R s validS).symm.trans
    ((congrArg constructorOf same).trans (constructor_read R t validT))
  have active := congrArg activePrimaries same
  cases s <;> cases t <;> try { simp [Step.constructor] at kind }
  case primary.primary j copy a k other b =>
    change primaryGeometry j copy a = primaryGeometry k other b at same
    change activePrimaries (primaryGeometry j copy a) = activePrimaries (primaryGeometry k other b) at active
    rw [active_primary j copy a (high_nonzero (R.high j) (R.geometry_high j a validS)),
      active_primary k other b (high_nonzero (R.high k) (R.geometry_high k b validT))] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp only [primary_at] at eq
    rw [eq]
  case binary.binary extra other =>
    change binaryGeometry (d := d) extra = binaryGeometry (d := d) other at same
    cases extra <;> cases other <;> try rfl
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
  case clause.clause a b =>
    have eq : a = b := funext fun j => congrFun same (primary j false)
    rw [eq]
  case comparison.comparison j a k b =>
    change comparison j a = comparison k b at same
    change activePrimaries (comparison j a) = activePrimaries (comparison k b) at active
    rw [active_comparison j a validS,active_comparison k b validT] at active
    have mem : (j,false) ∈ ({(k,false),(k,true)} : Finset (Channel × Bool)) := by
      rw [← active]
      simp
    have eq : j = k := by simpa using mem
    subst k
    have read := congrFun same (primary j false)
    simp [comparison,Pi.add_apply,primary_away] at read
    rw [read]
  case guard.guard j copy a k other b =>
    change guard R.high j copy a = guard R.high k other b at same
    change activePrimaries (guard R.high j copy a) = activePrimaries (guard R.high k other b) at active
    rw [active_guard R.high j copy a validS,active_guard R.high k other b validT] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply] at eq
    rw [eq]

end RSGPaper.QuarticStepUniqueness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticStepUniqueness
open ColorRemovalGraph
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem raw_at (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    rawColor R w = some (w.1,rows R s w.2) := by
  have available : ∃ t, Matches R w t := ⟨s,fits⟩
  have equal := position_injective R available.choose s available.choose_spec.1 fits.1
    (available.choose_spec.2.1.trans fits.2.1.symm)
  rw [rawColor,dif_pos available,equal]

theorem raw_exists (R : Rules d r) (w : Vertex d r) :
    rawColor R w ≠ none ↔ ∃ s, Matches R w s := by
  constructor
  · intro h
    by_contra missing
    exact h (by rw [rawColor,dif_neg missing])
  · rintro ⟨s,fits⟩
    rw [raw_at R w s fits]
    exact Option.some_ne_none _

theorem same_step (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : Matches R b s := by
  have known : rawColor R b ≠ none := by
    rw [← same_color]
    exact (raw_exists R a).mpr ⟨s,fits⟩
  obtain ⟨t,other⟩ := (raw_exists R b).mp known
  rw [raw_at R a s fits,raw_at R b t other] at same_color
  have step : s = t := position_injective R s t fits.1 other.1
    (fits.2.1.trans ((Prod.mk.inj (Option.some.inj same_color)).1.trans other.2.1.symm))
  simpa only [step] using other

theorem same_rows (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : rows R s a.2 = rows R s b.2 := by
  have other := same_step R a b s fits same_color
  rw [raw_at R a s fits,raw_at R b s other] at same_color
  exact (Prod.mk.inj (Option.some.inj same_color)).2

theorem classify_color (R : Rules d r) (a b : Vertex d r) :
    classify R a = classify R b ↔ rawColor R a = rawColor R b := by
  by_cases ha : rawColor R a = none <;> by_cases hb : rawColor R b = none
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,Ne.symm hb]
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,colorIndex]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem classify_of_match (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    ∃ i, classify R w = some i := by
  have nonempty := (raw_exists R w).mpr ⟨s,fits⟩
  exact ⟨_,dif_pos nonempty⟩

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticGeometry

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

def Direction (a : Pos d) (x y : Pos d × Lab r) : Prop := x.1 + a = y.1

theorem preserves_position (g : Equiv.Perm (Pos d × Lab r)) (a : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y)
    (x y : Pos d × Lab r) (eq : x.1 = y.1) : (g x).1 = (g y).1 := by
  let z : Pos d × Lab r := (x.1+a,0)
  have first : Direction a (g x) (g z) := (keeps x z).mpr rfl
  have second : Direction a (g y) (g z) := (keeps y z).mpr (by simp only [Direction,z,eq])
  exact add_right_cancel (first.trans second.symm)

def position (g : Equiv.Perm (Pos d × Lab r)) (p : Pos d) : Pos d := (g (p,0)).1

theorem position_read (g : Equiv.Perm (Pos d × Lab r)) (a : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) (x : Pos d × Lab r) :
    (g x).1 = position g x.1 :=
  preserves_position g a keeps x (x.1,0) rfl

theorem position_commutes (g : Equiv.Perm (Pos d × Lab r)) (a p : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) :
    position g (p+a) = position g p + a :=
  ((keeps (p,0) (p+a,0)).mpr rfl).symm

theorem position_translation (g : Equiv.Perm (Pos d × Lab r)) (E : Set (Pos d))
    (basis : Submodule.span (ZMod 2) E = ⊤) (nonempty : E.Nonempty)
    (keeps : ∀ a ∈ E, ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) :
    ∀ x, (g x).1 = x.1 + position g 0 := by
  let M : Submodule (ZMod 2) (Pos d) := {
    carrier := {a | ∀ p, position g (p+a) = position g p + a}
    zero_mem' := by intro p; rw [add_zero, add_zero]
    add_mem' := by
      intro a b ha hb p
      change ∀ p, position g (p+a) = position g p+a at ha
      change ∀ p, position g (p+b) = position g p+b at hb
      change position g (p+(a+b)) = position g p+(a+b)
      rw [← add_assoc, hb (p+a), ha p, add_assoc]
    smul_mem' := by
      intro c a ha p
      have binary : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
      change position g (p+c•a) = position g p+c•a
      rcases binary c with rfl | rfl
      · simp
      · simpa only [one_smul] using ha p
  }
  have inM : Submodule.span (ZMod 2) E ≤ M := Submodule.span_le.mpr fun a ha p =>
    position_commutes g a p (keeps a ha)
  rw [basis] at inM
  obtain ⟨a,ha⟩ := nonempty
  intro x
  have all : x.1 ∈ M := inM Submodule.mem_top
  have eq : position g (0+x.1) = position g 0 + x.1 := all 0
  rw [zero_add,add_comm] at eq
  exact (position_read g a (keeps a ha) x).trans eq

theorem label_translation (f : Lab r → Lab r) (E : Set (Module.Dual (ZMod 2) (Lab r)))
    (spans : Submodule.span (ZMod 2) E = ⊤)
    (row : ∀ ℓ ∈ E, ∀ x, ℓ (f x) = ℓ x + ℓ (f 0)) :
    ∀ x, f x = x + f 0 := by
  intro x
  let K : Submodule (ZMod 2) (Module.Dual (ZMod 2) (Lab r)) := {
    carrier := {ℓ | ℓ (f x) = ℓ (x+f 0)}
    zero_mem' := rfl
    add_mem' := by
      intro a b ha hb
      change a (f x) = a (x+f 0) at ha
      change b (f x) = b (x+f 0) at hb
      change a (f x) + b (f x) = a (x+f 0) + b (x+f 0)
      rw [ha,hb]
    smul_mem' := by
      intro c ℓ h
      change ℓ (f x) = ℓ (x+f 0) at h
      change c • ℓ (f x) = c • ℓ (x+f 0)
      rw [h]
  }
  have inK : Submodule.span (ZMod 2) E ≤ K := Submodule.span_le.mpr fun a ha => by
    change a (f x) = a (x+f 0)
    rw [map_add]
    exact row a ha x
  rw [spans] at inK
  funext j
  exact inK (Submodule.mem_top (x := (LinearMap.proj j : Module.Dual (ZMod 2) (Lab r))))

end RSGPaper.QuarticGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticLane

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

def lane (E : Set (Pos d)) (nozero : 0 ∉ E) : SimpleGraph (Pos d × Lab r) where
  Adj x y := x.1+y.1 ∈ E
  symm := ⟨fun x y h => by simpa only [add_comm] using h⟩
  loopless := ⟨fun x h => by rw [add_self] at h; exact nozero h⟩

theorem span_is_steps (E : Set (Pos d)) {a : Pos d} (inSpan : a ∈ Submodule.span (ZMod 2) E) :
    ∃ w : List (Pos d), (∀ x ∈ w, x ∈ E) ∧ w.sum = a := by
  let S : Submodule (ZMod 2) (Pos d) := {
    carrier := {x | ∃ w : List (Pos d), (∀ a ∈ w, a ∈ E) ∧ w.sum = x}
    zero_mem' := ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
    add_mem' := by
      rintro x y ⟨u,withinU,valueU⟩ ⟨v,withinV,valueV⟩
      refine ⟨u++v,?_ ,?_⟩
      · intro z inside
        exact (List.mem_append.mp inside).elim (withinU z) (withinV z)
      · rw [List.sum_append,valueU,valueV]
    smul_mem' := by
      intro b x hx
      have two : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
      rcases two b with rfl | rfl
      · refine ⟨[],fun _ h => (List.not_mem_nil h).elim,?_⟩
        simp
      · simpa only [one_smul] using hx
  }
  have includes : Submodule.span (ZMod 2) E ≤ S := by
    apply Submodule.span_le.mpr
    intro x h
    refine ⟨[x],?_ ,?_⟩
    · intro a member
      simpa only [List.mem_singleton.mp member] using h
    · simp
  exact includes inSpan

theorem follows (E : Set (Pos d)) (nozero : 0 ∉ E) (w : List (Pos d))
    (all : ∀ a ∈ w, a ∈ E) (p : Pos d) (x : Lab r) :
    (lane (r := r) E nozero).Reachable (p,x) (p+w.sum,x) := by
  induction w generalizing p with
  | nil => simp
  | cons a steps ih =>
    have adjacency : (lane (r := r) E nozero).Adj (p,x) (p+a,x) := by
      change p+(p+a) ∈ E
      rw [cancel_twice]
      exact all a List.mem_cons_self
    have tail := ih (fun z mem => all z (List.mem_cons_of_mem a mem)) (p+a)
    rw [List.sum_cons,← add_assoc]
    exact adjacency.reachable.trans tail

theorem same_position (E : Set (Pos d)) (nozero : 0 ∉ E)
    {a : Pos d} (member : a ∈ E) (p : Pos d) (x y : Lab r) :
    (lane (r := r) E nozero).Reachable (p,x) (p,y) := by
  let mid : Pos d × Lab r := (p+a,0)
  have first : (lane (r := r) E nozero).Adj (p,x) mid := by
    change p+(p+a) ∈ E
    rwa [cancel_twice]
  have next : (lane (r := r) E nozero).Adj (p,y) mid := by
    change p+(p+a) ∈ E
    rwa [cancel_twice]
  exact first.reachable.trans next.symm.reachable

theorem lane_connected (E : Set (Pos d)) (nozero : 0 ∉ E) (spans : Submodule.span (ZMod 2) E = ⊤)
    (nonempty : E.Nonempty) : (lane (r := r) E nozero).Connected := by
  obtain ⟨a,ha⟩ := nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0,0),?_⟩
  rintro ⟨q,y⟩
  have inSpan : q ∈ Submodule.span (ZMod 2) E := by rw [spans]; exact Submodule.mem_top
  obtain ⟨w,all,sums⟩ := span_is_steps E inSpan
  have first := follows E nozero w all (0 : Pos d) (0 : Lab r)
  rw [sums,zero_add] at first
  exact first.trans (same_position E nozero ha q 0 y)

end RSGPaper.QuarticLane

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticFiberGraph

open QuarticFactors

variable {I : Type} {A : I → Type}

def cylinder (i : I) (S : SimpleGraph (A i)) : SimpleGraph ((j : I) → A j) where
  Adj x y := Fiber i x y ∧ S.Adj (x i) (y i)
  symm := ⟨fun _ _ yes => ⟨fun j ne => (yes.1 j ne).symm,S.adj_symm yes.2⟩⟩
  loopless := ⟨fun x yes => (S.ne_of_adj yes.2) (rfl : x i = x i)⟩

theorem reachable_implies_fiber (i : I) (S : SimpleGraph (A i)) {x y : (j : I) → A j}
    (path : (cylinder i S).Reachable x y) :
    Fiber i x y := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact fun _ _ => rfl
  | cons edge tail ih => exact fun j ne => (edge.1 j ne).trans (ih j ne)

variable [DecidableEq I]

def place (i : I) (S : SimpleGraph (A i)) (x : (j : I) → A j) : S →g cylinder i S where
  toFun z := Function.update x i z
  map_rel' := by
    intro u v edge
    refine ⟨fun j ne => ?_,?_⟩
    · rw [Function.update_of_ne ne,Function.update_of_ne ne]
    · change S.Adj (Function.update x i u i) (Function.update x i v i)
      simpa only [Function.update_self] using edge

theorem fiber_implies_reachable (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    {x y : (j : I) → A j} (fiber : Fiber i x y) :
    (cylinder i S).Reachable x y := by
  have lifted := (connected.preconnected (x i) (y i)).map (place i S x)
  have xEq : Function.update x i (x i) = x := by
    funext j
    by_cases eq : j=i
    · subst j
      simp
    · simp [Function.update_of_ne eq]
  have yEq : Function.update x i (y i) = y := by
    funext j
    by_cases eq : j=i
    · subst j
      simp
    · rw [Function.update_of_ne eq, fiber j eq]
  change (cylinder i S).Reachable (Function.update x i (x i)) (Function.update x i (y i)) at lifted
  rwa [xEq,yEq] at lifted

theorem reachable_iff (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    (x y : (j : I) → A j) : (cylinder i S).Reachable x y ↔ Fiber i x y :=
  ⟨reachable_implies_fiber i S,fiber_implies_reachable i S connected⟩

theorem fiber_of_automorphism (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    (g : Equiv.Perm ((j : I) → A j))
    (keeps : ∀ x y, (cylinder i S).Adj (g x) (g y) ↔ (cylinder i S).Adj x y)
    (x y : (j : I) → A j) :
    Fiber i (g x) (g y) ↔ Fiber i x y := by
  rw [← reachable_iff i S connected,← reachable_iff i S connected]
  let forward : cylinder i S →g cylinder i S := ⟨g,fun h => (keeps _ _).mpr h⟩
  let backward : cylinder i S →g cylinder i S := ⟨g.symm,fun {_ _} h => by
    apply (keeps _ _).mp
    simpa only [Equiv.apply_symm_apply] using h⟩
  exact ⟨fun path => by
    have back := path.map backward
    change (cylinder i S).Reachable (g.symm (g x)) (g.symm (g y)) at back
    rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at back,
    fun path => path.map forward⟩

/-- Connected coordinate cylinders connect the full finite product. -/
theorem connected_of_cylinders [Fintype I] (G : SimpleGraph ((j : I) → A j))
    (S : (i : I) → SimpleGraph (A i)) (connected : ∀ i, (S i).Connected)
    (includes : ∀ i, cylinder i (S i) ≤ G) (base : (i : I) → A i) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨base,fun y => ?_⟩
  let mixed (used : Finset I) (i : I) : A i := if i ∈ used then y i else base i
  have steps (used : Finset I) : G.Reachable base (mixed used) := by
    induction used using Finset.induction_on with
    | empty =>
      have start : mixed ∅ = base := funext fun i => by simp [mixed]
      rw [start]
    | @insert i used _ prior =>
      have fiber : Fiber i (mixed used) (mixed (insert i used)) := by
        intro j ne
        simp [mixed,ne]
      have step := fiber_implies_reachable i (S i) (connected i) fiber
      exact prior.trans (step.map (SimpleGraph.Hom.ofLE (includes i)))
  have full : mixed Finset.univ = y := funext fun i => by simp [mixed]
  exact full ▸ steps Finset.univ

end RSGPaper.QuarticFiberGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPaletteGeometry

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticFactors
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

def directions (R : Rules d r) (i : Factor) : Set (Pos (width d i)) :=
  match i with
  | .inl (j,_) => R.geometry j
  | .inr _ => {1}

theorem directions_nonzero (R : Rules d r) (i : Factor) : 0 ∉ directions R i := by
  rcases i with ⟨j,copy⟩ | extra
  · intro zero
    have high := R.geometry_high j 0 zero
    rw [map_zero] at high
    exact zero_ne_one high
  · exact show (0 : Pos 1) ∉ ({1} : Set (Pos 1)) from fun h =>
      zero_ne_one (congrFun (Set.mem_singleton_iff.mp h) 0)

theorem binary_span : Submodule.span Bit ({1} : Set (Pos 1)) = ⊤ := by
  apply top_unique
  intro x _
  have eq : x = x 0 • (1 : Pos 1) := by
    funext i
    have index : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))

def factorGraph (R : Rules d r) (i : Factor) : SimpleGraph (Pos (width d i) × Lab (width r i)) :=
  QuarticLane.lane (directions R i) (directions_nonzero R i)

theorem factor_connected (R : Rules d r)
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (nonempty : ∀ j, (R.geometry j).Nonempty) (i : Factor) : (factorGraph R i).Connected := by
  apply QuarticLane.lane_connected
  · rcases i with ⟨j,copy⟩ | extra
    · exact spans j
    · exact binary_span
  · rcases i with ⟨j,copy⟩ | extra
    · exact nonempty j
    · exact ⟨1,Set.mem_singleton 1⟩

theorem match_geometry (R : Rules d r) (s : Step d) (i : Factor) (x y : Coordinates d r)
    (fiber : Fiber i x y) (valid : Valid R s)
    (at_i : position R s i = (x i).1 + (y i).1)
    (away : ∀ j ≠ i, position R s j = 0)
    (moves : position R s i ≠ 0) : Matches R (assemble x + assemble y) s := by
  refine ⟨valid,?_ ,?_⟩
  · funext j
    change position R s j = (x j).1+(y j).1
    by_cases eq : j = i
    · subst j
      exact at_i
    · rw [away j eq,fiber j eq,QuarticCayley.double]
  · intro j zero
    have ne : j ≠ i := fun eq => moves (eq ▸ zero)
    change (x j).2+(y j).2 = 0
    rw [fiber j ne,QuarticCayley.double]

def coordinateGraph (R : Rules d r) : SimpleGraph (Coordinates d r) :=
  (baseGraph (palette R)).comap assemble

theorem factor_has_step (R : Rules d r) (i : Factor) {x y : Coordinates d r}
    (adjacent : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y) :
    ∃ s, Matches R (assemble x + assemble y) s ∧ position R s i ∈ directions R i ∧
      ∀ j ≠ i, position R s j = 0 := by
  have support : Fiber i x y := adjacent.1
  have allowed : (x i).1 + (y i).1 ∈ directions R i := adjacent.2
  rcases i with ⟨j,copy⟩ | extra
  · let a := (x (primary j copy)).1 + (y (primary j copy)).1
    let s : Step d := .primary j copy a
    have at_i : position R s (primary j copy) = a := primary_at j copy a
    have away (k : Factor) (ne : k ≠ primary j copy) : position R s k = 0 :=
      primary_away j copy a k ne
    have moves : position R s (primary j copy) ≠ 0 := by
      change primaryGeometry j copy a (primary j copy) ≠ 0
      rw [primary_at]
      exact high_nonzero (R.high j) (R.geometry_high j a allowed)
    exact ⟨s,match_geometry R s (primary j copy) x y support allowed at_i away moves,
      at_i.symm ▸ allowed,away⟩
  · let s : Step d := .binary extra
    have eq : (x (.inr extra)).1 + (y (.inr extra)).1 = 1 := Set.mem_singleton_iff.mp allowed
    have at_i : position R s (.inr extra) = (x (.inr extra)).1 + (y (.inr extra)).1 :=
      (binary_at extra).trans eq.symm
    have away (k : Factor) (ne : k ≠ .inr extra) : position R s k = 0 := binary_away extra k ne
    have moves : position R s (.inr extra) ≠ 0 := by
      change binaryGeometry (d := d) extra (.inr extra) ≠ 0
      rw [binary_at]
      intro zero
      exact one_ne_zero (congrFun zero 0)
    exact ⟨s,match_geometry R s (.inr extra) x y support trivial at_i away moves,
      at_i.symm ▸ allowed,away⟩

theorem step_in_factor (R : Rules d r) (i : Factor) (s : Step d) {x y : Coordinates d r}
    (fits : Matches R (assemble x + assemble y) s) (direction : position R s i ∈ directions R i)
    (away : ∀ j ≠ i, position R s j = 0) :
    (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y := by
  have position_read (j : Factor) : position R s j = (x j).1 + (y j).1 := congrFun fits.2.1 j
  refine ⟨fun j ne => ?_,?_⟩
  · have zero := away j ne
    have p := (position_read j).symm.trans zero
    have z : (x j).2 + (y j).2 = 0 := fits.2.2 j zero
    exact Prod.ext (add_right_cancel (p.trans (QuarticCayley.double (y j).1).symm))
      (add_right_cancel (z.trans (QuarticCayley.double (y j).2).symm))
  · change (x i).1 + (y i).1 ∈ directions R i
    rwa [← position_read i]

theorem includes_factor (R : Rules d r) (i : Factor) :
    QuarticFiberGraph.cylinder i (factorGraph R i) ≤ coordinateGraph R := by
  intro x y adjacent
  obtain ⟨s,fits,_,_⟩ := factor_has_step R i adjacent
  exact classify_of_match R _ s fits

def coordinateAction (g : Equiv.Perm (QuarticGraphSteps.Vertex d r)) : Equiv.Perm (Coordinates d r) :=
  assemble.trans (g.trans assemble.symm)

theorem raw_preserved (R : Rules d r) (g : Equiv.Perm (QuarticGraphSteps.Vertex d r))
    (preserves : g ∈ colored (palette R)) (x y : Coordinates d r) :
    rawColor R (assemble (coordinateAction g x) + assemble (coordinateAction g y)) =
      rawColor R (assemble x + assemble y) := by
  apply (classify_color R _ _).mp
  have h := preserves (assemble x) (assemble y)
  change classify R (g (assemble x) + g (assemble y)) = classify R (assemble x + assemble y) at h
  simpa only [coordinateAction,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem preserves_factor (R : Rules d r) (g : Equiv.Perm (QuarticGraphSteps.Vertex d r))
    (preserves : g ∈ colored (palette R)) (i : Factor) (x y : Coordinates d r) :
    let S := QuarticFiberGraph.cylinder i (factorGraph R i)
    S.Adj (coordinateAction g x) (coordinateAction g y) ↔ S.Adj x y := by
  have colors_equal := raw_preserved R g preserves x y
  constructor <;> intro edge
  · obtain ⟨s,fits,dir,away⟩ := factor_has_step R i edge
    exact step_in_factor R i s (same_step R _ _ s fits colors_equal) dir away
  · obtain ⟨s,fits,dir,away⟩ := factor_has_step R i edge
    exact step_in_factor R i s (same_step R _ _ s fits colors_equal.symm) dir away

theorem connected (R : Rules d r) (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (nonempty : ∀ j, (R.geometry j).Nonempty) : (baseGraph (palette R)).Connected := by
  apply (SimpleGraph.Iso.comap assemble (baseGraph (palette R))).connected_iff.mp
  exact QuarticFiberGraph.connected_of_cylinders (coordinateGraph R) (factorGraph R)
    (factor_connected R spans nonempty) (includes_factor R) (fun _ => (0,0))

end RSGPaper.QuarticPaletteGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPositionAction

open RSGPaper
open RSGRecognition
open QuarticFactors
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem named_factor (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (i : Factor) (x y : Coordinates d r)
    (edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y) :
    (coordinateAction g x i).1 + (coordinateAction g y i).1 = (x i).1 + (y i).1 := by
  obtain ⟨s,here,_,_⟩ := factor_has_step R i edge
  have raw := (raw_preserved R g keeps x y).symm
  have image := same_step R _ _ s here raw
  exact (congrFun image.2.1 i).symm.trans (congrFun here.2.1 i)

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

include R keeps spans nonempty in
theorem keeps_fibers (i : Factor) (x y : Coordinates d r) :
    Fiber i (coordinateAction g x) (coordinateAction g y) ↔ Fiber i x y :=
  QuarticFiberGraph.fiber_of_automorphism i (factorGraph R i)
    (factor_connected R spans nonempty i) (coordinateAction g) (preserves_factor R g keeps i) x y

def factorPerm (i : Factor) : Equiv.Perm (Pos (width d i) × Lab (width r i)) :=
  factorAction (fun _ => (0,0)) (coordinateAction g) (keeps_fibers R g keeps spans nonempty) i

theorem factor_read (x : Coordinates d r) (i : Factor) :
    coordinateAction g x i = factorPerm R g keeps spans nonempty i (x i) :=
  aut_coordinatewise _ _ (keeps_fibers R g keeps spans nonempty) x i

theorem named_direction (i : Factor) (a : Pos (width d i)) (allowed : a ∈ directions R i)
    (u v : Pos (width d i) × Lab (width r i)) :
    QuarticGeometry.Direction a (factorPerm R g keeps spans nonempty i u)
      (factorPerm R g keeps spans nonempty i v) ↔ QuarticGeometry.Direction a u v := by
  let base : Coordinates d r := fun _ => (0,0)
  let x := Function.update base i u
  let y := Function.update base i v
  have x_i : x i = u := Function.update_self i u base
  have y_i : y i = v := Function.update_self i v base
  have fibers : Fiber i x y := by
    intro j ne
    simp [x,y,Function.update_of_ne ne]
  have forward_fibers := (keeps_fibers R g keeps spans nonempty i x y).mpr fibers
  have gx_i : coordinateAction g x i = factorPerm R g keeps spans nonempty i u :=
    (factor_read R g keeps spans nonempty x i).trans (congrArg _ x_i)
  have gy_i : coordinateAction g y i = factorPerm R g keeps spans nonempty i v :=
    (factor_read R g keeps spans nonempty y i).trans (congrArg _ y_i)
  have direction_sum (z w : Pos (width d i) × Lab (width r i)) :
      QuarticGeometry.Direction a z w ↔ z.1 + w.1 = a := by
    change z.1+a=w.1 ↔ z.1+w.1=a
    constructor <;> intro e <;> rw [← e,QuarticCayley.cancel_twice]
  simp only [direction_sum]
  constructor
  · intro shift
    have edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj
        (coordinateAction g x) (coordinateAction g y) := ⟨forward_fibers,by
      change (coordinateAction g x i).1+(coordinateAction g y i).1 ∈ directions R i
      rw [gx_i,gy_i,shift]
      exact allowed⟩
    have original := (preserves_factor R g keeps i x y).mp edge
    have read := named_factor R g keeps i x y original
    rw [x_i,y_i,gx_i,gy_i,shift] at read
    exact read.symm
  · intro shift
    have edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y := ⟨fibers,by
      change (x i).1+(y i).1 ∈ directions R i
      rw [x_i,y_i,shift]
      exact allowed⟩
    have read := named_factor R g keeps i x y edge
    rwa [x_i,y_i,gx_i,gy_i,shift] at read

theorem factor_positions (i : Factor) :
    ∃ shift : Pos (width d i), ∀ x, (factorPerm R g keeps spans nonempty i x).1 = x.1 + shift := by
  have spanning : Submodule.span Bit (directions R i) = ⊤ := by
    rcases i with ⟨j,copy⟩ | extra
    · exact spans j
    · exact binary_span
  have used : (directions R i).Nonempty := by
    rcases i with ⟨j,copy⟩ | extra
    · exact nonempty j
    · exact ⟨1,Set.mem_singleton 1⟩
  exact ⟨_,QuarticGeometry.position_translation (factorPerm R g keeps spans nonempty i)
    (directions R i) spanning used (named_direction R g keeps spans nonempty i)⟩

end RSGPaper.QuarticPositionAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticLabelAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticPositionAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem map_member {A B : Type} {f g : A → B} {rows : List A}
    (equal : rows.map f = rows.map g) (a : A) (member : a ∈ rows) : f a = g a := by
  induction rows with
  | nil => simp at member
  | cons b rest ih =>
    have read := List.cons.inj equal
    rcases List.mem_cons.mp member with rfl | tail
    · exact read.1
    · exact ih read.2 tail

private theorem comparison_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    comparison j a (primary j copy) = a := by
  cases copy <;> simp [comparison,Pi.add_apply,primary_away]

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

theorem vertex_read (x : Vertex d r) (i : Factor) :
    ((g x).1 i,(g x).2 i) = factorPerm R g keeps spans nonempty i (x.1 i,x.2 i) := by
  have h := factor_read R g keeps spans nonempty (assemble.symm x) i
  change assemble.symm (g x) i = factorPerm R g keeps spans nonempty i (assemble.symm x i)
  simpa only [coordinateAction,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem comparison_projects (j : Channel) (copy : Bool) (a : Pos (d j)) (nonzero : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (selected : ℓ ∈ R.comparisonRows j a) (p : Pos (d j))
    (u : Lab (r j)) :
    ℓ (factorPerm R g keeps spans nonempty (primary j copy) (p,u)).2 =
      ℓ u + ℓ (factorPerm R g keeps spans nonempty (primary j copy) (p,0)).2 := by
  let i := primary j copy
  let s : Step d := .comparison j a
  let x (v : Lab (r j)) : Vertex d r := (Pi.single i p,Pi.single i v)
  let y : Vertex d r := (Pi.single i p + comparison j a,0)
  have fits (v : Lab (r j)) : Matches R (x v+y) s := by
    refine ⟨nonzero,?_ ,?_⟩
    · change comparison j a = (Pi.single i p : Positions d)+(Pi.single i p+comparison j a)
      rw [QuarticCayley.cancel_twice]
    · intro k zero
      have in_other : k ≠ i := by
        intro eq
        subst k
        change comparison j a (primary j copy) = 0 at zero
        rw [comparison_at] at zero
        exact nonzero zero
      change (Pi.single i v : Labels r) k + 0 = 0
      rw [add_zero, Pi.single_eq_of_ne in_other]
  have input_label (v : Lab (r j)) :
      (x v+y).2 (primary j false) + (x v+y).2 (primary j true) = v := by
    cases copy <;> simp [x,y,i,Pi.single_eq_of_ne]
  have preserves_rows (v : Lab (r j)) :
      ℓ ((g (x v)).2 (primary j false) + (g y).2 (primary j false) +
        ((g (x v)).2 (primary j true) + (g y).2 (primary j true))) = ℓ v := by
    have raw_equal := ((classify_color R _ _).mp (by
      show classify R (g (x v)+g y) = classify R (x v+y)
      exact keeps (x v) y)).symm
    have same := same_rows R (x v+y) (g (x v)+g y) s (fits v) raw_equal
    change (R.comparisonRows j a).map (fun row => row ((x v+y).2 (primary j false) +
      (x v+y).2 (primary j true))) = (R.comparisonRows j a).map (fun row =>
        row ((g (x v)).2 (primary j false) + (g y).2 (primary j false) +
        ((g (x v)).2 (primary j true) + (g y).2 (primary j true)))) at same
    rw [input_label v] at same
    exact (map_member same ℓ selected).symm
  have chosen (v : Lab (r j)) : (g (x v)).2 i = (factorPerm R g keeps spans nonempty i (p,v)).2 := by
    have h := congrArg Prod.snd (vertex_read R g keeps spans nonempty (x v) i)
    simpa [x,i] using h
  have other (v : Lab (r j)) : (g (x v)).2 (primary j (!copy)) = (g (x 0)).2 (primary j (!copy)) := by
    have ne : primary j (!copy) ≠ i := by cases copy <;> simp [i]
    have h (w : Lab (r j)) := congrArg Prod.snd (vertex_read R g keeps spans nonempty (x w) (primary j (!copy)))
    have at_zero (w : Lab (r j)) := h w
    simp [x,Pi.single_eq_of_ne ne] at at_zero
    exact (at_zero v).trans (at_zero 0).symm
  let rest : Bit := ℓ ((g y).2 (primary j false)) + ℓ ((g y).2 (primary j true)) +
    ℓ ((g (x 0)).2 (primary j (!copy)))
  have equation (v : Lab (r j)) :
      ℓ (factorPerm R g keeps spans nonempty i (p,v)).2 + rest = ℓ v := by
    have rearranged := preserves_rows v
    simp only [map_add] at rearranged
    rw [← rearranged]
    dsimp only [rest]
    rw [← chosen v,← other v]
    cases copy <;> dsimp [i] <;> abel
  have at_origin := equation 0
  rw [map_zero] at at_origin
  have same_rest : rest = ℓ (factorPerm R g keeps spans nonempty i (p,0)).2 :=
    add_left_cancel (at_origin.trans (QuarticCayley.double _).symm)
  rw [← same_rest,← equation u,add_assoc,QuarticCayley.double,add_zero]

theorem primary_labels (j : Channel) (copy : Bool) (p : Pos (d j))
    (rows_span : Submodule.span Bit (comparisonForms R j) = ⊤) :
    let f := fun u : Lab (r j) => (factorPerm R g keeps spans nonempty (primary j copy) (p,u)).2
    ∀ u, f u = u + f 0 := by
  apply QuarticGeometry.label_translation _ (comparisonForms R j) rows_span
  rintro ℓ ⟨a,nz,member⟩ u
  exact comparison_projects R g keeps spans nonempty j copy a nz ℓ member p u

end RSGPaper.QuarticLabelAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.QuarticColoredChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticPositionAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

private theorem bit_translation (f : Bit → Bit) (inj : Function.Injective f) (b : Bit) :
    f b = b + f 0 := by
  have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases binary b with rfl | rfl
  · simp
  · have different : f 1 ≠ f 0 := fun eq => one_ne_zero (inj eq)
    rcases binary (f 0) with at_zero | at_zero <;> rcases binary (f 1) with at_one | at_one
    · exact (different (at_one.trans at_zero.symm)).elim
    · simp [at_zero,at_one]
    · rw [at_zero,at_one]
      decide
    · exact (different (at_one.trans at_zero.symm)).elim

private theorem binary_labels (f : Lab 1 → Lab 1) (inj : Function.Injective f) (u : Lab 1) :
    f u = u + f 0 := by
  let observe (b : Bit) := f (fun _ => b) 0
  have eval_injective : Function.Injective (fun x : Lab 1 => x 0) := by
    intro x y eq
    funext i
    have same : i = 0 := Subsingleton.elim _ _
    simpa only [same] using eq
  have obs_injective : Function.Injective observe := by
    intro x y eq
    have functions := inj (eval_injective eq)
    exact congrFun functions 0
  apply eval_injective
  have constant : (fun _ => u 0) = u := eval_injective rfl
  have zero : (fun _ : Fin 1 => (0 : Bit)) = (0 : Lab 1) := rfl
  have offset := bit_translation observe obs_injective (u 0)
  change f (fun _ => u 0) 0 = u 0 + f (fun _ => 0) 0 at offset
  rwa [constant,zero] at offset

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

theorem extra_label_translation (extra : Bool) (p : Pos 1) :
    let label := fun u : Lab 1 => (factorPerm R g keeps spans nonempty (.inr extra) (p,u)).2
    ∀ u, label u = u + label 0 := by
  let i : Factor := .inr extra
  let component := factorPerm R g keeps spans nonempty i
  obtain ⟨shift,translated⟩ := factor_positions R g keeps spans nonempty i
  apply binary_labels
  intro u v same
  have equal : component (p,u) = component (p,v) := by
    apply Prod.ext
    · exact (translated (p,u)).trans (translated (p,v)).symm
    · exact same
  exact congrArg Prod.snd (component.injective equal)

include keeps spans nonempty in
theorem action_shape (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) :
    ∃ (shift : Positions d) (profile : (i : Factor) → Pos (width d i) → Lab (width r i)),
      ∀ x i, coordinateAction g x i = ((x i).1 + shift i, (x i).2 + profile i (x i).1) := by
  let profile (i : Factor) (p : Pos (width d i)) := (factorPerm R g keeps spans nonempty i (p,0)).2
  choose shift positions using fun i => factor_positions R g keeps spans nonempty i
  refine ⟨shift,profile,fun x i => ?_⟩
  rw [factor_read R g keeps spans nonempty x i]
  apply Prod.ext
  · exact positions i (x i)
  · rcases i with ⟨j,copy⟩ | extra
    · exact primary_labels R g keeps spans nonempty j copy (x (primary j copy)).1 (rows_span j) _
    · exact extra_label_translation R g keeps spans nonempty extra (x (.inr extra)).1 _

end RSGPaper.QuarticColoredChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticPrimaryLayout

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticLabelAction
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows

variable {d r data m : ℕ}

theorem geometry_spans (L : Layout d r data m) (enough : 2 ≤ m) :
    Submodule.span Bit (geometrySteps L) = ⊤ := by
  let S := Submodule.span Bit (geometrySteps L)
  have span_image : S.map L.position.toLinearMap = ⊤ := by
    rw [Submodule.map_span]
    change Submodule.span Bit (L.position '' (L.position ⁻¹' geometry)) = ⊤
    rw [Set.image_preimage_eq _ L.position.surjective]
    exact geometry_span enough
  apply top_unique
  intro p _
  have h : L.position p ∈ S.map L.position.toLinearMap := span_image.symm ▸ Submodule.mem_top
  obtain ⟨q,belongs,equal⟩ := h
  exact L.position.injective equal ▸ belongs

theorem geometry_nonempty (L : Layout d r data m) (enough : 2 ≤ m) : (geometrySteps L).Nonempty := by
  let i : Fin m := ⟨0,by omega⟩
  refine ⟨L.position.symm (e i,e i,1),?_⟩
  change L.position (L.position.symm (e i,e i,1)) ∈ geometry
  rw [LinearEquiv.apply_symm_apply]
  change (1 : Bit) = 1 ∧ dot (e i) (e i) = 1
  rw [dot_single]
  simp [BooleanMonomials.indicator]

private abbrev PosIndex (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit

private def axis : PosIndex m → Position m
  | .inl i => uAxis i
  | .inr (.inl i) => vAxis i
  | .inr (.inr _) => wAxis m

private def posBasis (m : ℕ) : Module.Basis (PosIndex m) Bit (Position m) :=
  (Pi.basisFun Bit (Fin m)).prod ((Pi.basisFun Bit (Fin m)).prod (Module.Basis.singleton Unit Bit))

private theorem axis_nonzero (i : PosIndex m) : axis i ≠ 0 := by
  intro zero
  rcases i with i | (i | i)
  · have h := congrArg (fun x : Position m => x.1 i) zero
    simpa [axis,uAxis,BooleanMonomials.indicator] using h
  · have h := congrArg (fun x : Position m => x.2.1 i) zero
    simpa [axis,vAxis,BooleanMonomials.indicator] using h
  · have h := congrArg (fun x : Position m => x.2.2) zero
    simpa [axis,wAxis] using h

private theorem posBasis_apply (i : PosIndex m) (x : Position m) :
    (posBasis m).repr x i = pairing (axis i) x := by
  rcases i with i | (i | i) <;> simp [posBasis,axis,Module.Basis.singleton_repr]

private def labelBasis (L : Layout d r data m) :
    Module.Basis (Fin data ⊕ PosIndex m ⊕ PosIndex m) Bit (Lab r) :=
  ((Pi.basisFun Bit (Fin data)).prod ((posBasis m).prod (posBasis m))).map L.label.symm

private theorem basis_data (L : Layout d r data m) (i : Fin data) :
    (labelBasis L).dualBasis (.inl i) = dataRow L i := by
  apply DFunLike.ext
  intro x
  rw [Module.Basis.dualBasis_apply]
  simp [labelBasis,dataRow]

private theorem basis_quad (L : Layout d r data m) (i : PosIndex m) (which : Bool) :
    (labelBasis L).dualBasis (.inr (if which then .inr i else .inl i)) = quadraticRow L (axis i) which := by
  apply DFunLike.ext
  intro x
  rw [Module.Basis.dualBasis_apply]
  cases which <;> simp [labelBasis,quadraticRow,q₁,q₂,posBasis_apply,pairingRow]

theorem rows_span (L : Layout d r data m) :
    Submodule.span Bit {ℓ | ∃ a : Pos d, a ≠ 0 ∧ ℓ ∈ comparisonRows L a} = ⊤ := by
  let rows : Set (Lab r →ₗ[Bit] Bit) := {ℓ | ∃ a : Pos d, a ≠ 0 ∧ ℓ ∈ comparisonRows L a}
  have preimage_ne (a : Position m) (nz : a ≠ 0) : L.position.symm a ≠ 0 := by
    intro zero
    exact nz (L.position.symm.injective (zero.trans (map_zero L.position.symm).symm))
  have data_mem (i : Fin data) : dataRow L i ∈ rows := by
    have nz : uAxis (L.dataInput i) ≠ 0 := axis_nonzero (.inl (L.dataInput i))
    refine ⟨L.position.symm (uAxis (L.dataInput i)),preimage_ne _ nz,?_⟩
    apply List.mem_append.mpr
    right
    apply List.mem_filterMap.mpr
    exact ⟨i, List.mem_finRange _, by simp⟩
  have quadr_mem (i : PosIndex m) (which : Bool) : quadraticRow L (axis i) which ∈ rows := by
    refine ⟨L.position.symm (axis i),preimage_ne _ (axis_nonzero i),?_⟩
    cases which <;> simp [comparisonRows]
  have basis_mem : Set.range (labelBasis L).dualBasis ⊆ rows := by
    rintro _ ⟨i,rfl⟩
    rcases i with i | (i | i)
    · simpa only [basis_data] using data_mem i
    · have eq : (labelBasis L).dualBasis (.inr (.inl i)) = quadraticRow L (axis i) false := basis_quad L i false
      exact eq.symm ▸ quadr_mem i false
    · have eq : (labelBasis L).dualBasis (.inr (.inr i)) = quadraticRow L (axis i) true := basis_quad L i true
      exact eq.symm ▸ quadr_mem i true
  exact top_unique ((labelBasis L).dualBasis.span_eq ▸ Submodule.span_mono basis_mem)

section Channels

variable {D R T M : Channel → ℕ}

end Channels

end RSGPaper.QuarticPrimaryLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

theorem cubicPolar_is_polar [CharP F 2] (a b : F) :
    (a + b) ^ 3 + a ^ 3 + b ^ 3 = cubicPolar a b := by
  unfold cubicPolar
  have sum : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    calc
      _ = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [pow_succ, sum, add_mul]
  calc
    _ = a * b * (a + b) + (a ^ 3 + a ^ 3) + (b ^ 3 + b ^ 3) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondPolar

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem squarefree_polar (linear : F →ₗ[K] F) (a b : F) :
    squarefreePart linear (a+b) + squarefreePart linear a + squarefreePart linear b =
      fieldPolar a b := by
  change ((a+b)^3+linear (a+b)) + (a^3+linear a) + (b^3+linear b) = cubicPolar a b
  rw [map_add,← cubicPolar_is_polar]
  calc
    _ = (a+b)^3+a^3+b^3+(linear a+linear a)+(linear b+linear b) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero]

theorem second_polar_correct (linear : F →ₗ[K] F) (a b : Position F) :
    secondProfile linear (a+b)+secondProfile linear a+secondProfile linear b = secondPolar a b := by
  rcases a with ⟨x,f,n⟩
  rcases b with ⟨y,g,m⟩
  apply Prod.ext
  · apply DFunLike.ext
    intro z
    change (f+g) (fieldPolar (x+y) z)+f (fieldPolar x z)+g (fieldPolar y z) =
      f (fieldPolar y z)+g (fieldPolar x z)
    simp only [map_add,LinearMap.add_apply]
    calc
      _ = f (fieldPolar y z)+g (fieldPolar x z)+
        (f (fieldPolar x z)+f (fieldPolar x z))+(g (fieldPolar y z)+g (fieldPolar y z)) := by abel
      _ = _ := by simp only [CharTwo.add_self_eq_zero,add_zero]
  · apply Prod.ext
    · change (squarefreePart linear (x+y)+(n+m))+(squarefreePart linear x+n)+
        (squarefreePart linear y+m) = fieldPolar x y
      calc
        _ = squarefreePart linear (x+y)+squarefreePart linear x+squarefreePart linear y+(n+n)+(m+m) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero,squarefree_polar]
    · change (0 : F)+0+0 = 0
      simp

end RSGPaper.QuarticSecondPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem delta_zero (a : A) (f : A → B) (origin : f 0 = 0) : delta a f 0 = f a := by
  simp [delta,origin]

theorem delta_period (a : A) (f : A → B) (x : A) : delta a f (x+a) = delta a f x := by
  rw [delta,delta,add_assoc,QuarticCayley.double,add_zero,add_comm]

theorem linear_part_alternating (a : A) (f : A → B) (ℓ : B →ₗ[Bit] Bit)
    (c : Bit) (θ : A →ₗ[Bit] Bit) (affine : ∀ x, ℓ (delta a f x) = c + θ x) : θ a = 0 := by
  have same := congrArg ℓ (delta_period a f 0)
  rw [zero_add,affine a,affine 0,map_zero] at same
  exact add_left_cancel same

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGaugeCoordinates

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar

abbrev Index (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit
abbrev dimension (m : ℕ) := Fintype.card (Index m)

variable {m : ℕ}

def read (x : Position m) : Index m → Bit
  | .inl i => x.1 i
  | .inr (.inl i) => x.2.1 i
  | .inr (.inr _) => x.2.2

def address (m : ℕ) : Index m ≃ Fin (dimension m) := Fintype.equivFin _

def coordinates (m : ℕ) : Position m ≃ₗ[Bit] Cube (dimension m) where
  toFun x i := read x ((address m).symm i)
  invFun y :=
    (fun i => y (address m (.inl i)),fun i => y (address m (.inr (.inl i))),y (address m (.inr (.inr ()))))
  left_inv x := by
    apply Prod.ext
    · funext i
      change read x ((address m).symm (address m (.inl i))) = x.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Prod.ext
      · funext i
        change read x ((address m).symm (address m (.inr (.inl i)))) = x.2.1 i
        rw [Equiv.symm_apply_apply]
        rfl
      · change read x ((address m).symm (address m (.inr (.inr ())))) = x.2.2
        rw [Equiv.symm_apply_apply]
        rfl
  right_inv y := by
    funext j
    let i := (address m).symm j
    rw [← (address m).apply_symm_apply j]
    change read (_,_,_) ((address m).symm (address m i)) = y (address m i)
    rw [Equiv.symm_apply_apply]
    rcases i with i | (i | i)
    · rfl
    · rfl
    · cases i
      rfl
  map_add' x y := by
    funext j
    change read (x+y) ((address m).symm j) = read x ((address m).symm j) + read y ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl
  map_smul' c x := by
    funext j
    change read (c•x) ((address m).symm j) = c * read x ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl

end RSGPaper.QuarticGaugeCoordinates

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
open QuarticGaugeCoordinates

variable {m : ℕ}

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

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
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticGaugeCoordinates
open QuarticNativeCorrection
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem origin (linear : F →ₗ[K] F) : secondProfile linear 0 = 0 := by
  apply Prod.ext
  · apply DFunLike.ext
    intro x
    change (0 : Dual F) (fieldPolar 0 x) = 0
    rfl
  · apply Prod.ext
    · change squarefreePart linear 0 + 0 = 0
      simp [squarefreePart]
    · rfl

theorem difference (linear : F →ₗ[K] F) (a x : Position F) :
    secondProfile linear (x+a)+secondProfile linear x = secondProfile linear a+secondPolar a x := by
  have pol := second_polar_correct linear a x
  calc
    _ = secondProfile linear (x+a)+secondProfile linear x+(secondProfile linear a+secondProfile linear a) := by
      rw [QuarticCayley.double,add_zero]
    _ = secondProfile linear a+(secondProfile linear (a+x)+secondProfile linear a+secondProfile linear x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [pol]

variable {m : ℕ}

theorem native_difference (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (a x : QuarticDirectionSpan.Position m) :
    native P embed linear (x+a)+native P embed linear x = native P embed linear a+embed (secondPolar (P a) (P x)) := by
  unfold native
  rw [map_add P,← map_add embed,difference,map_add embed]

end RSGPaper.QuarticSecondProfile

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

theorem realSupport_injective : Function.Injective (@realSupport side) := by
  intro first second same
  funext g
  have present : realCoord g (first g) ∈ realSupport second := by
    rw [← same]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
  obtain ⟨h,_,eq⟩ := Finset.mem_image.mp present
  have group : h = g := congrArg dataGroup eq
  subst h
  have index := (Prod.mk.inj (Sum.inl.inj eq)).2
  apply Fin.ext
  exact (congrArg (fun i : Fin (side+1) => i.val) index).symm

theorem realSupport_card (slot : Slot side) : (realSupport slot).card = 4 := by
  unfold realSupport
  have inj : Function.Injective (fun g => realCoord g (slot g)) := by
    intro g h equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

theorem real_and_fixed_disjoint (slot : Slot side) (t : SliceTerm side) : realSupport slot ≠ sliceSupport t := by
  intro equal
  have present : selector (side := side) t.allocation ∈ realSupport slot := by
    rw [equal]
    simp [sliceSupport]
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  cases eq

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

theorem real_read (weight : Slot side → Bit) (slot : Slot side) :
    realQuartic weight (realSupport slot) = weight slot := by
  classical
  unfold realQuartic
  rw [Finset.sum_eq_single slot]
  · simp
  · intro other _ distinct
    exact if_neg fun same => distinct (realSupport_injective same)
  · simp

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

theorem cubic_read (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (three : support.card = 3) : channelCoefficients weight support = fixedCubic side support := by
  have fixed : ∀ term : SliceTerm side, sliceSupport term ≠ support := by
    intro term equal
    rw [← equal,slice_card] at three
    omega
  have real : ∀ slot : Slot side, realSupport slot ≠ support := by
    intro slot equal
    rw [← equal,realSupport_card] at three
    omega
  rw [channelCoefficients,fixed_vanishes fixed,real_vanishes weight real,add_zero,add_zero]

theorem slot_read (weight : Slot side → Bit) (slot : Slot side) :
    channelCoefficients weight (realSupport slot) = weight slot := by
  have diff : realSupport slot ≠ polarityTags side := by
    intro equal
    have sizes := congrArg Finset.card equal
    rw [realSupport_card,polarity_card] at sizes
    omega
  rw [channelCoefficients,fixedCubic,if_neg diff,zero_add,
    fixed_vanishes (fun term => (real_and_fixed_disjoint slot term).symm),zero_add,real_read]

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

theorem firstFields {side : ℕ} (x : Data side) :
    positionFields (dataWidth side) (firstInput x) =
      (dataField x,0,
        QuarticSecondPolar.squarefreePart
          (removeLinearCube (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)) (dataField x) +
        QuarticSecondPolar.fieldPolar (dataField x) (dataField (QuarticClauseBit.excludeGroup (group side) 0 x))) :=
  LinearEquiv.apply_symm_apply _ _

theorem firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (firstInput x)).1 = (splitCube (dataWidth side) (dataWidth side+3)).symm (x,0) := by
  apply (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).injective
  exact congrArg Prod.fst (firstFields x)

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

theorem data_read {side : ℕ} (x : Data side) (i : Fin (dataWidth side)) :
    firstInput x ((layout side).dataInput i) = x i := by
  have same : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [same]
  calc
    _ = (blocks (dataWidth side) (firstInput x)).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read (dataWidth side) (firstInput x) (i.castAdd (dataWidth side+3))).symm
    _ = _ := by rw [firstBlock]; simp [splitCube]

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_square (a : Cube k) (f : Cube k → Bit) : direction a (direction a f) = 0 := by
  funext x
  simp only [direction,add_assoc,QuarticCayley.double,add_zero]
  calc
    _ = (f x+f x)+(f (x+a)+f (x+a)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,Pi.zero_apply]

theorem direction_join (a b : Cube k) (f : Cube k → Bit) (x : Cube k) :
    direction (a+b) f x = direction a f x+direction b f x+direction a (direction b f) x := by
  simp only [direction,add_assoc]
  symm
  calc
    _ = f (x+(a+b))+f x+(f x+f x)+(f (x+a)+f (x+a))+(f (x+b)+f (x+b)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem direction_ignore (a b : Cube k) (f : Cube k → Bit) (ignores : direction a f = 0) :
    direction (b+a) f = direction b f := by
  funext x
  have vanish := congrFun ignores (x+b)
  change f ((x+b)+a)+f (x+b) = 0 at vanish
  have eq : f ((x+b)+a) = f (x+b) :=
    add_right_cancel (vanish.trans (QuarticCayley.double (f (x+b))).symm)
  simp only [direction,← add_assoc,eq]

theorem gradient_axis (c : Coefficients k) (i : Fin k) :
    coordinate (gradient c) i = direction (e i) (eval c) := by
  funext x
  exact derivative_eval i c x

/-- The triple scalar guard reads the mixed third squarefree derivative of the potential. -/
theorem triple_row (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x =
      direction (e i) (direction (e j) (direction (e l) (eval c))) x := by
  let f := eval c
  let a := e i+e j+e l
  have i_read : direction a (direction (e i) f) = direction (e j+e l) (direction (e i) f) := by
    have reorder : a = (e j+e l)+e i := by dsimp [a]; abel
    rw [reorder,direction_ignore (e i) _ _ (direction_square (e i) f)]
  have j_read : direction a (direction (e j) f) = direction (e i+e l) (direction (e j) f) := by
    have reorder : a = (e i+e l)+e j := by dsimp [a]; abel
    rw [reorder,direction_ignore (e j) _ _ (direction_square (e j) f)]
  have l_read : direction a (direction (e l) f) = direction (e i+e j) (direction (e l) f) :=
    direction_ignore _ _ _ (direction_square (e l) f)
  unfold scalar
  rw [QuarticFirstPolar.dot_left_add,QuarticFirstPolar.dot_left_add,dot_single i,dot_single j,dot_single l]
  change direction a (coordinate (gradient c) i) x + direction a (coordinate (gradient c) j) x +
    direction a (coordinate (gradient c) l) x = direction (e i) (direction (e j) (direction (e l) f)) x
  rw [gradient_axis c i,gradient_axis c j,gradient_axis c l]
  change direction a (direction (e i) f) x + direction a (direction (e j) f) x +
    direction a (direction (e l) f) x = _
  rw [i_read,j_read,l_read,direction_join,direction_join,direction_join]
  simp only [direction_commute (e j) (e i),direction_commute (e l) (e i),direction_commute (e l) (e j)]
  let ij := direction (e i) (direction (e j) f) x
  let il := direction (e i) (direction (e l) f) x
  let jl := direction (e j) (direction (e l) f) x
  let triple := direction (e i) (direction (e j) (direction (e l) f)) x
  change (ij+il+triple)+(ij+jl+triple)+(il+jl+triple)=triple
  calc
    _ = triple+(ij+ij)+(il+il)+(jl+jl)+(triple+triple) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem triple_row_eval (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = eval (tripleCoefficients c i j l) x := by
  have read (coord : Fin k) (coeff : Coefficients k) :
      eval (derivative coord coeff) = direction (e coord) (eval coeff) :=
    funext (derivative_eval coord coeff)
  rw [triple_row,tripleCoefficients,read i,read j,read l]

theorem triple_coeff_read (c : Coefficients k) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (S : Finset (Fin k)) :
    tripleCoefficients c i j l S =
      if i ∉ S ∧ j ∉ S ∧ l ∉ S then c (insert l (insert j (insert i S))) else 0 := by
  classical
  by_cases im : i ∈ S
  · simp [tripleCoefficients,derivative,im]
  · by_cases jm : j ∈ S
    · simp [tripleCoefficients,derivative,im,jm]
    · by_cases lm : l ∈ S
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij]
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij,Ne.symm il,Ne.symm jl]

theorem triple_coeff_affine (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (S : Finset (Fin k)) (large : 1 < S.card) :
    tripleCoefficients c i j l S = 0 := by
  rw [triple_coeff_read c ij il jl]
  split
  · rename_i missing
    have j_new : j ∉ insert i S := by simp [Ne.symm ij,missing.2.1]
    have l_new : l ∉ insert j (insert i S) := by simp [Ne.symm il,Ne.symm jl,missing.2.2]
    apply bound
    rw [Finset.card_insert_of_notMem l_new,Finset.card_insert_of_notMem j_new,
      Finset.card_insert_of_notMem missing.1]
    omega
  · rfl

theorem eval_affine_coeffs (c : Coefficients k) (degree : ∀ S, 1 < S.card → c S = 0) (x : Cube k) :
    eval c x = c ∅ + ∑ j : Fin k, c {j} * x j := by
  classical
  let singletons := (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k)))
  let affine := insert (∅ : Finset (Fin k)) singletons
  have excludes : (∅ : Finset (Fin k)) ∉ singletons := by
    intro member
    obtain ⟨j,_,equal⟩ := Finset.mem_image.mp member
    exact Finset.singleton_ne_empty _ equal
  have ignore (S : Finset (Fin k)) (_ : S ∈ Finset.univ) (outside : S ∉ affine) : c S * monomial S x = 0 := by
    have big : 1 < S.card := by
      by_contra h
      have shapes : S.card = 0 ∨ S.card = 1 := by omega
      rcases shapes with none | one
      · exact outside (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp none)))
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
        exact outside (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [degree S big,zero_mul]
  unfold eval
  rw [← Finset.sum_subset (Finset.subset_univ affine) ignore]
  change (∑ S ∈ insert (∅ : Finset (Fin k)) singletons, c S * monomial S x) = _
  rw [Finset.sum_insert excludes]
  change c ∅ * monomial ∅ x +
    (∑ S ∈ (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k))), c S * monomial S x) = _
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  simp [monomial]

/-- A triple guard has an explicit affine offset and one linear coefficient per complementary axis. -/
theorem triple_affine_row (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = c {l,j,i} +
      ∑ q : Fin k, tripleCoefficients c i j l {q} * x q := by
  rw [triple_row_eval,eval_affine_coeffs (tripleCoefficients c i j l) (triple_coeff_affine c bound ij il jl)]
  rw [triple_coeff_read c ij il jl]
  simp

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticTripleRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticTripleGuard
open QuarticNativeCorrection

variable {m k : ℕ}

theorem dataSlope_read (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k) (a x : Position m) :
    dataSlope P c a x = scalar (P a) (gradient c) (P x) := by
  simp only [dataSlope,dotLinear_read,QuarticJointGuards.delta,map_add,scalar,dot_right_add]

theorem dataSlope_affine (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (projection : P a = e i+e j+e l) (x : Position m) :
    dataSlope P c a x = c {l,j,i} + (linearRow c i j l).comp P x := by
  rw [dataSlope_read,projection,triple_affine_row c degree ij il jl]
  simp [linearRow,smul_eq_mul]

/-- The fixed affine part of a triple derivative can be imposed by an explicit joint row. -/
theorem explicit_constraint (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (high : a.2.2 = 1) (projection : P a = e i+e j+e l) :
    Constraint M P a (QuarticGuardRows.explicitRow ((linearRow c i j l).comp P)) (c {l,j,i}) c := by
  let θ := (linearRow c i j l).comp P
  have affine (x : Position m) : dataSlope P c a x = c {l,j,i} + θ x :=
    dataSlope_affine P c degree ij il jl a projection x
  have alternating := QuarticJointGuards.linear_part_alternating a (fun p => gradient c (P p))
    (dotLinear (P a)) (c {l,j,i}) θ affine
  let ρ := QuarticGuardRows.explicitRow θ
  have read := QuarticGuardRows.explicit_row_read a high θ alternating
  intro x
  change dataSlope P c a x + ρ (QuarticJointGuards.delta a (profile M) x) = _
  rw [affine]
  change c {l,j,i} + θ x + ρ (profile M (x+a)+profile M x) = _
  rw [canonical_difference,map_add,read]
  calc
    _ = c {l,j,i}+ρ (profile M a)+(θ x+θ x) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,ρ,θ]

/-- Equal guarded triple slopes recover the cubic entry and all quartic entries extending it. -/
theorem forced_coefficients (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k)
    (onto : Function.Surjective P) (c c₀ : Coefficients k) {i j l : Fin k}
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (a : Position m) (projection : P a = e i+e j+e l)
    (ρ : Position m →ₗ[Bit] Bit) (constant : Bit)
    (fixed : Constraint M P a ρ constant c₀) (actual : Constraint M P a ρ constant c) :
    c {l,j,i} = c₀ {l,j,i} ∧ ∀ q, q ≠ i → q ≠ j → q ≠ l → c {l,j,i,q} = c₀ {l,j,i,q} := by
  have equals (x : Position m) : dataSlope P c a x = dataSlope P c₀ a x :=
    add_right_cancel ((actual x).trans (fixed x).symm)
  have evals : eval (tripleCoefficients c i j l) = eval (tripleCoefficients c₀ i j l) := by
    funext y
    obtain ⟨x,rfl⟩ := onto y
    have same := equals x
    rw [dataSlope_read,dataSlope_read,projection,triple_row_eval,triple_row_eval] at same
    exact same
  have coeffs := eval_injective k evals
  constructor
  · have zero := congrFun coeffs ∅
    rw [triple_coeff_read c ij il jl,triple_coeff_read c₀ ij il jl] at zero
    simpa using zero
  · intro q qi qj ql
    have one := congrFun coeffs {q}
    rw [triple_coeff_read c ij il jl,triple_coeff_read c₀ ij il jl] at one
    simpa [Ne.symm qi,Ne.symm qj,Ne.symm ql] using one

end RSGPaper.QuarticTripleRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

theorem read_surjective (side : ℕ) : Function.Surjective (read side) :=
  fun x => ⟨lift side x,lift_at side x⟩

theorem reads_a {side : ℕ} (x : Data side) : read side (a x) = x := by
  funext i
  exact data_read x i

end RSGPaper.QuarticProjectedData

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
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

theorem profile_delta (p : Coefficients (dataWidth side)) (a x : Position side) :
    QuarticJointGuards.delta a (profile p) x =
      QuarticJointGuards.delta (read side a) (gradient p) (read side x) := by
  unfold QuarticJointGuards.delta profile
  rw [map_add]

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection
open QuarticGaugeCoordinates

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem native_origin (data : ℕ) : QuarticNativeSecond.profile data 0 = 0 := by
  unfold QuarticNativeSecond.profile QuarticSecondProfile.native
  rw [map_zero,QuarticSecondProfile.origin,map_zero]

theorem canonical_difference (data : ℕ) (a x : Native data) :
    QuarticJointGuards.delta a (QuarticNativeSecond.profile data) x =
      QuarticNativeSecond.profile data a + nativePolar data a x :=
  QuarticSecondProfile.native_difference _ _ _ a x

theorem polar_diag (data : ℕ) (a : Native data) : nativePolar data a a = 0 := by
  have base := canonical_difference data a a
  unfold QuarticJointGuards.delta at base
  rw [QuarticCayley.double,native_origin,zero_add] at base
  exact add_left_cancel (base.symm.trans (add_zero _).symm)

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticRootAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticColoredChart
open QuarticLabelAction
open ColorRemovalAction
open ColorRemovalAutomorphisms
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

structure Pure (g : Equiv.Perm (Vertex d r)) (f : Profiles d r) : Prop where
  fixes_positions : ∀ x, (g x).1 = x.1
  label : ∀ x i, (g x).2 i = x.2 i + f i (x.1 i)

theorem pure_at_root (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (nonempty : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) (root : g 0 = 0) :
    ∃ f : Profiles d r, Pure g f ∧ ∀ i, f i 0 = 0 := by
  obtain ⟨shift,f,shape⟩ := action_shape R g keeps spans nonempty rows_span
  have read (x : Vertex d r) (i : Factor) :
      ((g x).1 i,(g x).2 i) = (x.1 i+shift i,x.2 i+f i (x.1 i)) := by
    have h := shape (assemble.symm x) i
    rw [coordinateAction,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at h
    exact h
  have pure (i : Factor) : shift i = 0 := by
    have h := congrArg Prod.fst (read 0 i)
    rw [root] at h
    change 0 = 0 + shift i at h
    simpa using h.symm
  have origin (i : Factor) : f i 0 = 0 := by
    have h := congrArg Prod.snd (read 0 i)
    rw [root] at h
    change 0 = 0 + f i 0 at h
    simpa using h.symm
  refine ⟨f,⟨fun x => funext fun i => ?_,fun x i => congrArg Prod.snd (read x i)⟩,origin⟩
  simpa only [pure i,add_zero] using congrArg Prod.fst (read x i)

theorem active_marker (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (f : Profiles d r)
    (pure : Pure g f) (origin : ∀ i, f i 0 = 0)
    (moves : ∀ x, (baseGraph (palette R)).Adj 0 x → g x ≠ x) : f marker 1 (0 : Fin 1) = 1 := by
  let vertex : Vertex d r := (binaryGeometry false,0)
  have fits : Matches R vertex (.binary false) := ⟨trivial,rfl,fun _ _ => rfl⟩
  have adjacent : (baseGraph (palette R)).Adj 0 vertex := by
    change ∃ k, classify R (0+vertex) = some k
    rw [zero_add]
    exact classify_of_match R vertex _ fits
  have nonzero : f marker 1 (0 : Fin 1) ≠ 0 := by
    intro vanishes
    apply moves vertex adjacent
    refine Prod.ext (pure.fixes_positions vertex) (funext fun i => ?_)
    rw [pure.label]
    change 0 + f i (binaryGeometry false i) = 0
    rw [zero_add]
    by_cases same : i = marker
    · subst i
      rw [binary_at]
      funext k
      have index : k = 0 := Subsingleton.elim _ _
      change f marker 1 k = 0
      rwa [index]
    · rw [binary_away false i same,origin]
  have bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  exact (bit _).resolve_left nonzero

theorem guard_equation (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (origin : ∀ i, f i 0 = 0) (marked : f marker 1 (0 : Fin 1) = 1)
    (j : Channel) (copy : Bool) (a : Pos (d j)) (used : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (c : Bit) (listed : (ℓ,c) ∈ R.guardRows j copy a) (p : Pos (d j)) :
    ℓ (f (primary j copy) (p+a) + f (primary j copy) p) = c := by
  let i := primary j copy
  let s : Step d := .guard j copy a
  let x : Vertex d r := (primaryGeometry j copy p,0)
  let y : Vertex d r := (primaryGeometry j copy p+position R s,0)
  have fits : Matches R (x+y) s := by
    refine ⟨used,?_,?_⟩
    · exact (QuarticCayley.cancel_twice (primaryGeometry j copy p) (position R s)).symm
    · intro k _
      change (0 : Lab (width r k)) + 0 = 0
      exact add_zero _
  have raw_equal := ((classify_color R _ _).mp (by
    show classify R (g x+g y) = classify R (x+y)
    exact keeps x y)).symm
  have same := same_rows R (x+y) (g x+g y) s fits raw_equal
  change (R.guardRows j copy a).map (fun row => row.1 ((x+y).2 i) + row.2 * (x+y).2 marker (0 : Fin 1)) =
    (R.guardRows j copy a).map (fun row => row.1 ((g x+g y).2 i) + row.2 * (g x+g y).2 marker (0 : Fin 1)) at same
  have value := map_member same (ℓ,c) listed
  have at_i : position R s i = a := by
    change QuarticGraphSteps.guard R.high j copy a i = a
    simp [QuarticGraphSteps.guard,i,Pi.add_apply,Pi.smul_apply]
  have at_marker : position R s marker = 1 := guards_marker R.high j copy a
  have label_i : (g x+g y).2 i = f i p + f i (p+a) := by
    change (g x).2 i + (g y).2 i = _
    rw [pure.label,pure.label]
    change (0+f i (primaryGeometry j copy p i)) +
      (0+f i (primaryGeometry j copy p i+position R s i)) = _
    rw [at_i]
    simp [i]
  have label_marker : (g x+g y).2 marker (0 : Fin 1) = 1 := by
    change ((g x).2 marker + (g y).2 marker) (0 : Fin 1) = _
    rw [pure.label,pure.label]
    change ((0+f marker (primaryGeometry j copy p marker)) +
      (0+f marker (primaryGeometry j copy p marker+position R s marker))) (0 : Fin 1) = _
    rw [at_marker]
    simp [origin,marked]
  change ℓ (0+0) + c * ((0 : Lab 1)+0) (0 : Fin 1) =
    ℓ ((g x+g y).2 i) + c * (g x+g y).2 marker (0 : Fin 1) at value
  simp only [zero_add,map_zero,Pi.zero_apply,mul_zero, label_i,label_marker,mul_one] at value
  rw [add_comm (f i (p+a))]
  exact add_right_cancel (value.symm.trans (QuarticCayley.double c).symm)

end RSGPaper.QuarticRootAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticProfileKernel

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem pure_representation (g : Equiv.Perm (Vertex d r)) (f : Profiles d r) (pure : Pure g f) :
    g = pureAut f := by
  apply Equiv.ext
  intro x
  exact Prod.ext (pure.fixes_positions x) (funext fun i => pure.label x i)

end RSGPaper.QuarticProfileKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGenerators

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem position_zero : positionTranslation (r := r) (0 : Positions d) = 1 := by
  apply Equiv.ext
  intro x
  exact zero_add x

theorem pure_zero : pureAut (0 : Profiles d r) = 1 := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (add_zero x.2)

theorem pure_add (f g : Profiles d r) : pureAut (f+g) = pureAut f * pureAut g := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rfl
  · funext i
    change x.2 i+(f i (x.1 i)+g i (x.1 i)) = (x.2 i+g i (x.1 i))+f i (x.1 i)
    abel

end RSGPaper.QuarticGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticWitnessKernel

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators
open QuarticDerivatives

variable {d r : Channel → ℕ}

def translate {n m : ℕ} (a : Pos n) : Profile n m →ₗ[Bit] Profile n m :=
  LinearMap.funLeft Bit (Lab m) (fun x => x+a)

theorem read_translate {n m : ℕ} (a : Pos n) (f : Profile n m) :
    translate a f = f+delta a f := by
  funext x
  change f (x+a) = f x+(f x+f (x+a))
  rw [QuarticCayley.cancel_twice]

def shifted (a : Positions d) (f : Profiles d r) : Profiles d r :=
  fun i => translate (a i) (f i)

variable {s : Profiles d r}

theorem act_apply (a : Positions d) (f : Profiles d r) (x : Vertex d r) :
    act a f x = (x.1+a,x.2+evaluate f x.1) := by
  change (a+x.1,0+(x.2+evaluate f x.1)) = _
  rw [add_comm a,zero_add]

theorem act_mul (a b : Positions d) (f g : Profiles d r) :
    act a f * act b g = act (a+b) (g+shifted b f) := by
  apply Equiv.ext
  intro x
  change act a f (act b g x) = _
  rw [act_apply a f,act_apply b g,act_apply (a+b)]
  apply Prod.ext
  · change x.1+b+a = x.1+(a+b)
    rw [add_assoc,add_comm b a]
  · funext i
    change x.2 i+g i (x.1 i)+f i (x.1 i+b i) = x.2 i+(g i (x.1 i)+f i (x.1 i+b i))
    rw [add_assoc]

theorem act_inv_apply (a : Positions d) (f : Profiles d r) :
    (act a f)⁻¹ = act a (shifted a f) := by
  have shift_twice : shifted a (shifted a f) = f := by
    funext i x
    change f i (x+a i+a i) = f i x
    rw [add_assoc,QuarticCayley.double,add_zero]
  have inverse : act a f * act a (shifted a f) = 1 := by
    rw [act_mul,QuarticCayley.double,QuarticCayley.double]
    simp [act,position_zero,pure_zero]
  exact inv_eq_iff_mul_eq_one.mpr inverse

end RSGPaper.QuarticWitnessKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalProfiles

open BooleanMonomials
open CubicGauge
open QuarticRootAction
open QuarticPrimaryLayout
open QuarticGraphSteps (Channel Factor)
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSliceCoefficients

variable {side : ℕ}

theorem decode_encode (f : Position side → Label side) : decode (encode f) = f := by
  funext x
  simp [decode,encode]

theorem encode_decode (f : Profile (posWidth side) (labWidth side)) : encode (decode f) = f := by
  funext x
  simp [decode,encode]

theorem decode_delta (a : Pos (posWidth side)) (f : Profile (posWidth side) (labWidth side)) :
    decode (delta a f) =
      QuarticJointGuards.delta ((layout side).position a) (decode f) := by
  funext x
  change (layout side).label (f ((layout side).position.symm x)+f ((layout side).position.symm x+a)) =
    (layout side).label (f ((layout side).position.symm (x+(layout side).position a))) +
      (layout side).label (f ((layout side).position.symm x))
  rw [map_add,map_add,LinearEquiv.symm_apply_apply]
  exact add_comm _ _

theorem read_decode (f : Profile (posWidth side) (labWidth side)) (x : Pos (posWidth side)) :
    decode f ((layout side).position x) = (layout side).label (f x) := by
  simp [decode]

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1790000

noncomputable section

namespace RSGPaper.QuarticGroupLifts

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticColoredChart
open QuarticProductChart
open QuarticLabelAction
open QuarticPaletteGeometry
open QuarticWitnessKernel
open QuarticDerivatives
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

local notation "actF" => QuarticWitnessKernel.act

theorem act_zero (f : Profiles d r) : actF (0 : Positions d) f = pureAut f := by
  simp [QuarticWitnessKernel.act,QuarticGenerators.position_zero]

theorem shifted_zero (f : Profiles d r) : shifted (0 : Positions d) f = f := by
  funext i x
  change f i (x+0) = _
  rw [add_zero]

theorem shifted_add (a : Positions d) (f g : Profiles d r) :
    shifted a (f+g) = shifted a f+shifted a g := by
  funext i
  exact map_add (QuarticWitnessKernel.translate (a i)) (f i) (g i)

theorem conjugation (a : Positions d) (q f : Profiles d r) :
    actF a q * pureAut f * (actF a q)⁻¹ = pureAut (shifted a f) := by
  rw [act_inv_apply,← act_zero f,act_mul,add_zero,shifted_zero,act_mul,QuarticCayley.double,
    shifted_add,act_zero]
  have cancel : shifted a q + (shifted a f+shifted a q) = shifted a f := by
    rw [add_comm (shifted a f) (shifted a q),QuarticCayley.cancel_twice]
  rw [cancel]

def differentiate (a : Positions d) (f : Profiles d r) : Profiles d r := fun i => delta (a i) (f i)

theorem only_factor (H : Subgroup (Equiv.Perm (Vertex d r))) (a : Positions d) (q f : Profiles d r)
    (shift : actF a q ∈ H) (pure : pureAut f ∈ H) :
    pureAut (differentiate a f) ∈ H := by
  have translated : pureAut (shifted a f) ∈ H := by
    rw [← conjugation a q f]
    exact H.mul_mem (H.mul_mem shift pure) (H.inv_mem shift)
  have combined := H.mul_mem translated pure
  rw [← QuarticGenerators.pure_add] at combined
  have repr : shifted a f+f = differentiate a f := by
    funext i
    change QuarticWitnessKernel.translate (a i) (f i)+f i = delta (a i) (f i)
    rw [read_translate,add_comm (f i) (delta (a i) (f i)),add_assoc,QuarticCayley.double,add_zero]
  rwa [repr] at combined

theorem derivative_single (f : Profiles d r) (i : Factor) (a : Pos (width d i)) :
    differentiate (Pi.single i a) f = Pi.single i (delta a (f i)) := by
  funext j
  by_cases equal : j = i
  · subst j
    simp [differentiate]
  · rw [differentiate,Pi.single_eq_of_ne equal,Pi.single_eq_of_ne equal,delta_zero_direction]

end RSGPaper.QuarticGroupLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1770000

namespace RSGPaper.QuarticLocalWitnessSpace

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGroupLifts
open QuarticWitnessKernel

variable {d r : Channel → ℕ}

def pureSpace (H : Subgroup (Equiv.Perm (Vertex d r))) : Submodule Bit (Profiles d r) where
  carrier := {f | pureAut f ∈ H}
  zero_mem' := by
    change pureAut (0 : Profiles d r) ∈ H
    rw [QuarticGenerators.pure_zero]
    exact H.one_mem
  add_mem' := by
    intro f g first second
    change pureAut (f+g) ∈ H
    rw [QuarticGenerators.pure_add]
    exact H.mul_mem first second
  smul_mem' := by
    intro s f has
    have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    change pureAut (s•f) ∈ H
    rcases bit s with rfl | rfl
    · rw [zero_smul,QuarticGenerators.pure_zero]
      exact H.one_mem
    · rwa [one_smul]

def localSpace (H : Subgroup (Equiv.Perm (Vertex d r))) (i : Factor) :
    Submodule Bit (Profile (width d i) (width r i)) :=
  (pureSpace H).comap (LinearMap.single Bit (fun j => Profile (width d j) (width r j)) i)

theorem local_mem (H : Subgroup (Equiv.Perm (Vertex d r))) (i : Factor)
    (f : Profile (width d i) (width r i)) :
    f ∈ localSpace H i ↔ pureAut (Pi.single i f) ∈ H := Iff.rfl

def LiftsAll (H : Subgroup (Equiv.Perm (Vertex d r))) : Prop :=
  ∀ a : Positions d, ∃ q : Profiles d r, QuarticWitnessKernel.act a q ∈ H

theorem global_delta (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (f : Profiles d r) (supported : pureAut f ∈ H) (i : Factor) (a : Pos (width d i)) :
    delta a (f i) ∈ localSpace H i := by
  obtain ⟨q,lifted⟩ := lifts (Pi.single i a)
  have taken := only_factor H (Pi.single i a) q f lifted supported
  rw [derivative_single] at taken
  exact (local_mem H i _).mpr taken

theorem closed_delta (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (i : Factor) (f : Profile (width d i) (width r i)) (inside : f ∈ localSpace H i) (a : Pos (width d i)) :
    delta a f ∈ localSpace H i := by
  have h := global_delta H lifts (Pi.single i f) ((local_mem H i f).mp inside) i a
  rwa [Pi.single_eq_same] at h

theorem local_translate (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (i : Factor) (f : Profile (width d i) (width r i)) (inside : f ∈ localSpace H i)
    (a : Pos (width d i)) : QuarticWitnessKernel.translate a f ∈ localSpace H i := by
  obtain ⟨q,lifted⟩ := lifts (Pi.single i a)
  have h : pureAut (shifted (Pi.single i a) (Pi.single i f)) ∈ H := by
    rw [← conjugation (Pi.single i a) q (Pi.single i f)]
    exact H.mul_mem (H.mul_mem lifted ((local_mem H i f).mp inside)) (H.inv_mem lifted)
  have shape : shifted (Pi.single i a) (Pi.single i f) = Pi.single i (QuarticWitnessKernel.translate a f) := by
    funext j
    by_cases eq : j = i
    · subst j
      simp [shifted]
    · rw [shifted,Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,map_zero]
  rw [shape] at h
  exact (local_mem H i _).mpr h

theorem centered_delta_mem (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (f : Profiles d r) (supported : pureAut f ∈ H) (i : Factor) (c a : Pos (width d i)) :
    delta a (QuarticNormalizeProfile.centered (f i) c) ∈ localSpace H i := by
  have h : delta a (QuarticNormalizeProfile.centered (f i) c) = QuarticWitnessKernel.translate c (delta a (f i)) :=
    funext (QuarticNormalizeProfile.centered_delta (f i) a c)
  rw [h]
  exact local_translate H lifts i _ (global_delta H lifts f supported i a) c

theorem center_adjustment (H : Subgroup (Equiv.Perm (Vertex d r))) (lifts : LiftsAll H)
    (f : Profiles d r) (supported : pureAut f ∈ H) (i : Factor) (c : Pos (width d i))
    (constant : (fun _ => f i c) ∈ localSpace H i) :
    QuarticNormalizeProfile.centered (f i) c + f i ∈ localSpace H i := by
  have equal : QuarticNormalizeProfile.centered (f i) c+f i = delta c (f i) + (fun _ => f i c) := by
    funext x
    change (f i (x+c)+f i c)+f i x = (f i x+f i (x+c))+f i c
    abel
  rw [equal]
  exact (localSpace H i).add_mem (global_delta H lifts f supported i c) constant

theorem replaces (H : Subgroup (Equiv.Perm (Vertex d r))) (f after : Profiles d r)
    (inside : pureAut f ∈ H) (additions : ∀ i, after i+f i ∈ localSpace H i) :
    pureAut after ∈ H := by
  classical
  have all : after+f ∈ pureSpace H := by
    have decomposition : after+f = ∑ i : Factor, Pi.single i (after i+f i) := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
        rfl
      · intro i _ ne
        exact Pi.single_eq_of_ne (Ne.symm ne) _
      · simp
    rw [decomposition]
    apply Submodule.sum_mem
    intro i _
    exact (local_mem H i _).mp (additions i)
  have both := (pureSpace H).add_mem all inside
  change (after+f)+f ∈ pureSpace H at both
  rw [add_assoc,QuarticCayley.double,add_zero] at both
  exact both

end RSGPaper.QuarticLocalWitnessSpace

end

section

set_option autoImplicit false
set_option maxHeartbeats 1540000

noncomputable section

namespace RSGPaper.QuarticNativeWitnessSpace

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGraphSteps (Channel Factor Vertex primary)
open QuarticRootAction
open QuarticProfileKernel
open QuarticLocalWitnessSpace

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def encoding (side : ℕ) : (Position side → Label side) →ₗ[Bit] Profile (posWidth side) (labWidth side) where
  toFun := encode
  map_add' f g := by
    funext x
    exact map_add (layout side).label.symm _ _
  map_smul' a f := by
    funext x
    exact map_smul (layout side).label.symm a _

theorem encode_delta (a : Position side) (f : Position side → Label side) :
    encode (Δ a f) = delta ((layout side).position.symm a) (encode f) := by
  have h := decode_delta ((layout side).position.symm a) (encode f)
  rw [decode_encode,LinearEquiv.apply_symm_apply] at h
  have equal := congrArg encode h
  rw [encode_decode] at equal
  exact equal.symm

theorem encode_center (f : Profile (posWidth side) (labWidth side)) (a : Position side) :
    encode (QuarticNormalizeProfile.centered (decode f) a) =
      QuarticNormalizeProfile.centered f ((layout side).position.symm a) := by
  funext x
  simp [encode,decode,QuarticNormalizeProfile.centered,map_add]

def nativeSpace (H : Subgroup (Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side))))
    (j : Channel) (copy : Bool) : Submodule Bit (Position side → Label side) :=
  (localSpace H (primary j copy)).comap (encoding side)

theorem native_closed (H : Subgroup (Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side))))
    (lifts : LiftsAll H) (j : Channel) (copy : Bool) (f : Position side → Label side)
    (inside : f ∈ nativeSpace H j copy) (a : Position side) :
    Δ a f ∈ nativeSpace H j copy := by
  change encode (Δ a f) ∈ localSpace H (primary j copy)
  rw [encode_delta]
  exact closed_delta H lifts _ _ inside _

theorem native_centered_derivative (H : Subgroup (Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side))))
    (lifts : LiftsAll H) (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side))
    (mem : pureAut f ∈ H) (j : Channel) (copy : Bool) (c a : Position side) :
    Δ a (QuarticNormalizeProfile.centered (decode (f (primary j copy))) c) ∈ nativeSpace H j copy := by
  change encode (Δ a (QuarticNormalizeProfile.centered (decode (f (primary j copy))) c)) ∈
    localSpace H (primary j copy)
  rw [encode_delta,encode_center]
  exact centered_delta_mem H lifts f mem _ _ _

end RSGPaper.QuarticNativeWitnessSpace

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticLocalProfiles

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticGuardRows
open QuarticSecondCorrection

variable {side : ℕ}

theorem delta_zero_dir {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (f : A → B) (x : A) :
    QuarticJointGuards.delta 0 f x = 0 := by
  simp [QuarticJointGuards.delta,QuarticCayley.double]

end RSGPaper.QuarticLocalProfiles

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

theorem real_at_group (i : DataIndex side) (h : IsReal i) :
    ∃ j : Fin side, i = realCoord (dataGroup i) j := by
  cases i with
  | inl pair =>
    obtain ⟨g,j⟩ := pair
    refine ⟨⟨j.val,h⟩,?_⟩
    congr 2
  | inr other => exact h.elim

theorem four_real_are_slot (T : Finset (DataIndex side)) (four : T.card = 4)
    (different : Set.InjOn dataGroup (T : Set (DataIndex side))) (real : ∀ i ∈ T, IsReal i) :
    ∃ slot : Slot side, T = realSupport slot := by
  classical
  have all_groups : T.image dataGroup = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn different,four]
    decide
  have has (g : Group) : ∃ j : Fin side, realCoord g j ∈ T := by
    have inside : g ∈ T.image dataGroup := all_groups.symm ▸ Finset.mem_univ _
    obtain ⟨i,member,addr⟩ := Finset.mem_image.mp inside
    obtain ⟨j,where_i⟩ := real_at_group i (real i member)
    rw [addr] at where_i
    exact ⟨j,where_i ▸ member⟩
  choose slot present using has
  refine ⟨slot,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i inside
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
    exact present g
  · rw [four,realSupport_card]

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

theorem entries (p : Potential side)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
      p T ≠ 0 → Set.InjOn (QuarticLiteralDirection.group side) (T : Set (Fin (dataWidth side))))
    (agrees : ∀ T : Finset (DataIndex side), T.card = 4 → Set.InjOn dataGroup (T : Set (DataIndex side)) →
      (¬ ∀ i ∈ T, IsReal i) → p (T.map (index side).toEmbedding) = channelCoefficients 0 T) :
    QuarticEntries p (weightOf p) := by
  classical
  intro T four
  by_cases unique : Set.InjOn dataGroup (T : Set (DataIndex side))
  · by_cases yes : ∀ i ∈ T, IsReal i
    · obtain ⟨slot,rfl⟩ := four_real_are_slot T four unique yes
      rw [slot_read]
      rfl
    · rw [agrees T four unique yes,nonreal_independent T yes 0 (weightOf p)]
  · have lhs : p (T.map (index side).toEmbedding) = 0 := by
      by_contra nz
      apply unique
      intro i hi j hj same
      apply (index side).injective
      apply group_ok _ nz
      · exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
      · exact Finset.mem_map.mpr ⟨j,hj,rfl⟩
      · simpa [QuarticLiteralDirection.group] using same
    have rhs : channelCoefficients (weightOf p) T = 0 := by
      by_contra nz
      exact unique (allowed_support (weightOf p) T nz).2
    rw [lhs,rhs]

end RSGPaper.QuarticFreeEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondJoint

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSecondCorrection
open QuarticFirstPolar
open QuarticGuardRows
open QuarticJointGuards

theorem row_read {side : ℕ} (j : Data side) (ℓ : Position side →ₗ[Bit] Bit) (x : Position side) :
    row j ℓ (polar (a j) x) = ℓ (nativePolar (dataWidth side) (a j) x) := by
  let θ := ℓ.comp (nativePolar (dataWidth side) (a j))
  have alternating : θ (a j) = 0 := by
    change ℓ (nativePolar _ (a j) (a j)) = 0
    rw [polar_diag,map_zero]
  exact explicit_row_read (a j) rfl θ alternating x

theorem coordinate_rows_separate {side : ℕ} (x y : Position side)
    (rows : ∀ ℓ : Position side →ₗ[Bit] Bit, ℓ x = ℓ y) : x = y := by
  let C := QuarticGaugeCoordinates.coordinates (firstWidth side)
  apply C.injective
  funext i
  exact rows ((LinearMap.proj i).comp C.toLinearMap)

theorem forced_offset {side : ℕ} (j : Data side) (f₂ : Position side → Position side)
    (origin : f₂ 0 = 0)
    (guards : ∀ ℓ : Position side →ₗ[Bit] Bit, ∃ ρ : Position side →ₗ[Bit] Bit,
      (∀ x, ρ (polar (a j) x) = ℓ (nativePolar (dataWidth side) (a j) x)) ∧
      ∀ x, ℓ (QuarticJointGuards.delta (a j) f₂ x) + ρ (QuarticJointGuards.delta (a j) (firstProfile side) x) = 0) :
    f₂ (a j) = nativePolar (dataWidth side) (a j) (b j) := by
  apply coordinate_rows_separate
  intro ℓ
  obtain ⟨ρ,lifted,keeps⟩ := guards ℓ
  have h := keeps 0
  rw [QuarticJointGuards.delta_zero (a j) f₂ origin,
    QuarticJointGuards.delta_zero (a j) (firstProfile side) (QuarticNativeCorrection.profile_origin _),
    first_offset,lifted] at h
  exact add_right_cancel (h.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticSecondJoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticFixedRows

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticTripleRows

variable {side : ℕ}

theorem triple_high (i j l : Fin (dataWidth side)) : (triple side i j l).2.2 = 1 := by
  change (0 : Bit)+1 = 1
  exact zero_add 1

theorem triple_read (i j l : Fin (dataWidth side)) : read side (triple side i j l) = e i+e j+e l := by
  unfold triple
  rw [map_add,lift_at,show read side (0,0,1) = 0 from rfl,add_zero]

theorem canonical (i j l : Fin (dataWidth side)) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    Constraint (mask side) (read side) (triple side i j l) (row i j l)
      ((QuarticSliceCoefficients.potential 0) {l,j,i}) (QuarticSliceCoefficients.potential 0) :=
  explicit_constraint (mask side) (read side) (QuarticSliceCoefficients.potential 0) (canonical_degree 0)
    ij il jl (triple side i j l) (triple_high i j l) (triple_read i j l)

theorem fixed_entries (p : Potential side) (guarded : Constrained p)
    (i j l : DataIndex side) (not_real : ¬ IsReal i) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (g_ij : dataGroup i ≠ dataGroup j) (g_il : dataGroup i ≠ dataGroup l) (g_jl : dataGroup j ≠ dataGroup l) :
    p (({l,j,i} : Finset (DataIndex side)).map (index side).toEmbedding) =
      fixedCubic side {l,j,i} ∧
    ∀ q, q ≠ i → q ≠ j → q ≠ l →
      p (({l,j,i,q} : Finset (DataIndex side)).map (index side).toEmbedding) =
        channelCoefficients 0 {l,j,i,q} := by
  let I := index side i
  let J := index side j
  let L := index side l
  let fixed := QuarticSliceCoefficients.potential (side := side) 0
  have different {x y : DataIndex side} (h : x ≠ y) : index side x ≠ index side y :=
    fun same => h ((index side).injective same)
  obtain ⟨h₃,h₄⟩ := forced_coefficients (mask side) (read side) (read_surjective side) p fixed
    (different ij) (different il) (different jl) (triple side I J L) (triple_read I J L)
    (row I J L) (fixed {L,J,I})
    (canonical I J L (different ij) (different il) (different jl)) (guarded i j l not_real g_ij g_il g_jl)
  have three : ({l,j,i} : Finset (DataIndex side)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm il,Ne.symm jl]),
      Finset.card_insert_of_notMem (by simp [Ne.symm ij]),Finset.card_singleton]
  constructor
  · rw [← cubic_read (0 : Slot side → Bit) _ three,← potential_read]
    simpa [Finset.map_insert,I,J,L,fixed] using h₃
  · intro q qi qj ql
    rw [← potential_read]
    simpa [Finset.map_insert,I,J,L,fixed] using h₄ (index side q) (different qi) (different qj) (different ql)

private theorem enumerate (T : Finset (DataIndex side)) (four : T.card = 4) (i : DataIndex side) (hi : i ∈ T) :
    ∃ l j q : DataIndex side, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ q ≠ i ∧ q ≠ j ∧ q ≠ l ∧ T = {l,j,i,q} := by
  classical
  let A := T.erase i
  have sizeA : A.card = 3 := by rw [Finset.card_erase_of_mem hi,four]
  obtain ⟨j,hj⟩ : A.Nonempty := Finset.card_pos.mp (by rw [sizeA]; decide)
  let B := A.erase j
  have sizeB : B.card = 2 := by rw [Finset.card_erase_of_mem hj,sizeA]
  obtain ⟨l,hl⟩ : B.Nonempty := Finset.card_pos.mp (by rw [sizeB]; decide)
  let C := B.erase l
  have sizeC : C.card = 1 := by rw [Finset.card_erase_of_mem hl,sizeB]
  obtain ⟨q,hq⟩ : C.Nonempty := Finset.card_pos.mp (by rw [sizeC]; decide)
  obtain ⟨ji,jT⟩ := Finset.mem_erase.mp hj
  obtain ⟨lj,lA⟩ := Finset.mem_erase.mp hl
  obtain ⟨li,lT⟩ := Finset.mem_erase.mp lA
  obtain ⟨ql,qB⟩ := Finset.mem_erase.mp hq
  obtain ⟨qj,qA⟩ := Finset.mem_erase.mp qB
  obtain ⟨qi,qT⟩ := Finset.mem_erase.mp qA
  refine ⟨l,j,q,Ne.symm ji,Ne.symm li,Ne.symm lj,qi,qj,ql,?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro x belong
    simp only [Finset.mem_insert,Finset.mem_singleton] at belong
    rcases belong with rfl | rfl | rfl | rfl
    exacts [lT,jT,hi,qT]
  · rw [four,Finset.card_insert_of_notMem (by simp [lj,li,Ne.symm ql]),
      Finset.card_insert_of_notMem (by simp [ji,Ne.symm qj]),
      Finset.card_insert_of_notMem (by simp [Ne.symm qi]),Finset.card_singleton]

theorem quartic_entries (p : Potential side) (guarded : Constrained p)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
        p T ≠ 0 → Set.InjOn (group side) (T : Set (Fin (dataWidth side)))) :
    QuarticEntries p (weightOf p) := by
  apply entries p group_ok
  intro T four unique includes_nonreal
  push Not at includes_nonreal
  obtain ⟨i,inside,special⟩ := includes_nonreal
  obtain ⟨l,j,q,ij,il,jl,qi,qj,ql,rfl⟩ := enumerate T four i inside
  have min_i : i ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  have min_j : j ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  have min_l : l ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  exact (fixed_entries p guarded i j l special ij il jl (fun h => ij (unique min_i min_j h))
    (fun h => il (unique min_i min_l h)) (fun h => jl (unique min_j min_l h))).2 q qi qj ql

end RSGPaper.QuarticFixedRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticGuardTable

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis)
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

theorem listed (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) (r : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    r ∈ guardRows clauses channel copy dir ↔
      ∃ n : NativeRow side, Request clauses channel copy ((layout side).position dir) n ∧ package n = r := by
  classical
  simp [guardRows]

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false
set_option maxHeartbeats 1760000

noncomputable section

namespace RSGPaper.QuarticGuardLaws

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps (Channel Vertex primary marker width primaryGeometry)
open QuarticRootAction (Profiles Pure)
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem root_holds (clauses : List (Clause side))
    (g : Equiv.Perm (Vertex (fun _ => posWidth side) (fun _ => labWidth side)))
    (keeps : g ∈ ColorRemovalAction.colored (QuarticPalette.palette (rules clauses)))
    (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side)) (pure : Pure g f)
    (origins : ∀ i, f i 0 = 0) (marked : f marker 1 (0 : Fin 1) = 1) (j : Channel) (copy : Bool) :
    Holds clauses j copy (decode (f (primary j copy))) := by
  intro dir nonzero n requested x
  let A := (layout side).position
  let rawDir := A.symm dir
  let rawX := A.symm x
  have is_nonzero : rawDir ≠ 0 := by
    intro opposite
    apply nonzero
    exact A.symm.injective (opposite.trans (map_zero A.symm).symm)
  have raw_row : package n ∈ (rules clauses).guardRows j copy rawDir := by
    apply (listed clauses j copy rawDir (package n)).mpr
    refine ⟨n,?_,rfl⟩
    change Request clauses j copy (A (A.symm dir)) n
    rw [LinearEquiv.apply_symm_apply]
    exact requested
  have h := QuarticRootAction.guard_equation (rules clauses) g keeps f pure origins marked
    j copy rawDir is_nonzero (package n).1 (package n).2 raw_row rawX
  have decoded := congrFun (decode_delta rawDir (f (primary j copy))) (A rawX)
  change decode (delta rawDir (f (primary j copy))) (A rawX) =
    Δ (A rawDir) (decode (f (primary j copy))) (A rawX) at decoded
  rw [read_decode,show A rawDir = dir from A.apply_symm_apply dir,
    show A rawX = x from A.apply_symm_apply x] at decoded
  rw [← decoded]
  change (package n).1 (f (primary j copy) rawX+f (primary j copy) (rawX+rawDir)) = (package n).2
  rw [add_comm (f (primary j copy) rawX)]
  exact h

end RSGPaper.QuarticGuardLaws

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticClauseAdjustment

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticDataTensor
open QuarticSecondCorrection
open QuarticProjectedData

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem nonzero_first_polar (u : Data side) :
    ∃ x : Position side, QuarticFirstPolar.polar (a u) x ≠ 0 := by
  let i : Fin (firstWidth side) := ⟨0,by have width := geometric_width side; omega⟩
  let x := QuarticFirstCorrection.uAxis i
  refine ⟨x,fun zero => ?_⟩
  rcases (QuarticFirstPolar.kernel_of_high_bit (a u) x rfl).mp zero with off | same
  · have h := congrArg (fun p : Position side => p.1 i) off
    change indicator {i} i = 0 at h
    simp [indicator] at h
  · have h := congrArg (fun p : Position side => p.2.2) same
    exact (by decide : (0 : Bit) ≠ 1) h

end RSGPaper.QuarticClauseAdjustment

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNormalizedModel

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizeGuards
open QuarticGuardTable
open QuarticGuardLaws
open QuarticDataTensor
open QuarticNormalizationData
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

variable {clauses : List (Clause side)} {channel : Channel} {copy : Bool}
  {f : Profile (posWidth side) (labWidth side)}

def Model.profile (m : Model clauses channel copy f) : Position side → Label side :=
  QuarticNormalizeProfile.centered (decode f) m.center

theorem Model.origin (m : Model clauses channel copy f) : m.profile 0 = 0 := by
  unfold Model.profile QuarticNormalizeProfile.centered
  rw [zero_add,QuarticCayley.double]

theorem origin_decode (h : f 0 = 0) : decode f (0 : Position side) = 0 := by
  simp [decode,h]

theorem Model.first_difference (m : Model clauses channel copy f) (a x : Position side) :
    (Δ a m.profile x).2.1 = Δ a (firstProfile side) x := by
  have left := congrArg (fun z : Label side => z.2.1) (m.shape (x+a))
  have right := congrArg (fun z : Label side => z.2.1) (m.shape x)
  exact congrArg₂ (·+·) left right

theorem Model.data_difference (m : Model clauses channel copy f) (a x : Position side) :
    (Δ a m.profile x).1 = Δ a (QuarticCanonicalData.profile m.potential) x := by
  exact congrArg₂ (·+·) (congrArg Prod.fst (m.shape (x+a))) (congrArg Prod.fst (m.shape x))

theorem clause_direction_nonzero (u : Data side) : a u ≠ 0 := by
  intro equal
  have h := congrArg (fun v : Position side => v.2.2) equal
  exact (by decide : (1 : Bit) ≠ 0) h

theorem Model.clause_second (m : Model clauses channel false f) (c : Clause side) (present : c ∈ clauses) :
    let u := clauseInput (c channel)
    (m.profile (a u)).2.2 = QuarticSecondCorrection.nativePolar (dataWidth side) (a u) (b u) := by
  let u := clauseInput (c channel)
  change second m.profile (a u) = _
  apply QuarticSecondJoint.forced_offset u (second m.profile) (congrArg (fun z : Label side => z.2.2) m.origin)
  intro ℓ
  refine ⟨QuarticSecondJoint.row u ℓ,QuarticSecondJoint.row_read u ℓ,fun x => ?_⟩
  have test := m.keeps _ (clause_direction_nonzero u) _ (.secondClause c present rfl ℓ) x
  change ℓ (Δ (a u) (second m.profile) x)+QuarticSecondJoint.row u ℓ (Δ (a u) m.profile x).2.1 = 0 at test
  rwa [m.first_difference] at test

theorem Model.aux_checks (m : Model clauses channel false f) (c : Clause side) (present : c ∈ clauses)
    (slot : Slot side) (sign : Bool) (active : c channel = some (slot,sign))
    (ℓ : Data side →ₗ[Bit] Bit) (ann : QuarticAuxJoint.Ann (literal slot sign) ℓ) (x : Position side) :
    let u := literal slot sign
    QuarticAuxSlope.measured m.potential u ℓ (read side x) +
      QuarticAuxJoint.row u ℓ ann (Δ (a u) (firstProfile side) x) = 0 := by
  let u := literal slot sign
  have seen := m.keeps _ (clause_direction_nonzero u) _ (.auxiliaryClause c present rfl slot sign active ℓ ann) x
  change ℓ (QuarticCoreProjection.auxPart side ((Δ (a u) m.profile x).1)) +
    QuarticAuxJoint.row u ℓ ann (Δ (a u) m.profile x).2.1 = 0 at seen
  rw [m.first_difference,m.data_difference,QuarticCanonicalData.profile_delta,reads_a] at seen
  exact seen

end RSGPaper.QuarticNormalizedModel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1840000

noncomputable section

namespace RSGPaper.QuarticRawStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalStabilizer

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem raw_to_native (f : Profile (posWidth side) (labWidth side)) (a x : Pos (posWidth side)) :
    (layout side).label (delta a f x) =
      Δ ((layout side).position a) (decode f) ((layout side).position x) := by
  have h := congrFun (decode_delta a f) ((layout side).position x)
  rwa [read_decode] at h

theorem native_to_raw (f : Profile (posWidth side) (labWidth side)) (a x : Position side) :
    Δ a (decode f) x =
      (layout side).label (delta ((layout side).position.symm a) f ((layout side).position.symm x)) := by
  have h := raw_to_native f ((layout side).position.symm a) ((layout side).position.symm x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact h.symm

end RSGPaper.QuarticRawStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticRawStabilizer
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev ProfilesAt (side : ℕ) := Profiles (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 2350000

noncomputable section

namespace RSGPaper.QuarticNecessity

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPaletteGeometry
open QuarticPalette
open QuarticGuardTable
open QuarticCanonicalProfiles
open QuarticLiteralDirection
open QuarticChannelLayout
open QuarticSufficiency
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticNativeWitnessSpace
open QuarticLocalWitnessSpace
open QuarticNormalizedModel
open QuarticNormalizationData
open QuarticRawStabilizer
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

private theorem replacement_mem (clauses : List (Clause side)) (H : Subgroup (Equiv.Perm (VertexAt side)))
    (lifts : LiftsAll H) (f : ProfilesAt side) (original : pureAut f ∈ H)
    (j : Channel) (before : QuarticGuardLaws.Holds clauses j false (decode (f (primary j false))))
    (origin : f (primary j false) 0 = 0) (m : Model clauses j false (f (primary j false)))
    (positive : 0 < side) (adjustment : Position side → Label side)
    (inside : adjustment ∈ nativeSpace H j false) :
    encode (m.profile+adjustment)+f (primary j false) ∈ localSpace H (primary j false) := by
  let F := f (primary j false)
  let rawC := (layout side).position.symm m.center
  let z := decode F m.center
  let S := nativeSpace H j false
  have permitted : z.2.2 ∈ QuarticSecondSupport.allowed side :=
    QuarticSecondSupport.forced_inside clauses j false _ before (origin_decode origin) m.center
  have closed : DifferenceClosed S := fun g h a => native_closed H lifts j false g h a
  have starts (a : Position side) : Δ a m.profile ∈ S :=
    native_centered_derivative H lifts f original j false m.center a
  have entries := QuarticFixedRows.quartic_entries m.potential m.rows m.grouped
  have constant_mem : (fun _ => z) ∈ S :=
    QuarticNormalizationSecond.label_constants S closed m.profile starts
      m.potential m.correction m.shape m.degree _ entries positive z permitted
  have c_mem : (fun _ => F rawC) ∈ localSpace H (primary j false) := by
    change encode (fun _ => z) ∈ localSpace H (primary j false) at constant_mem
    have same : encode (fun _ : Position side => z) = fun _ => F rawC := by
      funext x
      simp [encode,z,decode,rawC]
    rwa [same] at constant_mem
  have raw_centered : QuarticNormalizeProfile.centered F rawC+F ∈ localSpace H (primary j false) :=
    center_adjustment (d := fun _ => posWidth side) (r := fun _ => labWidth side)
      H lifts f original (primary j false) rawC c_mem
  have centered : encode m.profile+F ∈ localSpace H (primary j false) := by
    change encode (QuarticNormalizeProfile.centered (decode F) m.center)+F ∈ _
    rw [encode_center]
    exact raw_centered
  have changed : encode adjustment ∈ localSpace H (primary j false) := inside
  have sum : encode (m.profile+adjustment) = encode m.profile+encode adjustment := map_add (encoding side) _ _
  change encode (m.profile+adjustment)+F ∈ _
  rw [sum,add_right_comm (encode m.profile) (encode adjustment) F]
  exact (localSpace H (primary j false)).add_mem centered changed

private def replace_first (f : ProfilesAt side) (next : Channel → Profile (posWidth side) (labWidth side)) :
    ProfilesAt side
  | .inl (j,false) => next j
  | i => f i

private theorem replaced_mem (H : Subgroup (Equiv.Perm (VertexAt side))) (f : ProfilesAt side)
    (inside : pureAut f ∈ H) (next : Channel → Profile (posWidth side) (labWidth side))
    (locally : ∀ j, next j+f (primary j false) ∈ localSpace H (primary j false)) :
    pureAut (replace_first f next) ∈ H := by
  apply replaces H f _ inside
  rintro (⟨j,copy⟩ | i)
  · cases copy
    · exact locally j
    · change f (primary j true)+f (primary j true) ∈ localSpace H (primary j true)
      rw [QuarticCayley.double]
      exact Submodule.zero_mem _
  · change f (.inr i)+f (.inr i) ∈ localSpace H (.inr i)
    rw [QuarticCayley.double]
    exact Submodule.zero_mem _

private theorem pure_from_values (f : ProfilesAt side) (v : VertexAt side)
    (zero : ∀ i, f i (v.1 i) = 0) : pureAut f v = v := by
  apply Prod.ext
  · rfl
  · funext i
    change v.2 i+f i (v.1 i) = v.2 i
    rw [zero,add_zero]

private theorem replaced_endpoints (f : ProfilesAt side) (next : Channel → Profile (posWidth side) (labWidth side))
    (c : Clause side) (original : ∀ i, f i 0 = 0)
    (zero : ∀ j, next j 0 = 0) (endpoints : ∀ j, next j (clauseDirections c j) = 0) :
    let v : VertexAt side := (clause (clauseDirections c),0)
    pureAut (replace_first f next) 0 = 0 ∧ pureAut (replace_first f next) v = v := by
  constructor
  · apply pure_from_values
    rintro (⟨j,copy⟩ | i)
    · cases copy
      · exact zero j
      · exact original _
    · exact original _
  · apply pure_from_values
    rintro (⟨j,copy⟩ | i)
    · cases copy
      · exact endpoints j
      · exact original _
    · exact original _

theorem canonical_needs_assignment (clauses : List (Clause side)) (positive : 0 < side)
    (σ : IdxType (baseGraph (palette (QuarticGuardTable.rules clauses))) .full →
      GraphAut (baseGraph (palette (QuarticGuardTable.rules clauses))))
    (system : IsSystem (baseGraph (palette (QuarticGuardTable.rules clauses))) .full σ)
    (colors : ∀ i, (σ i).val ∈ colored (palette (QuarticGuardTable.rules clauses))) :
    ∃ w : Channel → Slot side → Bit, Satisfies clauses w := by
  classical
  let R := QuarticGuardTable.rules clauses
  let G := baseGraph (palette R)
  let H := witnessGroup G .full σ
  have axis (j : Channel) : Submodule.span Bit (R.geometry j) = ⊤ :=
    QuarticPrimaryLayout.geometry_spans (layout side) (geometric_width side)
  have geometry (j : Channel) : (R.geometry j).Nonempty :=
    QuarticPrimaryLayout.geometry_nonempty (layout side) (geometric_width side)
  have row_space (j : Channel) : Submodule.span Bit (comparisonForms R j) = ⊤ :=
    QuarticPrimaryLayout.rows_span (layout side)
  have connected : G.Connected := QuarticPaletteGeometry.connected R axis geometry
  have lifts : LiftsAll H := fun a => QuarticGroupLifts.lift R connected axis geometry row_space σ system colors a
  let s := σ (.inl 0)
  have valid : ValidAt G (.inl 0) s := system.1 (.inl 0)
  obtain ⟨f,pure,origin⟩ := QuarticRootAction.pure_at_root R s.val (colors (.inl 0)) axis geometry row_space valid.2.2.1
  have marker_one := QuarticRootAction.active_marker R s.val f pure origin valid.2.2.2
  have original : pureAut f ∈ H := by
    rw [← pure_representation s.val f pure]
    exact Subgroup.subset_closure ⟨.inl 0,rfl⟩
  have laws (j : Channel) : QuarticGuardLaws.Holds clauses j false (decode (f (primary j false))) :=
    QuarticGuardLaws.root_holds clauses s.val (colors (.inl 0)) f pure origin marker_one j false
  let models (j : Channel) : Model clauses j false (f (primary j false)) :=
    Classical.choice (exists_model (laws j) (origin (primary j false)))
  let w (j : Channel) := QuarticAssignmentRead.assignment (models j).potential
  refine ⟨w,fun c present => ?_⟩
  by_contra clause_false
  let u (j : Channel) := clauseInput (c j)
  let S (j : Channel) := nativeSpace H j false
  have closed (j : Channel) : DifferenceClosed (S j) :=
    fun g given a => native_closed H lifts j false g given a
  have start (j : Channel) (a : Position side) : Δ a (models j).profile ∈ S j :=
    native_centered_derivative H lifts f original j false (models j).center a
  have entry (j : Channel) := QuarticFixedRows.quartic_entries (models j).potential (models j).rows (models j).grouped
  have offset_mem (j : Channel) :
      QuarticClauseOffset.offset (models j).potential (u j) ∈ QuarticCoreHyperplane.contracted (models j).potential (u j) := by
    cases at_j : c j with
    | none =>
      have empty : u j = 0 := by unfold u; rw [at_j]; rfl
      rw [empty,QuarticClauseOffset.offset,QuarticLocalProfiles.delta_zero_dir]
      exact Submodule.zero_mem _
    | some literalValue =>
      obtain ⟨slot,sign⟩ := literalValue
      have active : u j = literal slot sign := by unfold u; rw [at_j]; rfl
      rw [active]
      have fails : w j slot+(if sign then 1 else 0) = 0 := by
        have bit : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
        exact (bit _).resolve_right fun true_bit => clause_false ⟨j,slot,sign,at_j,true_bit⟩
      exact QuarticClauseOffset.false_literal (models j).potential (models j).degree (models j).rows (models j).grouped
        slot sign (fun ℓ ann x => (models j).aux_checks c present slot sign at_j ℓ ann x) fails
  have adjustments (j : Channel) : ∃ h ∈ S j,
      ((models j).profile+h) 0 = 0 ∧ ((models j).profile+h) (a (u j)) = 0 ∧
      ∀ x, (Δ (a (u j)) ((models j).profile+h) x).2.1 = QuarticFirstPolar.polar (a (u j)) x := by
    let m := models j
    exact QuarticClauseAdjustment.adjusts_clause (S j) (closed j) m.profile (start j) m.potential m.correction
      m.shape m.degree _ (entry j) positive m.origin m.output_support (u j) (offset_mem j) (m.clause_second c present)
  choose h mem root_end clause_end noncentral using adjustments
  let next (j : Channel) := encode ((models j).profile+h j)
  let after := replace_first f next
  have modifications (j : Channel) : next j+f (primary j false) ∈ localSpace H (primary j false) :=
    replacement_mem clauses H lifts f original j (laws j) (origin _) (models j) positive (h j) (mem j)
  have in_group : pureAut after ∈ H := replaced_mem H f original next modifications
  let v : VertexAt side := (clause (clauseDirections c),0)
  have fit : Matches R v (.clause (clauseDirections c)) := ⟨⟨c,present,rfl⟩,rfl,fun _ _ => rfl⟩
  have edge : G.Adj 0 v := by
    change ∃ k, classify R (0+v) = some k
    rw [zero_add]
    exact classify_of_match R v _ fit
  have zero (j : Channel) : next j 0 = 0 := by
    unfold next encode
    rw [map_zero,root_end j,map_zero]
  have at_endpoint (j : Channel) : next j (clauseDirections c j) = 0 := by
    unfold next encode clauseDirections
    rw [LinearEquiv.apply_symm_apply,clause_end j,map_zero]
  obtain ⟨fixes0,fixes_v⟩ := replaced_endpoints f next c origin zero at_endpoint
  have fixed_derivative := QuarticColoredEdgeKernel.derivative_zero R axis geometry row_space σ system colors after
    in_group v edge fixes0 fixes_v
  let j : Channel := 0
  let A := (layout side).position
  obtain ⟨x,different⟩ := QuarticClauseAdjustment.nonzero_first_polar (u j)
  have already_zero := congrFun (fixed_derivative (primary j false)) (A.symm x)
  change delta (A.symm (a (u j))) (encode ((models j).profile+h j)) (A.symm x) = 0 at already_zero
  have native_zero := native_to_raw (encode ((models j).profile+h j)) (a (u j)) x
  rw [decode_encode,already_zero,map_zero] at native_zero
  have test := noncentral j x
  rw [native_zero] at test
  exact different test.symm

end RSGPaper.QuarticNecessity

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  0 < side →
    ∀
      (σ :
        RSGPaper.IdxType
            (RSGPaper.ColorRemovalAutomorphisms.baseGraph
              (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)))
            RSGPaper.IndexKind.full →
          ↥(RSGRecognition.GraphAut
              (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses))))),
      RSGPaper.IsSystem
          (RSGPaper.ColorRemovalAutomorphisms.baseGraph
            (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)))
          RSGPaper.IndexKind.full σ →
        (∀
            (i :
              RSGPaper.IdxType
                (RSGPaper.ColorRemovalAutomorphisms.baseGraph
                  (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses)))
                RSGPaper.IndexKind.full),
            ↑(σ i) ∈
              RSGPaper.ColorRemovalAction.colored
                (RSGPaper.QuarticPalette.palette (RSGPaper.QuarticGuardTable.rules clauses))) →
          ∃ w, RSGPaper.QuarticSufficiency.Satisfies clauses w := RSGPaper.QuarticNecessity.canonical_needs_assignment
#print axioms solution
