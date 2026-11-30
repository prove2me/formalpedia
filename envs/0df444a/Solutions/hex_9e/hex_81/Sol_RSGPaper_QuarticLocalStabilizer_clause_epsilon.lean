-- Prove2me | solution 1 for RSGPaper.QuarticLocalStabilizer.clause_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:20:17.951314+00:00
-- url     : https://prove2.me/submissions/af4057d8-7903-4604-8124-53f8007e6f56

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_5e.hex_45.Thm_RSGPaper_QuarticAssignmentRead_reads_canonical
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

def firstPolarMap (a : Position m) : Position m →ₗ[Bit] Position m where
  toFun := polar a
  map_add' b c := by
    change
      (a.2.2 • (b.2.1+c.2.1) + (b.2.2+c.2.2) • a.2.1,
        a.2.2 • (b.1+c.1) + (b.2.2+c.2.2) • a.1,
        CubicGauge.dot a.1 (b.2.1+c.2.1) + CubicGauge.dot (b.1+c.1) a.2.1) = _
    rw [dot_right_add,dot_left_add]
    simp only [smul_add,add_smul,polar,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩
  map_smul' z b := by
    have cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases cases z with rfl | rfl <;> simp [polar,CubicGauge.dot]

end RSGPaper.QuarticGuardRows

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

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem adding (f g : A → B) (a x : A) :
    QuarticJointGuards.delta a (f+g) x = QuarticJointGuards.delta a f x + QuarticJointGuards.delta a g x := by
  simp only [QuarticJointGuards.delta,Pi.add_apply]
  abel

end RSGPaper.QuarticAffineDifference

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
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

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

theorem complement_firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (b x).1).1 =
      (splitCube (dataWidth side) (dataWidth side+3)).symm (QuarticClauseBit.excludeGroup (group side) 0 x,0) := by
  funext i
  rw [blocks_first_read]
  change (firstInput x + QuarticMask.project (keepFirst side) (firstInput x))
    (i.castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))) = _
  rw [QuarticMask.complement_read,← blocks_first_read _ (firstInput x),firstBlock]
  refine Fin.addCases ?_ ?_ i
  · intro j
    have inside : ((j.castAdd (dataWidth side+3)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := j.isLt
    by_cases selected : group side j = 0
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
  · intro j
    have outside : ¬ ((j.natAdd (dataWidth side)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := by
      change ¬ dataWidth side + j.val < dataWidth side
      omega
    rw [keepFirst,dif_neg outside]
    simp [splitCube]

end RSGPaper.QuarticLiteralDirection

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

theorem reads_a {side : ℕ} (x : Data side) : read side (a x) = x := by
  funext i
  exact data_read x i

theorem reads_b {side : ℕ} (x : Data side) :
    read side (b x) = QuarticClauseBit.excludeGroup (group side) 0 x := by
  funext i
  rw [read_at]
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) (b x).1).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by rw [complement_firstBlock]; simp [splitCube]

end RSGPaper.QuarticProjectedData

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

theorem double_of_affine {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (c : B) (L : A →ₗ[Bit] B) (shape : ∀ x, f x = c+L x) (a x : A) :
    QuarticJointGuards.delta a f x = L a := by
  unfold QuarticJointGuards.delta
  rw [shape (x+a),shape x,map_add]
  calc
    _ = L a+(c+c)+(L x+L x) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem first_double (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (firstProfile side)) x = QuarticFirstPolar.polar b a :=
  double_of_affine _ _ (firstPolarMap b) (QuarticNativeCorrection.canonical_difference (mask side) b) a x

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticLocalStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticLocalProfiles
open QuarticFirstPolar
open QuarticGuardRows
open QuarticCanonicalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem delta_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (t : Bit) (f : A → B) (a x : A) :
    Δ a (t•f) x = t•Δ a f x := by
  simp only [QuarticJointGuards.delta,Pi.smul_apply,smul_add]

theorem delta_expression (w : Slot side → Bit) (ε : Bit) (a b x : Position side) (h : Position side → Label side) :
    Δ a (expression w ε b h) x =
      ε•Δ a (native w) x + Δ a (Δ b (native w)) x + Δ a h x := by
  unfold expression
  rw [QuarticAffineDifference.adding,QuarticAffineDifference.adding,delta_smul]

theorem polar_symm (a b : Position side) : polar a b = polar b a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change (s•y+t•v,s•x+t•u,dot u y+dot x v) = (t•v+s•y,t•u+s•x,dot x v+dot u y)
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

theorem commute_differences {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a b x : A) (f : A → B) : Δ a (Δ b f) x = Δ b (Δ a f) x := by
  unfold QuarticJointGuards.delta
  rw [add_assoc x a b,add_comm a b,← add_assoc x b a]
  abel

theorem same_on_clause_shift {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (a b x : A) (f : A → B) : Δ a (Δ (b+a) f) x = Δ a (Δ b f) x := by
  rw [commute_differences a (b+a),commute_differences a b]
  change Δ a f (x+(b+a))+Δ a f x = Δ a f (x+b)+Δ a f x
  rw [← add_assoc,QuarticJointGuards.delta_period a f (x+b)]

theorem reading_endpoint {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B]
    (a b : A) (f : A → B) : Δ a f 0+Δ a (Δ b f) 0 = Δ a f b := by
  rw [commute_differences a b]
  change Δ a f 0+(Δ a f (0+b)+Δ a f 0) = Δ a f b
  rw [zero_add,add_comm (Δ a f b) (Δ a f 0),QuarticCayley.cancel_twice]

theorem clause_epsilon (w : Slot side → Bit) (ε : Bit) (slot : Slot side) (negative : Bool)
    (c : Position side) (h : Position side → Label side) (residual : Residual h)
    (literal_true : w slot+(if negative then 1 else 0) = 1)
    (fixes : Δ (a (literal slot negative)) (expression w ε c h) 0 = 0) :
    ε = 0 := by
  have binary : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
  rcases binary ε with yes | no
  · exact yes
  · subst ε
    let j := literal slot negative
    let a' := a j
    let b' := b j
    have quad := congrArg (fun y : Label side => y.2.1) fixes
    rw [delta_expression,one_smul] at quad
    change Δ a' (firstProfile side) 0+Δ a' (Δ c (firstProfile side)) 0+(Δ a' h 0).2.1 = 0 at quad
    have hq : (Δ a' h 0).2.1 = 0 := congrArg Prod.fst (residual.quadratic a' 0)
    have origin : firstProfile side 0 = 0 := QuarticNativeCorrection.profile_origin (mask side)
    rw [QuarticJointGuards.delta_zero a' _ origin,
      first_double,hq,add_zero,polar_symm c a',first_offset] at quad
    have pol : polar a' (c+b') = 0 := by
      change firstPolarMap a' (c+b') = 0
      rw [map_add]
      change polar a' c+polar a' b' = 0
      exact (add_comm _ _).trans quad
    have relation : c = b' ∨ c = b'+a' := by
      rcases (kernel_of_high_bit a' (c+b') rfl).mp pol with zero | eq
      · exact Or.inl (add_right_cancel (zero.trans (QuarticCayley.double b').symm))
      · right
        calc
          _ = b'+(b'+c) := (QuarticCayley.cancel_twice b' c).symm
          _ = _ := congrArg (b'+·) ((add_comm b' c).trans eq)
    let D := QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)
    have derivative : Δ a' (Δ c D) 0 = Δ a' (Δ b' D) 0 := by
      rcases relation with eq | eq
      · rw [eq]
      · rw [eq,same_on_clause_shift]
    have data := congrArg (fun y : Label side => y.1) fixes
    rw [delta_expression,one_smul] at data
    change Δ a' D 0+Δ a' (Δ c D) 0+(Δ a' h 0).1 = 0 at data
    rw [derivative,reading_endpoint] at data
    have pairing := congrArg (dotLinear j) data
    rw [map_add,map_zero,dotLinear_read,dotLinear_read] at pairing
    have orth := residual.orthogonal a' 0
    rw [QuarticProjectedData.reads_a] at orth
    rw [orth,add_zero,QuarticCanonicalData.profile_delta,QuarticProjectedData.reads_a,QuarticProjectedData.reads_b] at pairing
    have yes : dot j (Δ j (gradient (QuarticSliceCoefficients.potential w))
        (QuarticClauseBit.excludeGroup (group side) 0 j)) = 1 :=
      (QuarticAssignmentRead.reads_canonical w slot negative).trans literal_true
    exact False.elim ((by decide : (1 : Bit) ≠ 0) (yes.symm.trans pairing))

end RSGPaper.QuarticLocalStabilizer

end

theorem solution :
∀ {side : ℕ} (w : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (ε : RSGPaper.BooleanMonomials.Bit) (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool)
  (c : RSGPaper.QuarticLiteralDirection.Position side)
  (h : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
  RSGPaper.QuarticLocalStabilizer.Residual h →
    (w slot + if negative = Bool.true then 1 else 0) = 1 →
      RSGPaper.QuarticJointGuards.delta
            (RSGPaper.QuarticLiteralDirection.a (RSGPaper.QuarticLiteralDirection.literal slot negative))
            (RSGPaper.QuarticLocalStabilizer.expression w ε c h) 0 =
          0 →
        ε = 0 := RSGPaper.QuarticLocalStabilizer.clause_epsilon
#print axioms solution
