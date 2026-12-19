-- Prove2me | solution 1 for QW01.receiver_split
-- status  : ACCEPTED   (prove)
-- author  : @mprotti
-- created : 2026-12-18T00:35:46.489411+00:00
-- url     : https://prove2.me/submissions/5c414925-30ad-49fd-8104-85cc28dca3c9

import Definitions.hex_75.hex_47.Def_QW01_Gates
import Definitions.hex_fc.hex_09.Def_QW01_recovers
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- LabelDefs -/
/-! Exact label evolution at the six physical sites. -/
noncomputable section
namespace QW01
abbrev Six (p : ℕ) := Labels p × Labels p
variable {p : ℕ} [Fact p.Prime]

def injectY (y : Labels p) : Six p := ((0,0,y.1),(y.2.1,y.2.2,0))

def circuitLabels (i : Fin 3) (v : Six p) : Six p :=
  let a := layerA i (v.1.1,v.1.2.1)
  let b := layerA i (v.1.2.2,v.2.1)
  let c := layerA i (v.2.2.1,v.2.2.2)
  let d := layerB (a.2,b.1)
  let e := layerB (b.2,c.1)
  ((a.1,d.1,d.2),(e.1,e.2,c.2))

end QW01
end

/- Labels -/
noncomputable section
namespace QW01
variable {p : ℕ} [Fact p.Prime]
namespace Geometry

private theorem units (hp : 5 ≤ p) :
    (2 : Site p) ≠ 0 ∧ (3 : Site p) ≠ 0 ∧ (4 : Site p) ≠ 0 ∧
    (8 : Site p) ≠ 0 ∧ (9 : Site p) ≠ 0 := by
  have h2 : (2 : Site p) ≠ 0 := by
    rw [← Nat.cast_two]
    apply mt (ZMod.natCast_eq_zero_iff 2 p).mp
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : Site p) ≠ 0 := by
    have h : (↑(3 : ℕ) : ZMod p) ≠ 0 := by
      apply mt (ZMod.natCast_eq_zero_iff 3 p).mp
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using h
  have h4 : (4 : Site p) ≠ 0 := by
    rw [show (4 : Site p) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  refine ⟨h2,h3,h4,?_,?_⟩
  · rw [show (8 : Site p) = 4*2 by ring]
    exact mul_ne_zero h4 h2
  · rw [show (9 : Site p) = 3*3 by ring]
    exact mul_ne_zero h3 h3

def evenFrame (i : Fin 3) (v : Word p) : Word p :=
  if i = 2 then ((7*v.1+2*v.2)/3, (20*v.1+7*v.2)/3) else v

def oddFrame (i : Fin 3) (v : Word p) : Word p :=
  if i = 0 then v else if i = 1 then (v.1 - v.2/3, v.2)
  else (19*v.1/3 - 8*v.2/9, 32*v.1 - 13*v.2/3)

set_option maxHeartbeats 1000000 in
theorem frames (hp : 5 ≤ p) (i : Fin 3) (v : Word p) :
    evenFrame i (unEven i v) = v ∧ oddFrame i (unOdd i v) = v ∧
    unEven i (evenFrame i v) = v ∧ unOdd i (oddFrame i v) = v := by
  obtain ⟨_,h3,_,_,h9⟩ := units hp
  rcases v with ⟨x,z⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl <;> simp +decide [evenFrame, oddFrame, unEven, unOdd]
  all_goals repeat' first | constructor | rfl
  all_goals field_simp [h3,h9]; ring

theorem zero_even (i : Fin 3) : unEven i (0 : Word p) = 0 := by
  fin_cases i <;> norm_num [unEven]
theorem zero_odd (i : Fin 3) : unOdd i (0 : Word p) = 0 := by
  fin_cases i <;> norm_num [unOdd]

def mid (v : Word p) : Word p := (v.1,-3*v.2)
def tail (v : Word p) : Word p := (v.1,6*v.1+4*v.2)

set_option maxHeartbeats 1000000 in
theorem plane (hp : 5 ≤ p) (i : Fin 3) (v : Word p) :
    unOdd i (senderPlane i v).2.1 = mid (unEven i v) ∧
    unEven i (senderPlane i v).2.2 = tail (unEven i v) := by
  obtain ⟨_,h3,_,_,h9⟩ := units hp
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl <;> simp +decide [senderPlane, unOdd, unEven, mid, tail]
  all_goals repeat' first | constructor | rfl
  all_goals field_simp [h3,h9]; ring

def firstA (a b : Word p) : Word p × Word p :=
  ((-2*(a.1-b.1), (18*(a.1-b.1)-3*a.2-b.2)/4),
   (a.1-3*b.1, -(a.2+b.2)/2))

theorem force (hp : 5 ≤ p) (a b c : Word p)
    (h0 : (firstA a b).1 = 0)
    (h1 : (layerB ((firstA a b).2, (firstA c 0).1)).1 = 0) :
    b = mid a ∧ c = tail a := by
  obtain ⟨h2,h3,h4,h8,_⟩ := units hp
  have hx := congrArg Prod.fst h0
  have hz := congrArg Prod.snd h0
  simp only [firstA, Prod.fst_zero, Prod.snd_zero] at hx hz
  have head : a.1 = b.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr h2))
  have z := (div_eq_zero_iff.mp hz).resolve_right h4
  have hb : b = mid a := by
    refine Prod.ext head.symm ?_
    simp only [mid]
    rw [head] at z
    linear_combination -z
  have kx := congrArg Prod.fst h1
  have kz := congrArg Prod.snd h1
  simp only [firstA,layerB,hb,mid,Prod.fst_zero,Prod.snd_zero] at kx kz
  have hc : c.1 = a.1 := by
    apply mul_left_cancel₀ h2
    have eq := (mul_eq_zero.mp kx).resolve_left h4
    linear_combination eq
  have eq := (div_eq_zero_iff.mp kz).resolve_right h8
  rw [hc] at eq
  refine ⟨hb, Prod.ext hc ?_⟩
  simp only [tail]
  apply mul_left_cancel₀ h3
  have eq' := congrArg (fun u : Site p => 4*u) eq
  field_simp [h2,h4] at eq'
  apply mul_left_cancel₀ h2
  linear_combination -eq'

theorem propagated (hp : 5 ≤ p) (v : Word p) :
    firstA v (mid v) = (0,(-2*v.1,v.2)) ∧
    firstA (tail v) 0 = ((-2*v.1,-3*v.2), (v.1,-3*v.1-2*v.2)) ∧
    firstA (0 : Word p) 0 = 0 ∧
    layerB ((-2*v.1,v.2),(-2*v.1,-3*v.2)) = (0,(4*v.1,v.2)) ∧
    layerB ((v.1,-3*v.1-2*v.2),0) = ((4*v.1,-3*v.2/4), (v.1,3*v.1/2+v.2)) := by
  obtain ⟨h2,_,h4,h8,_⟩ := units hp
  simp only [firstA, layerB, mid, tail, Prod.mk.injEq,
    show (0 : Word p) = ((0 : Site p),0) from rfl,
    show (0 : Word p × Word p) = ((0 : Word p),0) from rfl]
  all_goals repeat' first | constructor | rfl
  all_goals first | ring1 | (field_simp [h2,h4,h8]; ring)

end Geometry
open Geometry

theorem label_matched (hp : 5 ≤ p) (i : Fin 3) (v : Word p) :
    circuitLabels i (senderPlane i v, 0) = injectY (received i v) := by
  obtain ⟨hm,ht⟩ := plane hp i v
  obtain ⟨ha,hb,hc,hd,he⟩ := propagated hp (unEven i v)
  have aa : layerA i (v, (senderPlane i v).2.1) = (0,(-2*(unEven i v).1,(unEven i v).2)) := by
    change firstA (unEven i v) (unOdd i _) = _
    rw [hm,ha]
  have ab : layerA i ((senderPlane i v).2.2, (0 : Word p)) =
      ((-2*(unEven i v).1,-3*(unEven i v).2), ((unEven i v).1,-3*(unEven i v).1-2*(unEven i v).2)) := by
    change firstA (unEven i _) (unOdd i 0) = _
    rw [zero_odd,ht,hb]
  have ac : layerA i ((0 : Word p),0) = 0 := by
    change firstA (unEven i 0) (unOdd i 0) = _
    rw [zero_even,zero_odd,hc]
  have hv : (senderPlane i v).1 = v := rfl
  simp only [circuitLabels, hv, Prod.fst_zero, Prod.snd_zero, aa, ab, ac, hd, he]
  rfl

theorem label_iff (hp : 5 ≤ p) (i : Fin 3) (x y : Labels p) :
    circuitLabels i (x,0) = injectY y ↔
      ∃ v, x = senderPlane i v ∧ y = received i v := by
  constructor
  · intro h
    have h0 : (firstA (unEven i x.1) (unOdd i x.2.1)).1 = 0 :=
      congrArg (fun t => t.1.1) h
    have h1 :
        (layerB ((firstA (unEven i x.1) (unOdd i x.2.1)).2,
          (firstA (unEven i x.2.2) (unOdd i 0)).1)).1 = 0 :=
      congrArg (fun t => t.1.2.1) h
    rw [zero_odd] at h1
    obtain ⟨hb,hc⟩ := force hp _ _ _ h0 h1
    obtain ⟨hm,ht⟩ := plane hp i x.1
    have hx : x = senderPlane i x.1 := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact (show Function.LeftInverse (oddFrame i) (unOdd (p := p) i)
            from fun v => (frames hp i v).2.1).injective (hb.trans hm.symm)
      · exact (show Function.LeftInverse (evenFrame i) (unEven (p := p) i)
            from fun v => (frames hp i v).1).injective (hc.trans ht.symm)
    refine ⟨x.1, hx, ?_⟩
    have hg := (label_matched hp i x.1)
    rw [← hx, h] at hg
    exact congrArg (fun t => (t.1.2.2,t.2.1,t.2.2.1)) hg
  · rintro ⟨v,rfl,rfl⟩
    exact label_matched hp i v

namespace Geometry
/-- Explicit lifts through the first layer, undoing the two local frames. -/
theorem layerA_onto (hp : 5 ≤ p) (i : Fin 3) (x y : Word p) :
    ∃ u v, layerA i (u,v) = (x,y) := by
  obtain ⟨h2,_,h4,_,_⟩ := units hp
  let a : Word p := (-3*x.1/4 - y.1/2, -9*x.1/2 - 2*x.2 + y.2)
  let b : Word p := (-x.1/4 - y.1/2, 9*x.1/2 + 2*x.2 - 3*y.2)
  refine ⟨evenFrame i a, oddFrame i b, ?_⟩
  change firstA (unEven i (evenFrame i a)) (unOdd i (oddFrame i b)) = _
  rw [(frames hp i a).2.2.1,(frames hp i b).2.2.2]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp only [firstA,a,b]
  all_goals field_simp [h2,h4]; ring

theorem layerB_onto (hp : 5 ≤ p) (x y : Word p) :
    ∃ u v, layerB (u,v) = (x,y) := by
  obtain ⟨h2,_,_,h8,_⟩ := units hp
  refine ⟨(3*x.1/8-y.1/2, -9*x.1/8 + 4*x.2 + y.2),
    (x.1/8 - y.1/2, 9*x.1/8 - 4*x.2 - 3*y.2), ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  all_goals simp only [layerB]
  all_goals field_simp [h2,h8]; ring

end Geometry

theorem circuitLabels_surjective (hp : 5 ≤ p) (i : Fin 3) :
    Function.Surjective (circuitLabels (p := p) i) := by
  rintro ⟨⟨a,b,c⟩,d,e,f⟩
  obtain ⟨v1,v2,h12⟩ := layerB_onto hp b c
  obtain ⟨v3,v4,h34⟩ := layerB_onto hp d e
  obtain ⟨u0,u1,h01⟩ := layerA_onto hp i a v1
  obtain ⟨u2,u3,h23⟩ := layerA_onto hp i v2 v3
  obtain ⟨u4,u5,h45⟩ := layerA_onto hp i v4 f
  refine ⟨((u0,u1,u2),(u3,u4,u5)), ?_⟩
  simp only [circuitLabels,h01,h23,h45,h12,h34]

theorem circuitLabels_bijective (hp : 5 ≤ p) (i : Fin 3) :
    Function.Bijective (circuitLabels (p := p) i) :=
  Finite.surjective_iff_bijective.mp (circuitLabels_surjective hp i)

/-- A receiver label outside the surviving plane necessarily has a nonzero
exterior component when propagated backwards. -/
theorem label_leaks (hp : 5 ≤ p) (i : Fin 3) (y : Labels p)
    (outside : ¬ ∃ v, y = received i v) :
    ∃ x b : Labels p, b ≠ 0 ∧ circuitLabels i (x,b) = injectY y := by
  obtain ⟨⟨x,b⟩,h⟩ := circuitLabels_surjective hp i (injectY y)
  refine ⟨x,b,?_,h⟩
  intro hb
  subst b
  obtain ⟨v,_,hy⟩ := (label_iff hp i x y).mp h
  exact outside ⟨v,hy⟩

end QW01
end

/- Logical -/
namespace QW01
variable {p : ℕ} [Fact p.Prime]
theorem logical_sender_add (i : Fin 3) (v w : Word p) :
    senderPlane i (v+w) = senderPlane i v + senderPlane i w := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> simp +decide [senderPlane, Prod.ext_iff]
  all_goals repeat' first | constructor | rfl
  all_goals ring

end QW01

/- BlockTrace -/
noncomputable section
namespace QW01
open scoped Matrix Kronecker

variable {p : ℕ} [Fact p.Prime]

/-- Group rows by receiver and discarded registers, columns by sender and exterior. -/
def fullU (U : Gates p) : Matrix (Three p × Three p) (Three p × Three p) ℂ :=
  Matrix.of fun yd xb => block U xb.2 yd.2 yd.1 xb.1

lemma block_pull_entry (U : Gates p) (X : Matrix (Three p) (Three p) ℂ) (x z b : Three p) :
    ((fullU U)ᴴ * (X ⊗ₖ (1 : Matrix (Three p) (Three p) ℂ)) * fullU U) (x,b) (z,b) =
      ∑ d, ((block U b d)ᴴ * X * block U b d) x z := by
  have split (f : Three p × Three p → ℂ) : ∑ u, f u = ∑ a, ∑ b, f (a,b) :=
    Fintype.sum_prod_type f
  simp only [Matrix.mul_apply, split, Matrix.conjTranspose_apply,
    fullU, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]

/-- The mixed exterior contributes the normalized trace of its tensor factor. -/
theorem pull_of_tensor (U : Gates p) (X A B : Matrix (Three p) (Three p) ℂ) (c : ℂ)
    (h : (fullU U)ᴴ * (X ⊗ₖ (1 : Matrix (Three p) (Three p) ℂ)) * fullU U = c • (A ⊗ₖ B)) :
    pull U X = (((p : ℂ)^3)⁻¹ * c * B.trace) • A := by
  apply Matrix.ext
  intro x z
  simp only [pull, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    ← block_pull_entry, h]
  simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply]
  simp only [← Finset.mul_sum]
  ac_rfl

end QW01
end

/- Positions -/
noncomputable section
namespace QW01
open scoped Matrix Kronecker

variable {p : ℕ}

/-- Bond coordinates (01,23,45) to input coordinates (012,345). -/
def posA : (Pair p × Pair p × Pair p) ≃ (Three p × Three p) where
  toFun := fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ => ((a,b,c),(d,e,f))
  invFun := fun ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ => ((a,b),(c,d),(e,f))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Bond coordinates (12,34,05) to intermediate coordinates (012,345). -/
def posB : (Pair p × Pair p × Pair p) ≃ (Three p × Three p) where
  toFun := fun ⟨⟨b,c⟩,⟨d,e⟩,⟨a,f⟩⟩ => ((a,b,c),(d,e,f))
  invFun := fun ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ => ((b,c),(d,e),(a,f))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Bond coordinates (12,34,05) to the output order (234,015). -/
def posOut : (Pair p × Pair p × Pair p) ≃ (Three p × Three p) where
  toFun := fun ⟨⟨b,c⟩,⟨d,e⟩,⟨a,f⟩⟩ => ((c,d,e),(a,b,f))
  invFun := fun ⟨⟨c,d,e⟩,⟨a,b,f⟩⟩ => ((b,c),(d,e),(a,f))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [Fact p.Prime]

def firstU (U : Gates p) : Matrix (Three p × Three p) (Three p × Three p) ℂ :=
  Matrix.reindex posA posA (U.g01 ⊗ₖ (U.g23 ⊗ₖ U.g45))

def secondU (U : Gates p) : Matrix (Three p × Three p) (Three p × Three p) ℂ :=
  Matrix.reindex posOut posB (U.g12 ⊗ₖ (U.g34 ⊗ₖ (1 : Bond p)))

end QW01
end

/- Roots -/
namespace QW01

variable {p : ℕ}

theorem root_zero : root (0 : Site p) = 1 := by
  simp [root]

variable [Fact p.Prime]

theorem root_add (a b : Site p) : root (a+b) = root a * root b := by
  unfold root
  rw [← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add]
  rcases lt_or_ge (a.val + b.val) p with h | h
  · rw [ZMod.val_add_of_lt h]
  · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [ZMod.val_add_val_of_le h, Nat.cast_add, mul_add, add_div,
        mul_div_cancel_right₀ _ hp, Complex.exp_periodic]

omit [Fact p.Prime] in
theorem root_unit (a : Site p) : star (root a) * root a = 1 := by
  unfold root
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul, neg_div, neg_add_cancel, Complex.exp_zero]

theorem root_star (a : Site p) : star (root a) = root (-a) := by
  apply mul_right_cancel₀ (show root a ≠ 0 from Complex.exp_ne_zero _)
  rw [root_unit, ← root_add, neg_add_cancel, root_zero]

theorem root_ne (a : Site p) (ha : a ≠ 0) : root a ≠ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hπ : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hv : (0 : ℝ) < a.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha))
  let x : ℝ := 2 * Real.pi * a.val / p
  have h₀ : 0 < x := div_pos (mul_pos hπ hv) hp
  have h₁ : x < 2 * Real.pi :=
    (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt a)) hπ)
  have eq : root a = Complex.exp ((x : ℂ) * Complex.I) := by
    unfold root x
    push_cast
    congr 1
    ring
  intro h
  rw [eq] at h
  have hc := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hc
  exact h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt ((neg_neg_of_pos hπ).trans h₀) h₁).mp hc)

end QW01

/- Words -/
noncomputable section
namespace QW01
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

def om (v w : Word p) : Site p := v.1*w.2 - v.2*w.1

def om2 (v w : Word p × Word p) : Site p := om v.1 w.1 + om v.2 w.2

def om3 (v w : Labels p) : Site p := om v.1 w.1 + om v.2.1 w.2.1 + om v.2.2 w.2.2

theorem two_ne_word (hp : 5 ≤ p) : (2 : Site p) ≠ 0 := by
  intro h
  have v : (2 : Site p).val = 2 := ZMod.val_ofNat_of_lt (show 2 < p by omega)
  rw [h, ZMod.val_zero] at v
  contradiction

theorem entry_zero (a b : Site p) : entry 0 a b = if a = b then 1 else 0 := by
  simp [entry, root_zero]

theorem entry_mul (hp : 5 ≤ p) (v w : Word p) (a b : Site p) :
    (∑ t, entry v a t * entry w t b) = root (-om v w / 2) * entry (v+w) a b := by
  rw [Finset.sum_eq_single_of_mem (b + w.1) (Finset.mem_univ _) _]
  · simp only [entry, Prod.fst_add, Prod.snd_add, if_true, add_assoc b w.1 v.1,
      add_comm w.1 v.1]
    by_cases h : a = b + (v.1+w.1)
    · rw [if_pos h, if_pos h, ← root_add, ← root_add]
      congr 1
      unfold om
      have hn := two_ne_word hp
      field_simp
      ring
    · rw [if_neg h, if_neg h, zero_mul, mul_zero]
  · intro t _ ht
    simp [entry, ht]

theorem entry_adj (hp : 5 ≤ p) (v : Word p) (a b : Site p) :
    star (entry v b a) = entry (-v) a b := by
  simp only [entry, Prod.fst_neg, Prod.snd_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  by_cases h : a + v.1 = b
  · rw [if_pos h.symm, if_pos h, root_star, ← h]
    congr 1
    have hn := two_ne_word hp
    field_simp
    ring
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

theorem word2_zero : word2 (0 : Word p × Word p) = 1 := by
  ext a b
  simp [word2, entry_zero, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem word2_mul (hp : 5 ≤ p) (v w : Word p × Word p) :
    word2 v * word2 w = root (-om2 v w / 2) • word2 (v+w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, word2, Matrix.of_apply,
    Prod.fst_add, Prod.snd_add, Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, t, 2, u]
    rw [mul_mul_mul_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, entry_mul hp]
  rw [mul_mul_mul_comm, om2, neg_add, add_div, root_add]

theorem word2_adj (hp : 5 ≤ p) (v : Word p × Word p) :
    (word2 v)ᴴ = word2 (-v) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, word2, Matrix.of_apply, Prod.fst_neg,
    Prod.snd_neg, star_mul, entry_adj hp]
  exact mul_comm _ _

theorem word3_zero : word3 (0 : Labels p) = 1 := by
  ext a b
  simp [word3, entry_zero, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem word3_mul (hp : 5 ≤ p) (v w : Labels p) :
    word3 v * word3 w = root (-om3 v w / 2) • word3 (v+w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, word3, Matrix.of_apply,
    Prod.fst_add, Prod.snd_add, Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, t, 2, u, 2, r]
    rw [mul_mul_mul_comm, mul_mul_mul_comm
      (entry v.1 a.1 t) (entry v.2.1 a.2.1 u)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, entry_mul hp]
  rw [mul_mul_mul_comm (root (-om v.1 w.1/2)), mul_mul_mul_comm,
    om3, neg_add, neg_add, add_div, add_div, root_add, root_add]

theorem word3_adj (hp : 5 ≤ p) (v : Labels p) :
    (word3 v)ᴴ = word3 (-v) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, word3, Matrix.of_apply, Prod.fst_neg,
    Prod.snd_neg, star_mul, entry_adj hp]
  ring

end QW01
end

/- Reword -/
/-! Centered Weyl tensors in the two physical bond orders and the readout order. -/
noncomputable section
namespace QW01
open scoped Matrix Kronecker
variable {p : ℕ} [Fact p.Prime]

def word6 (v : Six p) := word3 v.1 ⊗ₖ word3 v.2

def word6Out (v : Six p) :=
  word3 (v.1.2.2, v.2.1, v.2.2.1) ⊗ₖ word3 (v.1.1,v.1.2.1,v.2.2.2)

theorem word6_inject (y : Labels p) :
    word6Out (injectY y) = word3 y ⊗ₖ (1 : Matrix (Three p) (Three p) ℂ) := by
  change word3 y ⊗ₖ word3 0 = _
  rw [word3_zero]

theorem word6_A (v : Six p) :
    word6 v = Matrix.reindex posA posA
      (word2 (v.1.1,v.1.2.1) ⊗ₖ (word2 (v.1.2.2,v.2.1) ⊗ₖ word2 (v.2.2.1,v.2.2.2))) := by
  ext a b
  simp only [word6, word3, word2, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, posA, Equiv.coe_fn_symm_mk]
  ac_rfl

theorem word6_B (v : Six p) :
    word6 v = Matrix.reindex posB posB
      (word2 (v.1.2.1,v.1.2.2) ⊗ₖ (word2 (v.2.1,v.2.2.1) ⊗ₖ word2 (v.1.1,v.2.2.2))) := by
  ext a b
  simp only [word6, word3, word2, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, posB, Equiv.coe_fn_symm_mk]
  ac_rfl

theorem word6_Out (v : Six p) :
    word6Out v = Matrix.reindex posOut posOut
      (word2 (v.1.2.1,v.1.2.2) ⊗ₖ (word2 (v.2.1,v.2.2.1) ⊗ₖ word2 (v.1.1,v.2.2.2))) := by
  ext a b
  simp only [word6Out, word3, word2, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, posOut, Equiv.coe_fn_symm_mk]
  ac_rfl

end QW01
end

/- Factored -/
namespace QW01
open scoped Matrix Kronecker
variable {p : ℕ} [Fact p.Prime]

/-- The five physical bonds implement the block matrix of the six-site channel.
The identity in the second layer passes wires 0 and 5 to the discarded register. -/
theorem fullU_eq (U : Gates p) : fullU U = secondU U * firstU U := by
  apply Matrix.ext
  rintro ⟨⟨y₂,y₃,y₄⟩,⟨d₀,d₁,d₅⟩⟩ ⟨⟨x₀,x₁,x₂⟩,⟨b₃,b₄,b₅⟩⟩
  rw [Matrix.mul_apply, ← Equiv.sum_comp posB]
  change (∑ t₁ : Site p, ∑ t₂ : Site p, ∑ t₃ : Site p, ∑ t₄ : Site p,
      U.g12 (d₁,y₂) (t₁,t₂) * U.g34 (y₃,y₄) (t₃,t₄) *
      U.g01 (d₀,t₁) (x₀,x₁) * U.g23 (t₂,t₃) (x₂,b₃) *
      U.g45 (t₄,d₅) (b₄,b₅)) =
    ∑ t : Pair p × Pair p × Pair p,
      U.g12 (d₁,y₂) t.1 * (U.g34 (y₃,y₄) t.2.1 * (1 : Bond p) (d₀,d₅) t.2.2) *
      (U.g01 (t.2.2.1,t.1.1) (x₀,x₁) * (U.g23 (t.1.2,t.2.1.1) (x₂,b₃) *
        U.g45 (t.2.1.2,t.2.2.2) (b₄,b₅)))
  simp only [Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, mul_assoc]

end QW01

/- Symplectic -/
/-! The two physical layers preserve the centered Weyl product. -/
namespace QW01
variable {p : ℕ} [Fact p.Prime]

private lemma small_nonzero (n : ℕ) (h : 0 < n) (hp : n < p) : (n : Site p) ≠ 0 :=
  fun e => hp.not_ge (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff n p).mp e))

private lemma ue_add (i : Fin 3) (v w : Word p) :
    unEven i (v + w) = unEven i v + unEven i w := by
  unfold unEven
  split
  · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · rfl

private lemma uo_add (i : Fin 3) (v w : Word p) :
    unOdd i (v + w) = unOdd i v + unOdd i w := by
  unfold unOdd
  split
  · rfl
  · split <;> ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private lemma ue_om (hp : 5 ≤ p) (i : Fin 3) (v w : Word p) :
    om (unEven i v) (unEven i w) = om v w := by
  have h3 : (3 : Site p) ≠ 0 := by
    simpa using (small_nonzero (p:=p) 3 (by decide) (by omega))
  unfold unEven
  split
  · simp only [om]
    field_simp [h3]
    ring
  · rfl

private lemma uo_om (hp : 5 ≤ p) (i : Fin 3) (v w : Word p) :
    om (unOdd i v) (unOdd i w) = om v w := by
  have h3 : (3 : Site p) ≠ 0 := by
    simpa using (small_nonzero (p:=p) 3 (by decide) (by omega))
  have h9 : (9 : Site p) ≠ 0 := by
    rw [show (9 : Site p) = 3 * 3 by ring]
    exact mul_ne_zero h3 h3
  unfold unOdd
  split
  · rfl
  · split <;> simp only [om] <;> field_simp [h3,h9] <;> ring

theorem layerA_add (_hp : 5 ≤ p) (i : Fin 3) (v w : Word p × Word p) :
    layerA i (v+w) = layerA i v + layerA i w := by
  ext <;> simp only [layerA, Prod.fst_add, Prod.snd_add, ue_add, uo_add] <;> ring

theorem layerA_om (hp : 5 ≤ p) (i : Fin 3) (v w : Word p × Word p) :
    om2 (layerA i v) (layerA i w) = om2 v w := by
  have h2 : (2 : Site p) ≠ 0 := by
    simpa using (small_nonzero (p:=p) 2 (by decide) (by omega))
  have h4 : (4 : Site p) ≠ 0 := by
    simpa using (small_nonzero (p:=p) 4 (by decide) (by omega))
  change _ = om v.1 w.1 + om v.2 w.2
  rw [← ue_om hp i v.1 w.1, ← uo_om hp i v.2 w.2]
  simp only [om2, om, layerA]
  field_simp [h2,h4]
  ring

theorem layerB_add (_hp : 5 ≤ p) (v w : Word p × Word p) :
    layerB (v+w) = layerB v + layerB w := by
  ext <;> simp only [layerB, Prod.fst_add, Prod.snd_add] <;> ring

theorem layerB_om (hp : 5 ≤ p) (v w : Word p × Word p) :
    om2 (layerB v) (layerB w) = om2 v w := by
  have h2 : (2 : Site p) ≠ 0 := by
    simpa using (small_nonzero (p:=p) 2 (by decide) (by omega))
  have h8 : (8 : Site p) ≠ 0 := by
    rw [show (8 : Site p) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  simp only [om2, om, layerB]
  field_simp [h2,h8]
  ring
end QW01

/- Phase -/
/-! Symplecticity cancels the cocycle for *all* allowed gate lifts. -/
namespace QW01
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

private lemma word2_nz (v : Word p × Word p) : word2 v ≠ 0 := by
  intro h
  have e := congrArg (fun M : Bond p => M (v.1.1, v.2.1) (0, 0)) h
  simp [word2, entry, root, Complex.exp_ne_zero] at e

theorem lift_phase (hp : 5 ≤ p) (s : Word p × Word p → Word p × Word p)
    (U : Bond p) (ha : ∀ v w, s (v+w) = s v + s w)
    (ho : ∀ v w, om2 (s v) (s w) = om2 v w) (hl : lifts s U) :
    ∃ c : Word p × Word p → ℂ, c 0 = 1 ∧ (∀ v w, c (v+w) = c v * c w) ∧
      ∀ v, star (c v) * c v = 1 ∧ Uᴴ * word2 (s v) * U = star (c v) • word2 v := by
  obtain ⟨hu, h⟩ := hl
  choose c hc hf using h
  have mult (v w : Word p × Word p) : c (v+w) = c v * c w := by
    have e : U * (word2 v * word2 w) * Uᴴ =
        (U * word2 v * Uᴴ) * (U * word2 w * Uᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
    rw [hf v, hf w, Matrix.smul_mul, Matrix.mul_smul, word2_mul hp (s v) (s w), ho, word2_mul hp v w,
      Matrix.mul_smul, Matrix.smul_mul, hf, ha, smul_smul, smul_smul, smul_smul] at e
    have j := smul_left_injective ℂ (word2_nz (s v + s w)) e
    apply mul_left_cancel₀ (show root (-om2 v w / 2) ≠ 0 from Complex.exp_ne_zero _)
    exact j.trans (by ring)
  refine ⟨c, ?_, mult, fun v => ⟨hc v, ?_⟩⟩
  · have h0 : c 0 ≠ 0 := right_ne_zero_of_mul (by rw [hc]; exact one_ne_zero)
    apply mul_left_cancel₀ h0
    rw [← mult, add_zero, mul_one]
  · have e : word2 (s v) = star (c v) • (U * word2 v * Uᴴ) := by
      rw [hf, smul_smul, hc, one_smul]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- Use the conjugate character if the desired action is the pullback. -/
theorem lift_character (hp : 5 ≤ p) (s : Word p × Word p → Word p × Word p)
    (U : Bond p) (ha : ∀ v w, s (v+w) = s v + s w)
    (ho : ∀ v w, om2 (s v) (s w) = om2 v w) (hl : lifts s U) :
    ∃ c : Word p × Word p → ℂ, c 0 = 1 ∧ (∀ v w, c (v+w) = c v * c w) ∧
      ∀ v, star (c v) * c v = 1 ∧ Uᴴ * word2 (s v) * U = c v • word2 v := by
  obtain ⟨c, h0, ha', hu⟩ := lift_phase hp s U ha ho hl
  refine ⟨fun v => star (c v), ?_, ?_, fun v => ⟨?_, (hu v).2⟩⟩
  · simp only [h0, star_one]
  · intro v w
    dsimp only
    rw [ha', star_mul, mul_comm]
  · rw [star_star, mul_comm, (hu v).1]

end QW01

/- Covariance -/
/-! Two-layer covariance, with no restriction on the phases of the five lifts. -/
noncomputable section
namespace QW01
open scoped Matrix Kronecker
variable {p : ℕ} [Fact p.Prime]

private lemma tensor_pull
    {U V W A B C X Y Z : Bond p} {a b c : ℂ}
    (h₁ : Uᴴ * A * U = a • X) (h₂ : Vᴴ * B * V = b • Y) (h₃ : Wᴴ * C * W = c • Z)
    (inE outE : (Pair p × Pair p × Pair p) ≃ (Three p × Three p)) :
    (Matrix.reindex outE inE (U ⊗ₖ (V ⊗ₖ W)))ᴴ *
      Matrix.reindex outE outE (A ⊗ₖ (B ⊗ₖ C)) *
      Matrix.reindex outE inE (U ⊗ₖ (V ⊗ₖ W)) =
      (a * (b * c)) • Matrix.reindex inE inE (X ⊗ₖ (Y ⊗ₖ Z)) := by
  simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    h₁, h₂, h₃, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [show c * b * a = a * (b * c) by ac_rfl]
  rfl

private lemma phase_product {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) :
    star (a*b) * (a*b) = 1 := by
  rw [star_mul, mul_comm (star b), mul_mul_mul_comm, ha, hb, mul_one]

private def firstLabels (i : Fin 3) (v : Six p) : Six p :=
  let a := layerA i (v.1.1,v.1.2.1)
  let b := layerA i (v.1.2.2,v.2.1)
  let c := layerA i (v.2.2.1,v.2.2.2)
  ((a.1,a.2,b.1),(b.2,c.1,c.2))

private def secondLabels (v : Six p) : Six p :=
  let d := layerB (v.1.2.1,v.1.2.2)
  let e := layerB (v.2.1,v.2.2.1)
  ((v.1.1,d.1,d.2),(e.1,e.2,v.2.2.2))

private lemma firstLabels_add (hp : 5 ≤ p) (i : Fin 3) (v w : Six p) :
    firstLabels i (v + w) = firstLabels i v + firstLabels i w := by
  change let a := layerA i ((v.1.1,v.1.2.1)+(w.1.1,w.1.2.1))
         let b := layerA i ((v.1.2.2,v.2.1)+(w.1.2.2,w.2.1))
         let c := layerA i ((v.2.2.1,v.2.2.2)+(w.2.2.1,w.2.2.2))
         ((a.1,a.2,b.1),(b.2,c.1,c.2)) = firstLabels i v + firstLabels i w
  simp only [layerA_add hp i]
  rfl

private lemma covA (hp : 5 ≤ p) (i : Fin 3) (U : Gates p) (hu : valid i U) :
    ∃ c : Six p → ℂ, c 0 = 1 ∧ (∀ v w, c (v+w) = c v * c w) ∧
      ∀ v, star (c v) * c v = 1 ∧
        (firstU U)ᴴ * word6 (firstLabels i v) * firstU U = c v • word6 v := by
  obtain ⟨a, az, aa, ha⟩ := lift_character hp _ _ (layerA_add hp i) (layerA_om hp i) hu.1
  obtain ⟨b, bz, ba, hb⟩ := lift_character hp _ _ (layerA_add hp i) (layerA_om hp i) hu.2.1
  obtain ⟨c, cz, ca, hc⟩ := lift_character hp _ _ (layerA_add hp i) (layerA_om hp i) hu.2.2.1
  refine ⟨fun v => a (v.1.1,v.1.2.1) * (b (v.1.2.2,v.2.1) * c (v.2.2.1,v.2.2.2)), ?_, ?_, ?_⟩
  · change a 0 * (b 0 * c 0) = _
    rw [az,bz,cz,mul_one,mul_one]
  · intro v w
    change a ((v.1.1,v.1.2.1)+(w.1.1,w.1.2.1)) *
      (b ((v.1.2.2,v.2.1)+(w.1.2.2,w.2.1)) *
       c ((v.2.2.1,v.2.2.2)+(w.2.2.1,w.2.2.2))) = _
    rw [aa,ba,ca]
    dsimp only
    ac_rfl
  · intro v
    have A := ha (v.1.1,v.1.2.1)
    have B := hb (v.1.2.2,v.2.1)
    have C := hc (v.2.2.1,v.2.2.2)
    refine ⟨phase_product A.1 (phase_product B.1 C.1), ?_⟩
    rw [word6_A, word6_A]
    exact tensor_pull A.2 B.2 C.2 posA posA

private lemma covB (hp : 5 ≤ p) (i : Fin 3) (U : Gates p) (hu : valid i U) :
    ∃ c : Six p → ℂ, c 0 = 1 ∧ (∀ v w, c (v+w) = c v * c w) ∧
      ∀ v, star (c v) * c v = 1 ∧
        (secondU U)ᴴ * word6Out (secondLabels v) * secondU U = c v • word6 v := by
  obtain ⟨a, az, aa, ha⟩ := lift_character hp _ _ (layerB_add hp) (layerB_om hp) hu.2.2.2.1
  obtain ⟨b, bz, ba, hb⟩ := lift_character hp _ _ (layerB_add hp) (layerB_om hp) hu.2.2.2.2
  refine ⟨fun v => a (v.1.2.1,v.1.2.2) * (b (v.2.1,v.2.2.1) * 1), ?_, ?_, ?_⟩
  · change a 0 * (b 0 * 1) = _
    rw [az,bz,mul_one,mul_one]
  · intro v w
    change a ((v.1.2.1,v.1.2.2)+(w.1.2.1,w.1.2.2)) *
      (b ((v.2.1,v.2.2.1)+(w.2.1,w.2.2.1)) * 1) = _
    rw [aa,ba]
    simp only [mul_one]
    ac_rfl
  · intro v
    have A := ha (v.1.2.1,v.1.2.2)
    have B := hb (v.2.1,v.2.2.1)
    have C : (1 : Bond p)ᴴ * word2 (v.1.1,v.2.2.2) * 1 =
        (1 : ℂ) • word2 (v.1.1,v.2.2.2) := by simp
    refine ⟨phase_product A.1 (phase_product B.1 (by simp)), ?_⟩
    rw [word6_Out, word6_B]
    exact tensor_pull A.2 B.2 C posB posOut

theorem covariance (hp : 5 ≤ p) (i : Fin 3) (U : Gates p) (hu : valid i U) :
    ∃ c : Six p → ℂ, c 0 = 1 ∧ (∀ v w, c (v+w) = c v * c w) ∧
      ∀ v, star (c v) * c v = 1 ∧
        (fullU U)ᴴ * word6Out (circuitLabels i v) * fullU U = c v • word6 v := by
  obtain ⟨a, az, aa, ha⟩ := covA hp i U hu
  obtain ⟨b, bz, ba, hb⟩ := covB hp i U hu
  refine ⟨fun v => b (firstLabels i v) * a v, ?_, ?_, ?_⟩
  · have h := firstLabels_add hp i 0 0
    rw [zero_add] at h
    have hz : firstLabels i (0 : Six p) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    dsimp only
    rw [hz, az, bz, mul_one]
  · intro v w
    dsimp only
    rw [firstLabels_add hp i, ba, aa, mul_mul_mul_comm]
  · intro v
    have B := hb (firstLabels i v)
    refine ⟨phase_product B.1 (ha v).1, ?_⟩
    change (fullU U)ᴴ * word6Out (secondLabels (firstLabels i v)) * fullU U = _
    rw [fullU_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc (firstU U)ᴴ,
      Matrix.mul_assoc (firstU U)ᴴ, ← Matrix.mul_assoc _ (secondU U), B.2,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, (ha v).2, smul_smul]

end QW01
end

/- WordTrace -/
namespace QW01

variable {p : ℕ} [Fact p.Prime]

theorem root_sum (z : Site p) (hz : z ≠ 0) :
    (∑ a : Site p, root (z * a)) = 0 := by
  have h : root z * (∑ a : Site p, root (z * a)) = ∑ a : Site p, root (z * a) := by
    rw [Finset.mul_sum]
    simpa only [Equiv.coe_addLeft, mul_add, mul_one, root_add] using
      Equiv.sum_comp (Equiv.addLeft (1 : Site p)) (fun a => root (z * a))
  exact (mul_eq_zero.mp (show (root z - 1) * (∑ a : Site p, root (z * a)) = 0 by
    rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr (root_ne _ hz))

theorem entry_trace (v : Word p) :
    (∑ a : Site p, entry v a a) = if v = 0 then (p : ℂ) else 0 := by
  obtain ⟨x,z⟩ := v
  by_cases hx : x = 0
  · subst x
    by_cases hz : z = 0
    · subst z
      simp [entry, root_zero, Prod.ext_iff, Site, ZMod.card]
    · simp [entry, Prod.ext_iff, hz, root_sum _ hz]
  · simp [entry, Prod.ext_iff, left_eq_add, hx]

theorem word3_trace (v : Labels p) :
    (word3 v).trace = if v = 0 then (p : ℂ)^3 else 0 := by
  obtain ⟨x,y,z⟩ := v
  simp only [Matrix.trace, Matrix.diag_apply, word3, Matrix.of_apply, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, entry_trace]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    simp [Prod.ext_iff, hx, hy, hz, pow_succ]

end QW01

/- Receiver -/
namespace QW01
end QW01

open QW01

theorem solution (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (i : Fin 3)
    (U : Gates p) (hu : valid i U) :
    (∃ c : Word p → ℂ, c 0 = 1 ∧ (∀ u v, c (u+v) = c u * c v) ∧
      ∀ v, star (c v) * c v = 1 ∧
        pull U (word3 (received i v)) = c v • word3 (senderPlane i v)) ∧
    (∀ y : Labels p, (¬ ∃ v, y = received i v) → pull U (word3 y) = 0) := by
  obtain ⟨c,h0,ha,hword⟩ := covariance hp i U hu
  have raw (x b y : Labels p) (he : circuitLabels i (x,b) = injectY y) :
      pull U (word3 y) =
        (((p : ℂ)^3)⁻¹ * c (x,b) * (if b = 0 then (p : ℂ)^3 else 0)) • word3 x := by
    have hw := (hword (x,b)).2
    rw [he, word6_inject] at hw
    rw [← word3_trace b]
    exact pull_of_tensor U (word3 y) (word3 x) (word3 b) (c (x,b)) hw
  constructor
  · refine ⟨fun v => c (senderPlane i v,0), ?_, ?_, ?_⟩
    · have h := logical_sender_add (p := p) i 0 0
      rw [zero_add] at h
      have hz : senderPlane i (0 : Word p) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
      dsimp only
      rw [hz]
      exact h0
    · intro v w
      dsimp only
      rw [logical_sender_add, ← ha]
      simp only [Prod.mk_add_mk, zero_add]
    · intro v
      refine ⟨(hword (senderPlane i v,0)).1, ?_⟩
      have hn : (p : ℂ)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      rw [raw _ _ _ (label_matched hp i v), if_pos rfl, mul_right_comm,
        inv_mul_cancel₀ hn, one_mul]
  · intro y outside
    obtain ⟨x, b, hb, hy⟩ := label_leaks hp i y outside
    rw [raw x b y hy, if_neg hb, mul_zero, zero_smul]
