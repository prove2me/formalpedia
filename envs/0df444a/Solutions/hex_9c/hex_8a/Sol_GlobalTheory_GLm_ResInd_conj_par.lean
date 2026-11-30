-- Prove2me | solution 1 for GlobalTheory.GLm.ResInd.conj_par
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:50:33.418051+00:00
-- url     : https://prove2.me/submissions/43978e13-6cc0-445b-8a65-3b361287005e

import Theorems.hex_62.hex_e9.Thm_GlobalTheory_GLm_ParBasic_card_fibre
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical

section
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}

theorem aux_tl_apply (M : Mt g (a + b)) (i j : Fin a) : tl a M i j = M (Fin.castAdd b i) (Fin.castAdd b j) := by
  unfold tl entN
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

theorem aux_br_apply (M : Mt g (a + b)) (i j : Fin b) : br a b M i j = M (Fin.natAdd a i) (Fin.natAdd a j) := by
  unfold br entN
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

theorem aux_inPar_one (n : ℕ) : InPar a (1 : Mt g n) := by
  intro i j hj hi
  rw [Matrix.one_apply, if_neg]
  intro h; rw [h] at hi; omega

theorem aux_toG_val {n : ℕ} {M : Mt g n} (h : IsUnit M) : (toG M).val = M := by
  unfold toG
  rw [dif_pos h, IsUnit.unit_spec]

theorem aux_inPar_mul {x y : Mt g (a + b)} (hx : InPar a x) (hy : InPar a y) : InPar a (x * y) := by
  intro i j hj hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : (k : ℕ) < a
  · rw [hx i k hk hi, zero_mul]
  · rw [hy k j hj (not_lt.mp hk), mul_zero]

theorem aux_inPar_pow (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) (n : ℕ) :
    InPar a ((x ^ n : Gn g (a + b)) : Mt g (a + b)) := by
  induction n with
  | zero => rw [pow_zero, Units.val_one]; exact aux_inPar_one _
  | succ n ih => rw [pow_succ, Units.val_mul]; exact aux_inPar_mul ih h

theorem aux_inPar_inv (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) :
    InPar a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) := by
  have : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  have e : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hpos : 0 < orderOf x := orderOf_pos x
    rw [← pow_succ', show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one]
  rw [e]; exact aux_inPar_pow x h _

theorem aux_inPar_iff (x : Gn g (a + b)) :
    InPar a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) ↔ InPar a (x : Mt g (a + b)) := by
  constructor
  · intro h
    have := aux_inPar_inv x⁻¹ h
    rwa [inv_inv] at this
  · exact aux_inPar_inv x

theorem aux_tl_mul {x y : Mt g (a + b)} (hy : InPar a y) : tl a (x * y) = tl a x * tl a y := by
  funext i j
  rw [aux_tl_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have : ∑ k : Fin b, x (Fin.castAdd b i) (Fin.natAdd a k) * y (Fin.natAdd a k) (Fin.castAdd b j) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hy _ _ (by simp) (by simp), mul_zero]
  rw [this, add_zero]
  exact Finset.sum_congr rfl (fun k _ => by rw [aux_tl_apply, aux_tl_apply])

theorem aux_br_mul {x y : Mt g (a + b)} (hx : InPar a x) : br a b (x * y) = br a b x * br a b y := by
  funext i j
  rw [aux_br_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have : ∑ k : Fin a, x (Fin.natAdd a i) (Fin.castAdd b k) * y (Fin.castAdd b k) (Fin.natAdd a j) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hx _ _ (by simp) (by simp), zero_mul]
  rw [this, zero_add]
  exact Finset.sum_congr rfl (fun k _ => by rw [aux_br_apply, aux_br_apply])

theorem aux_tl_one : tl a (1 : Mt g (a + b)) = 1 := by
  funext i j
  rw [aux_tl_apply, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

theorem aux_br_one : br a b (1 : Mt g (a + b)) = 1 := by
  funext i j
  rw [aux_br_apply, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

theorem aux_units (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) :
    IsUnit (tl a (x : Mt g (a + b))) ∧ IsUnit (br a b (x : Mt g (a + b))) := by
  have hi := aux_inPar_inv x h
  have e : (x : Mt g (a + b)) * ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := Units.mul_inv x
  have t : tl a (x : Mt g (a + b)) * tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_tl_mul hi, e, aux_tl_one]
  have s : br a b (x : Mt g (a + b)) * br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_br_mul h, e, aux_br_one]
  exact ⟨⟨⟨_, _, t, mul_eq_one_comm.mp t⟩, rfl⟩, ⟨⟨_, _, s, mul_eq_one_comm.mp s⟩, rfl⟩⟩

theorem aux_toG_inv (x : Gn g (a + b)) (h : InPar a (x : Mt g (a + b))) :
    (toG (tl a (x : Mt g (a + b))))⁻¹ = toG (tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) ∧
    (toG (br a b (x : Mt g (a + b))))⁻¹ = toG (br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) := by
  have hi := aux_inPar_inv x h
  have e : (x : Mt g (a + b)) * ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := Units.mul_inv x
  have t : tl a (x : Mt g (a + b)) * tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_tl_mul hi, e, aux_tl_one]
  have s : br a b (x : Mt g (a + b)) * br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) = 1 := by
    rw [← aux_br_mul h, e, aux_br_one]
  have u1 := aux_units x h
  have ee : ((x⁻¹ : Gn g (a + b)) : Mt g (a + b)) * (x : Mt g (a + b)) = 1 := Units.inv_mul x
  have u2 : IsUnit (tl a ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) ∧ IsUnit (br a b ((x⁻¹ : Gn g (a + b)) : Mt g (a + b))) :=
    aux_units x⁻¹ hi
  constructor
  · refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, aux_toG_val u1.1, aux_toG_val u2.1, Units.val_one, t]
  · refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, aux_toG_val u1.2, aux_toG_val u2.2, Units.val_one, s]

theorem aux_sum_par (Φ : Gn g a → Gn g b → ℂ) :
    (∑ x : Gn g (a + b), if InPar a (x : Mt g (a + b)) then
      Φ (toG (tl a (x : Mt g (a + b)))) (toG (br a b (x : Mt g (a + b)))) else 0) =
      (g : ℂ) ^ (a * b) * ∑ h₁, ∑ h₂, Φ h₁ h₂ := by
  have key : ∀ x : Gn g (a + b), (if InPar a (x : Mt g (a + b)) then
        Φ (toG (tl a (x : Mt g (a + b)))) (toG (br a b (x : Mt g (a + b)))) else 0)
      = ∑ p : Gn g a × Gn g b, (if InPar a (x : Mt g (a + b)) ∧ tl a (x : Mt g (a + b)) = (p.1 : Mt g a) ∧
        br a b (x : Mt g (a + b)) = (p.2 : Mt g b) then Φ p.1 p.2 else 0) := by
    intro x
    by_cases h : InPar a (x : Mt g (a + b))
    · have u := aux_units x h
      rw [if_pos h, Finset.sum_eq_single (toG (tl a (x : Mt g (a + b))), toG (br a b (x : Mt g (a + b))))]
      · rw [if_pos ⟨h, (aux_toG_val u.1).symm, (aux_toG_val u.2).symm⟩]
      · intro p _ hp
        refine if_neg (fun hc => hp ?_)
        refine Prod.ext (Units.ext ?_) (Units.ext ?_)
        · rw [aux_toG_val u.1]; exact hc.2.1.symm
        · rw [aux_toG_val u.2]; exact hc.2.2.symm
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [if_neg h]
      exact (Finset.sum_eq_zero (fun p _ => if_neg (fun hc => h hc.1))).symm
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_comm, ← Fintype.sum_prod_type' (fun h₁ h₂ => Φ h₁ h₂), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, GlobalTheory.GLm.ParBasic.card_fibre p.1 p.2, nsmul_eq_mul]
  push_cast; ring
end

section
variable {g : ℕ} [Fact g.Prime]

theorem aux_card_inR (i b : ℕ) :
    ((Finset.univ.filter fun p : Gn g (i + b) => InR i (p : Mt g (i + b))).card : ℂ) =
      (g : ℂ) ^ (i * b) * Fintype.card (Gn g i) *
        (Finset.univ.filter fun u : Gn g (i + b - i) => IsUniUp (u : Mt g (i + b - i))).card := by
  have hb : i + b - i = b := by omega
  have e : (Finset.univ.filter fun u : Gn g (i + b - i) => IsUniUp (u : Mt g (i + b - i))).card
      = (Finset.univ.filter fun u : Gn g b => IsUniUp (u : Mt g b)).card := by
    rw [hb]
  have e2 : (Finset.univ.filter fun p : Gn g (i + b) => InR i (p : Mt g (i + b))).card
      = (Finset.univ.filter fun p : Gn g (i + b) => InPar i (p : Mt g (i + b)) ∧ IsUniUp (br i b (p : Mt g (i + b)))).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold InR
    rw [hb]
  rw [e, e2]
  have h := aux_sum_par (g := g) (a := i) (b := b) (fun _ h₂ => if IsUniUp (h₂ : Mt g b) then (1:ℂ) else 0)
  have lhs : (∑ x : Gn g (i + b), if InPar i (x : Mt g (i + b)) then
        (if IsUniUp ((toG (br i b (x : Mt g (i + b)))) : Mt g b) then (1:ℂ) else 0) else 0)
      = ((Finset.univ.filter fun p : Gn g (i + b) => InPar i (p : Mt g (i + b)) ∧ IsUniUp (br i b (p : Mt g (i + b)))).card : ℂ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : InPar i (x : Mt g (i + b))
    · have u := aux_units (a := i) (b := b) x hx
      rw [if_pos hx, aux_toG_val u.2]
      simp only [hx, true_and]
    · rw [if_neg hx, if_neg (fun h => hx h.1)]
  rw [← lhs, h, Finset.sum_const, Finset.card_univ, Finset.sum_boole, nsmul_eq_mul]
  ring

def aux_pairs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2

def aux_mk {m : ℕ} (f : aux_pairs m → ZMod g) : Mt g m :=
  Matrix.of fun i j => if h : i < j then f ⟨(i, j), by simp [aux_pairs, h]⟩ else if i = j then 1 else 0

theorem aux_mk_uni {m : ℕ} (f : aux_pairs m → ZMod g) : IsUniUp (aux_mk f) := by
  intro i j
  constructor
  · intro h
    have h1 : ¬ i < j := fun h' => lt_asymm h h'
    have h2 : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
    simp only [aux_mk, Matrix.of_apply, dif_neg h1, if_neg h2]
  · intro h
    subst h
    simp only [aux_mk, Matrix.of_apply, dif_neg (lt_irrefl i), if_pos rfl, if_true]

theorem aux_mk_unit {m : ℕ} (f : aux_pairs m → ZMod g) : IsUnit (aux_mk f) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hbt : (aux_mk f).BlockTriangular id := fun i j h => (aux_mk_uni f i j).1 h
  rw [Matrix.det_of_upperTriangular hbt, Finset.prod_eq_one (fun i _ => (aux_mk_uni f i i).2 rfl)]
  exact isUnit_one

theorem aux_card_U (m : ℕ) : (Finset.univ.filter fun u : Gn g m => IsUniUp (u : Mt g m)).card = g ^ (aux_pairs m).card := by
  have : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  have e : (aux_pairs m → ZMod g) ≃ {u : Gn g m // IsUniUp (u : Mt g m)} :=
    { toFun := fun f => ⟨(aux_mk_unit f).unit, by rw [IsUnit.unit_spec]; exact aux_mk_uni f⟩
      invFun := fun u p => (u.1 : Mt g m) p.1.1 p.1.2
      left_inv := fun f => by
        funext p
        have hp : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
        show (aux_mk_unit f).unit.val p.1.1 p.1.2 = f p
        rw [IsUnit.unit_spec]
        simp only [aux_mk, Matrix.of_apply, dif_pos hp]
      right_inv := fun u => by
        apply Subtype.ext
        apply Units.ext
        show ((aux_mk_unit (g := g) (fun p => (u.1 : Mt g m) p.1.1 p.1.2)).unit).val = (u.1 : Mt g m)
        rw [IsUnit.unit_spec]
        funext i j
        show aux_mk _ i j = _
        simp only [aux_mk, Matrix.of_apply]
        split_ifs with h1 h2
        · rfl
        · exact ((u.2 i j).2 h2).symm
        · exact ((u.2 i j).1 (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_coe]

theorem aux_pairs_succ (m : ℕ) : (aux_pairs (m+1)).card = (aux_pairs m).card + m := by
  have e : aux_pairs (m+1) = (aux_pairs m).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
      Finset.univ.image (fun i : Fin m => (i.castSucc, Fin.last m)) := by
    ext ⟨x, y⟩
    simp only [aux_pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · intro h
      have hx : x ≠ Fin.last m := fun e => by
        rw [e] at h; exact absurd h (not_lt.mpr (Fin.le_last _))
      obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.mpr hx
      induction y using Fin.lastCases with
      | last => exact Or.inr ⟨x', rfl, rfl⟩
      | cast y' => exact Or.inl ⟨x', y', Fin.castSucc_lt_castSucc_iff.mp h, rfl, rfl⟩
    · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact Fin.castSucc_lt_castSucc_iff.mpr h
      · exact Fin.castSucc_lt_last i
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
    Finset.card_univ, Fintype.card_fin]
  · intro a b h
    exact Fin.castSucc_injective _ (Prod.mk.inj h).1
  · intro a b h
    exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Fin.castSucc_injective _ (Prod.mk.inj h).2)
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i, _, h⟩ := Finset.mem_image.mp hq
    exact absurd (Prod.mk.inj h).2.symm (ne_of_lt (Fin.castSucc_lt_last _))
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem _root_.solution (a b n : ℕ) (hn : n = a + b) (p z : Gn g n) (hp : InPar a (p : Mt g n)) :
    (InPar a ((p⁻¹ * z * p : Gn g n) : Mt g n) ↔ InPar a (z : Mt g n)) ∧
    (InPar a (z : Mt g n) →
      toG (tl a ((p⁻¹ * z * p : Gn g n) : Mt g n)) =
        (toG (tl a (p : Mt g n)))⁻¹ * toG (tl a (z : Mt g n)) * toG (tl a (p : Mt g n)) ∧
      toG (br a b ((p⁻¹ * z * p : Gn g n) : Mt g n)) =
        (toG (br a b (p : Mt g n)))⁻¹ * toG (br a b (z : Mt g n)) * toG (br a b (p : Mt g n)))  := by
  subst hn
  have hi := aux_inPar_inv p hp
  have e : ((p⁻¹ * z * p : Gn g (a + b)) : Mt g (a + b))
      = ((p⁻¹ : Gn g (a + b)) : Mt g (a + b)) * (z : Mt g (a + b)) * (p : Mt g (a + b)) := rfl
  have iff1 : InPar a ((p⁻¹ * z * p : Gn g (a + b)) : Mt g (a + b)) ↔ InPar a (z : Mt g (a + b)) := by
    constructor
    · intro h
      have e2 : z = p * (p⁻¹ * z * p) * p⁻¹ := by group
      rw [e2, Units.val_mul, Units.val_mul]
      exact aux_inPar_mul (aux_inPar_mul hp h) hi
    · intro h
      rw [e]
      exact aux_inPar_mul (aux_inPar_mul hi h) hp
  refine ⟨iff1, fun hz => ?_⟩
  have h1 := iff1.mpr hz
  have uc := aux_units _ h1
  have up := aux_units p hp
  have uz := aux_units z hz
  have t : tl a ((p⁻¹ * z * p : Gn g (a + b)) : Mt g (a + b))
      = tl a ((p⁻¹ : Gn g (a + b)) : Mt g (a + b)) * tl a (z : Mt g (a + b)) * tl a (p : Mt g (a + b)) := by
    rw [e, aux_tl_mul hp, aux_tl_mul hz]
  have s : br a b ((p⁻¹ * z * p : Gn g (a + b)) : Mt g (a + b))
      = br a b ((p⁻¹ : Gn g (a + b)) : Mt g (a + b)) * br a b (z : Mt g (a + b)) * br a b (p : Mt g (a + b)) := by
    rw [e, aux_br_mul (aux_inPar_mul hi hz), aux_br_mul hi]
  have inv := aux_toG_inv p hp
  have ui := aux_units p⁻¹ hi
  constructor
  · rw [inv.1]
    apply Units.ext
    rw [aux_toG_val uc.1]
    refine t.trans ?_
    rw [Units.val_mul, Units.val_mul, aux_toG_val ui.1, aux_toG_val uz.1, aux_toG_val up.1]
  · rw [inv.2]
    apply Units.ext
    rw [aux_toG_val uc.2]
    refine s.trans ?_
    rw [Units.val_mul, Units.val_mul, aux_toG_val ui.2, aux_toG_val uz.2, aux_toG_val up.2]

