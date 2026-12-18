-- Prove2me | solution 1 for QNonlinSingle.proposition_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:36:30.80517+00:00
-- url     : https://prove2.me/submissions/32cb56d2-e410-49ac-9e0e-352970f545b3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Theorems.hex_4a.hex_c6.Thm_QNonlinSingle_lemma_S4
import Theorems.hex_8d.hex_04.Thm_QNonlinSingle_lemma_S5
import Theorems.hex_32.hex_b6.Thm_QNonlinSingle_lemma_S3
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace S3Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Σ_i ∏_l A_{π l}(i_{π l}, i_l)`. -/
def pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) : ℂ :=
  ∑ i : Fin m → ι, ∏ l, A (π l) (i (π l)) (i l)

lemma permTrace_eq_pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) :
    permTrace A π = pt A π := by
  unfold permTrace pt
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorProd, permOp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, mul_one]
    rw [← Equiv.prod_comp π]
    simp
  · intro j _ hj; rw [if_neg hj, mul_zero]
  · simp

lemma pt_zero {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (0, σ)) = (A 0).trace * pt (fun j => A j.succ) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [Finset.mul_sum]
  rfl

lemma pt_succ {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (q : Fin m) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (q.succ, σ)) =
      pt (Function.update (fun j => A j.succ) q (A q.succ * A 0)) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fin.cons_zero, Fin.cons_succ]
  set j0 := σ.symm q with hj0
  have hσj0 : σ j0 = q := by rw [hj0, Equiv.apply_symm_apply]
  have hne : ∀ j, j ≠ j0 → σ j ≠ q := by
    intro j hj h; apply hj; rw [hj0, ← h, Equiv.symm_apply_apply]
  have hsw : ∀ j, j ≠ j0 → Equiv.swap 0 q.succ (σ j).succ = (σ j).succ := by
    intro j hj
    apply Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    intro h; exact hne j hj (Fin.succ_injective _ h)
  have hsw0 : Equiv.swap 0 q.succ (σ j0).succ = 0 := by rw [hσj0, Equiv.swap_apply_right]
  have hL : ∀ i0 : ι, ∏ j, A (Equiv.swap 0 q.succ (σ j).succ)
      ((Fin.cons i0 i' : Fin (m + 1) → ι) (Equiv.swap 0 q.succ (σ j).succ)) (i' j) =
      A 0 i0 (i' j0) * ∏ j ∈ Finset.univ.erase j0,
        Function.update (fun j => A j.succ) q (A q.succ * A 0) (σ j) (i' (σ j)) (i' j) := by
    intro i0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hsw0, Fin.cons_zero]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j0 := Finset.ne_of_mem_erase hj
    rw [hsw j hj', Fin.cons_succ, Function.update_of_ne (hne j hj')]
  simp only [hL]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hσj0, Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  ring

lemma pt_fin_zero (A : Fin 0 → Matrix ι ι ℂ) (π : Equiv.Perm (Fin 0)) : pt A π = 1 := by
  unfold pt
  simp


lemma pt_one {m : ℕ} (A : Fin m → Matrix ι ι ℂ) : pt A 1 = ∏ l, (A l).trace := by
  unfold pt
  simp only [Equiv.Perm.coe_one, id_eq, Matrix.trace, Matrix.diag]
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

lemma pt_const_conj {m : ℕ} (ρ : Matrix ι ι ℂ) (g π : Equiv.Perm (Fin m)) :
    pt (fun _ => ρ) (g * π * g⁻¹) = pt (fun _ => ρ) π := by
  unfold pt
  have h1 : ∀ i : Fin m → ι, ∏ l, ρ (i ((g * π * g⁻¹) l)) (i l) =
      ∏ l, ρ ((i ∘ g) (π l)) ((i ∘ g) l) := by
    intro i
    rw [← Equiv.prod_comp g]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    simp [Equiv.Perm.mul_apply]
  simp only [h1]
  let e : (Fin m → ι) ≃ (Fin m → ι) :=
    { toFun := fun i => i ∘ g
      invFun := fun i => i ∘ g.symm
      left_inv := fun i => by funext x; simp
      right_inv := fun i => by funext x; simp }
  exact Equiv.sum_comp e (fun i' => ∏ l, ρ (i' (π l)) (i' l))

lemma cycleRange_succ_eq {k : ℕ} (i : Fin (k + 1)) :
    (Fin.cycleRange i.succ : Equiv.Perm (Fin (k + 2))) =
      Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)).succ, Fin.cycleRange i) := by
  ext j : 1
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_of_lt (Fin.succ_pos i)]
    simp
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    rcases lt_trichotomy j i with h | h | h
    · have hjl : j < Fin.last k := lt_of_lt_of_le h (Fin.le_last i)
      have hv1 : ((j + 1 : Fin (k + 1)) : ℕ) = j + 1 := Fin.val_add_one_of_lt hjl
      have hjl' : j.succ < Fin.last (k + 1) := by
        rw [Fin.lt_def]; simp; omega
      have hv2 : ((j.succ + 1 : Fin (k + 2)) : ℕ) = j + 2 := by
        rw [Fin.val_add_one_of_lt hjl']; simp
      rw [Fin.cycleRange_of_lt (Fin.succ_lt_succ_iff.2 h), Fin.cycleRange_of_lt h]
      have h1 : (j + 1).succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : (j + 1).succ ≠ (0 : Fin (k + 1)).succ := by
        intro h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_succ, Fin.val_zero] at hv
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      ext
      rw [hv2, Fin.val_succ, hv1]
    · subst h
      rw [Fin.cycleRange_self, Fin.cycleRange_self, Equiv.swap_apply_right]
    · rw [Fin.cycleRange_of_gt (Fin.succ_lt_succ_iff.2 h), Fin.cycleRange_of_gt h]
      have h1 : j.succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : j.succ ≠ (0 : Fin (k + 1)).succ := by
        intro h'
        have := Fin.succ_injective _ h'
        rw [this] at h
        exact absurd h (Fin.not_lt_zero i)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

section cyc

variable (ρ : Matrix ι ι ℂ) (hρ1 : ρ.trace = 1)
include hρ1

lemma pt_cycleRange : ∀ (k : ℕ) (i : Fin (k + 1)) (a : ℕ),
    pt (fun l : Fin (k + 1) => if l = 0 then ρ ^ a else ρ) (Fin.cycleRange i) =
      (ρ ^ (a + i)).trace := by
  intro k
  induction k with
  | zero =>
    intro i a
    have hi : i = 0 := by ext; have := i.isLt; simp only [Fin.val_zero]; omega
    subst hi
    rw [Fin.cycleRange_zero, pt_one]
    simp
  | succ k ih =>
    intro i a
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.cycleRange_zero, pt_one, Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero, hρ1]
    · rw [cycleRange_succ_eq, pt_succ]
      have hfun : Function.update (fun j : Fin (k + 1) =>
          (fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) j.succ) 0
          ((fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) (0 : Fin (k + 1)).succ *
            (fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) 0) =
          fun l : Fin (k + 1) => if l = 0 then ρ ^ (a + 1) else ρ := by
        funext j
        by_cases hj : j = 0
        · subst hj
          rw [Function.update_self]
          simp [Fin.succ_ne_zero, pow_succ']
        · rw [Function.update_of_ne hj]
          simp [Fin.succ_ne_zero, hj]
      rw [hfun, ih i' (a + 1)]
      congr 2
      simp only [Fin.val_succ]
      ring

lemma pt_cycle {m : ℕ} (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) :
    pt (fun _ => ρ) σ = (ρ ^ σ.support.card).trace := by
  cases m with
  | zero => exact absurd hσ (by intro h; obtain ⟨x, _⟩ := h; exact Fin.elim0 x)
  | succ k =>
    have h2 := hσ.two_le_card_support
    have hle : σ.support.card ≤ k + 1 := by
      have := Finset.card_le_univ σ.support
      simpa using this
    set i : Fin (k + 1) := ⟨σ.support.card - 1, by omega⟩ with hi
    have hi0 : i ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [hi] at this; omega
    have hct : (Fin.cycleRange i).cycleType = σ.cycleType := by
      rw [Fin.cycleType_cycleRange hi0, hσ.cycleType]
      congr 1
      simp [hi]; omega
    obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 hct.symm)
    rw [← pt_const_conj ρ g σ, hg]
    have hfun : (fun _ : Fin (k + 1) => ρ) = fun l : Fin (k + 1) => if l = 0 then ρ ^ 1 else ρ := by
      funext l; split_ifs <;> simp
    rw [hfun, pt_cycleRange ρ hρ1 k i 1]
    congr 2
    simp [hi]; omega

lemma pt_split {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) (p : Fin m → Prop)
    [DecidablePred p] (hp : ∀ l, p (π l) ↔ p l) :
    pt A π = (∑ x : {l // p l} → ι, ∏ l : {l // p l},
        A (π l) (x ⟨π l, (hp l).2 l.2⟩) (x l)) *
      (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        A (π l) (y ⟨π l, fun h => l.2 ((hp l).1 h)⟩) (y l)) := by
  unfold pt
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p (fun _ => ι)).symm, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos ((hp l).2 l.2), dif_pos l.2]
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg (fun h => l.2 ((hp l).1 h)),
      dif_neg l.2]

lemma sum_prod_diag {S : Type} [Fintype S] [DecidableEq S] :
    ∑ y : S → ι, ∏ l : S, ρ (y l) (y l) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : S) (a : ι) => ρ a a)]
  rw [Finset.prod_const, show ∑ a, ρ a a = 1 from hρ1, one_pow]

lemma pt_disjoint {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (h : σ.Disjoint τ) :
    pt (fun _ => ρ) (σ * τ) = pt (fun _ => ρ) σ * pt (fun _ => ρ) τ := by
  classical
  let p : Fin m → Prop := fun l => σ l ≠ l
  have hσp : ∀ l, p (σ l) ↔ p l := by
    intro l; simp only [p, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have hτfix : ∀ l, p l → τ l = l := fun l hl => (h l).resolve_left hl
  have hστ' : ∀ l, ¬ p l → σ (τ l) = τ l := by
    intro l hl
    simp only [p, ne_eq, not_not] at hl
    rcases h (τ l) with h1 | h1
    · exact h1
    · have : τ l = l := τ.injective h1
      rw [this, hl]
  have hτp : ∀ l, p (τ l) ↔ p l := by
    intro l
    by_cases hl : p l
    · rw [hτfix l hl]
    · have := hστ' l hl
      simp only [p, ne_eq, not_not] at hl ⊢
      constructor
      · intro h'; exact absurd this h'
      · intro h'; exact absurd hl h'
  have hστp : ∀ l, p ((σ * τ) l) ↔ p l := by
    intro l
    rw [Equiv.Perm.mul_apply]
    by_cases hl : p l
    · rw [hτfix l hl]; exact hσp l
    · rw [hστ' l hl]; exact hτp l
  rw [pt_split ρ hρ1 (fun _ => ρ) (σ * τ) p hστp, pt_split ρ hρ1 (fun _ => ρ) σ p hσp,
    pt_split ρ hρ1 (fun _ => ρ) τ p hτp]
  have e1 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
      (fun _ => ρ) ((σ * τ) l) (x ⟨(σ * τ) l, (hστp l).2 l.2⟩) (x l)) =
      ∑ x : {l // p l} → ι, ∏ l : {l // p l}, (fun _ => ρ) (σ l) (x ⟨σ l, (hσp l).2 l.2⟩) (x l) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨(σ * τ) l, (hστp l).2 l.2⟩ : {l // p l}) = ⟨σ l, (hσp l).2 l.2⟩ := by
      apply Subtype.ext; simp only [Equiv.Perm.mul_apply, hτfix l l.2]
    rw [this]
  have e2 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
      (fun _ => ρ) ((σ * τ) l) (y ⟨(σ * τ) l, fun h => l.2 ((hστp l).1 h)⟩) (y l)) =
      ∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        (fun _ => ρ) (τ l) (y ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩) (y l) := by
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨(σ * τ) l, fun h => l.2 ((hστp l).1 h)⟩ : {l // ¬ p l}) =
        ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩ := by
      apply Subtype.ext; simp only [Equiv.Perm.mul_apply, hστ' l l.2]
    rw [this]
  have e3 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
      (fun _ => ρ) (σ l) (y ⟨σ l, fun h => l.2 ((hσp l).1 h)⟩) (y l)) = 1 := by
    rw [← sum_prod_diag ρ hρ1 (S := {l // ¬ p l})]
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨σ l, fun h => l.2 ((hσp l).1 h)⟩ : {l // ¬ p l}) = l := by
      apply Subtype.ext
      have := l.2
      simp only [p, ne_eq, not_not] at this
      exact this
    rw [this]
  have e4 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
      (fun _ => ρ) (τ l) (x ⟨τ l, (hτp l).2 l.2⟩) (x l)) = 1 := by
    rw [← sum_prod_diag ρ hρ1 (S := {l // p l})]
    refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨τ l, (hτp l).2 l.2⟩ : {l // p l}) = l := Subtype.ext (hτfix l l.2)
    rw [this]
  rw [e1, e2, e3, e4, mul_one, one_mul]

theorem pt_eq_cycleType {m : ℕ} (π : Equiv.Perm (Fin m)) :
    pt (fun _ => ρ) π = (π.cycleType.map (fun j => (ρ ^ j).trace)).prod := by
  induction π using Equiv.Perm.cycle_induction_on with
  | base_one => rw [pt_one, Equiv.Perm.cycleType_one]; simp [hρ1]
  | base_cycles σ hσ => rw [pt_cycle ρ hρ1 σ hσ, hσ.cycleType]; simp
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [pt_disjoint ρ hρ1 σ τ hd, hσ, hτ, hd.cycleType_mul, Multiset.map_add, Multiset.prod_add]

end cyc

lemma trace_pow_real (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) (j : ℕ) :
    (ρ ^ j).trace = (((ρ ^ j).trace.re : ℝ) : ℂ) := by
  have h := hH.pow j
  have h2 : star (ρ ^ j).trace = (ρ ^ j).trace := by rw [← Matrix.trace_conjTranspose, h.eq]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma zeta_eq (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    zeta ρ k = ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin k), cycWeight (moment ρ) π := by
  unfold zeta
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hterm : ∀ π : Equiv.Perm (Fin k), permTrace (fun _ => ρ) π = ((cycWeight (moment ρ) π : ℝ) : ℂ) := by
    intro π
    rw [permTrace_eq_pt, pt_eq_cycleType ρ hρ.2]
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    rw [show (((Multiset.map (moment ρ) π.cycleType).prod : ℝ) : ℂ) =
        Complex.ofRealHom (Multiset.map (moment ρ) π.cycleType).prod from rfl, map_multiset_prod,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro j _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    exact trace_pow_real ρ hρ.1.1 j
  simp only [hterm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]


lemma conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : (U * diagonal v * star U) ^ c = U * diagonal (fun i => v i ^ c) * star U := by
  induction c with
  | zero =>
    simp only [pow_zero]
    rw [show (diagonal fun _ : ι => (1 : ℂ)) = 1 from diagonal_one, Matrix.mul_one, hU']
  | succ c ih =>
    rw [pow_succ, ih]
    have : U * diagonal (fun i => v i ^ c) * star U * (U * diagonal v * star U) =
        U * (diagonal (fun i => v i ^ c) * (star U * U) * diagonal v) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

lemma tr_conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : ((U * diagonal v * star U) ^ c).trace = ∑ i, v i ^ c := by
  rw [conj_pow U hU hU', Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]


lemma moment_abs_le (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (e : ℕ) (he : 1 ≤ e) :
    |moment ρ e| ≤ 1 := by
  have hH := hρ.1.1
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : ρ = U * diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hρ.1.eigenvalues_nonneg i
  have hlsum : ∑ i, lam i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hl1 : ∀ i, lam i ≤ 1 := fun i => by
    rw [← hlsum]; exact Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)
  clear_value U lam
  subst hspec
  unfold moment
  rw [tr_conj_pow U hU1 hU2]
  have : ∑ i, ((lam i : ℂ)) ^ e = ((∑ i, lam i ^ e : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re, abs_of_nonneg (Finset.sum_nonneg (fun i _ => pow_nonneg (hl0 i) _)),
    ← hlsum]
  exact Finset.sum_le_sum (fun i _ => pow_le_of_le_one (hl0 i) (hl1 i) (by omega))

end S3Aux

namespace TS1Aux

instance compact_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hC : IsClosed ((Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
    have : ((Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) = {A | star A * A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const
  refine hK.of_isClosed_subset hC ?_
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

instance secondCountable_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

open scoped Matrix.Norms.L2Operator in
lemma integral_tensorMoment_entry {d : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (t : ℕ)
    (p q : MIdx d t) :
    ∫ V, tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ) p q ∂ν = momentOp ν t p q := by
  have hcont : Continuous (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) := by
    unfold tensorMoment
    refine continuous_matrix fun p q => ?_
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : Integrable (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Matrix (MIdx d t) (MIdx d t) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
  have := ContinuousLinearMap.integral_comp_comm L hint
  simpa [L, momentOp] using this

lemma bornProb_nonneg {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d)
    (x : Fin d) : 0 ≤ bornProb ρ V x := by
  unfold bornProb
  have hpsd : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]; exact hρ.1.mul_mul_conjTranspose_same _
  have := hpsd.diag_nonneg (i := x)
  exact (Complex.le_def.mp this).1

lemma sum_bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d) :
    ∑ x, bornProb ρ V x = 1 := by
  unfold bornProb
  rw [← Complex.re_sum]
  have hVV : star (V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have : ∑ x, ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
      ρ.trace := by
    change Matrix.trace _ = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [this, hρ.2]; simp

lemma continuous_bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (x : Fin d) :
    Continuous (fun V : U d => bornProb ρ V x) := by
  unfold bornProb
  exact Complex.continuous_re.comp
    (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.star).matrix_elem _ _)

lemma expect_setting_snd {d NM : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : (Fin NM → Fin d) → ℝ) :
    expect (cbneSetting ν ρ NM) (fun x => f x.2) =
      ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f b ∂ν := by
  have hcontP : ∀ b : Fin NM → Fin d, Continuous (fun V : U d => ∏ i, bornProb ρ V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => continuous_bornProb ρ (b i)
  have hintP : ∀ b : Fin NM → Fin d, Integrable (fun V : U d => ∏ i, bornProb ρ V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → Fin d) (V : U d), 0 ≤ ∏ i, bornProb ρ V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ V (b i)
  haveI : ∀ b : Fin NM → Fin d,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, bornProb ρ V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U d × (Fin NM → Fin d) => f x.2) :=
    (measurable_of_finite f).comp measurable_snd
  unfold expect cbneSetting settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => (hintP b).mul_const _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U d => (V, b)) from
      measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable]
    dsimp only
    rw [integral_const, integral_mul_const, smul_eq_mul]
    congr 1
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hintP b) (Filter.Eventually.of_forall (hnn b)),
      ENNReal.toReal_ofReal (integral_nonneg (hnn b))]
  · intro b _
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ c, |f c|)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun c => |f c|) (fun c _ => abs_nonneg _) (Finset.mem_univ x.2)


end TS1Aux
namespace TS1Aux

lemma tensorMoment_snoc_sum {d m : ℕ} (V : U d) (x0 : Fin d) (p q : MIdx d m) :
    tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) p q =
      ∑ j : Fin d, tensorMoment (m + 1) (V : Matrix (Fin d) (Fin d) ℂ)
        (Fin.snoc p.1 x0, Fin.snoc p.2 x0) (Fin.snoc q.1 j, Fin.snoc q.2 j) := by
  have hrow : ∑ j : Fin d, (V : Matrix (Fin d) (Fin d) ℂ) x0 j *
      star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp V.2
    have := congrFun (congrFun h x0) x0
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  unfold tensorMoment
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have : ∀ j : Fin d, (∏ a : Fin m, (V : Matrix (Fin d) (Fin d) ℂ) (p.1 a) (q.1 a)) *
        (V : Matrix (Fin d) (Fin d) ℂ) x0 j *
      ((∏ b : Fin m, star ((V : Matrix (Fin d) (Fin d) ℂ) (p.2 b) (q.2 b))) *
        star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j)) =
      ((∏ a : Fin m, (V : Matrix (Fin d) (Fin d) ℂ) (p.1 a) (q.1 a)) *
        (∏ b : Fin m, star ((V : Matrix (Fin d) (Fin d) ℂ) (p.2 b) (q.2 b)))) *
        ((V : Matrix (Fin d) (Fin d) ℂ) x0 j * star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j)) := by
    intro j; ring
  simp_rw [this]
  rw [← Finset.mul_sum, hrow, mul_one]

lemma continuous_tensorMoment_entry {d m : ℕ} (p q : MIdx d m) :
    Continuous (fun V : U d => tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) p q) := by
  unfold tensorMoment
  refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
    (continuous_finset_prod _ fun b _ => ?_)
  · exact continuous_subtype_val.matrix_elem _ _
  · exact (continuous_subtype_val.matrix_elem _ _).star

lemma design_succ {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ] (m : ℕ)
    (h : IsExactDesign μ ν (m + 1)) : IsExactDesign μ ν m := by
  refine ⟨h.1, ?_⟩
  haveI := h.1
  set x0 : Fin d := ⟨0, hd⟩
  funext p q
  rw [← integral_tensorMoment_entry ν m p q, ← integral_tensorMoment_entry μ m p q]
  simp_rw [tensorMoment_snoc_sum _ x0 p q]
  rw [integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_tensorMoment_entry, integral_tensorMoment_entry, h.2]

lemma design_le {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ] (k m : ℕ)
    (hkm : k ≤ m) (h : IsExactDesign μ ν m) : IsExactDesign μ ν k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih (by omega) (design_succ hd μ ν m h)
    · have : k = m + 1 := by omega
      subst this; exact h

/-- Marginal law of the outcomes of one setting. -/
noncomputable def qw {d NM : ℕ} (ν : Measure (U d)) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (b : Fin NM → Fin d) : ℝ :=
  ∫ V, ∏ i, bornProb ρ V (b i) ∂ν

lemma qw_nonneg {d NM : ℕ} (ν : Measure (U d)) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (b : Fin NM → Fin d) : 0 ≤ qw ν ρ b :=
  integral_nonneg fun V => Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ V (b i)

lemma sum_qw {d NM : ℕ} (ν : Measure (U d)) [IsProbabilityMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) :
    ∑ b : Fin NM → Fin d, qw ν ρ b = 1 := by
  unfold qw
  rw [← integral_finset_sum _ (fun b _ => (continuous_finset_prod _ fun i _ =>
    continuous_bornProb ρ (b i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have : ∀ V : U d, ∑ b : Fin NM → Fin d, ∏ i, bornProb ρ V (b i) = 1 := by
    intro V
    rw [← Fintype.prod_sum (fun (_ : Fin NM) (y : Fin d) => bornProb ρ V y), sum_bornProb ρ hρ V]
    simp
  simp_rw [this]
  simp

lemma expect_snd_eq {d NM : ℕ} (ν : Measure (U d)) [IsProbabilityMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : (Fin NM → Fin d) → ℝ) :
    expect (cbneSetting ν ρ NM) (fun x => f x.2) = ∑ b, qw ν ρ b * f b := by
  rw [expect_setting_snd ν ρ hρ f]
  rw [integral_finset_sum _ (fun b _ => ((continuous_finset_prod _ fun i _ =>
    continuous_bornProb ρ (b i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_mul_const]
  rfl

lemma var_snd_eq {d NM : ℕ} (ν : Measure (U d)) [IsProbabilityMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : (Fin NM → Fin d) → ℝ) :
    var (cbneSetting ν ρ NM) (fun x => f x.2) =
      ∑ b, qw ν ρ b * (f b - expect (cbneSetting ν ρ NM) (fun x => f x.2)) ^ 2 := by
  unfold var
  exact expect_snd_eq ν ρ hρ (fun b => (f b - expect (cbneSetting ν ρ NM) (fun x => f x.2)) ^ 2)

open Classical in
lemma cbneLaw_snd {d NU NM : ℕ} (ν : Measure (U d)) [IsProbabilityMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (B : Set (Fin NU → Fin NM → Fin d)) :
    cbneLaw ν ρ NU NM {ω | ω.2 ∈ B} =
      ∑ bs : Fin NU → Fin NM → Fin d,
        (if bs ∈ B then ENNReal.ofReal (∏ s, qw ν ρ (bs s)) else 0) := by
  classical
  unfold cbneLaw experimentLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun bs _ => ?_)
  have hB : MeasurableSet {ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d) | ω.2 ∈ B} :=
    measurable_snd (Set.toFinite B).measurableSet
  rw [Measure.map_apply (show Measurable (fun Vs : Fin NU → U d => (Vs, bs)) from
    measurable_id.prodMk measurable_const) hB]
  by_cases h : bs ∈ B
  · have hpre : (fun Vs : Fin NU → U d => (Vs, bs)) ⁻¹'
        {ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d) | ω.2 ∈ B} = Set.univ := by
      ext Vs; simp [h]
    rw [hpre, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, if_pos h]
    have hcont : Continuous (fun Vs : Fin NU → U d => ∏ s, ∏ i, bornProb ρ (Vs s) (bs s i)) :=
      continuous_finset_prod _ fun s _ => continuous_finset_prod _ fun i _ =>
        (continuous_bornProb ρ (bs s i)).comp (continuous_apply s)
    have hint : Integrable (fun Vs : Fin NU → U d => ∏ s, ∏ i, bornProb ρ (Vs s) (bs s i))
        (Measure.pi fun _ : Fin NU => ν) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin NU => ν]
        (fun Vs : Fin NU → U d => ∏ s, ∏ i, bornProb ρ (Vs s) (bs s i)) :=
      Filter.Eventually.of_forall fun Vs => Finset.prod_nonneg fun s _ =>
        Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ (Vs s) (bs s i)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    exact integral_fintype_prod_eq_prod (fun s (V : U d) => ∏ i, bornProb ρ V (bs s i))
  · have hpre : (fun Vs : Fin NU → U d => (Vs, bs)) ⁻¹'
        {ω : (Fin NU → U d) × (Fin NU → Fin NM → Fin d) | ω.2 ∈ B} = ∅ := by
      ext Vs; simp [h]
    rw [hpre, measure_empty, if_neg h]

end TS1Aux
namespace TS1Aux

lemma momentOp_snoc {d m : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (x0 : Fin d)
    (p q : MIdx d m) :
    momentOp ν m p q = ∑ j : Fin d, momentOp ν (m + 1)
      (Fin.snoc p.1 x0, Fin.snoc p.2 x0) (Fin.snoc q.1 j, Fin.snoc q.2 j) := by
  rw [← integral_tensorMoment_entry ν m p q]
  simp_rw [tensorMoment_snoc_sum _ x0 p q]
  rw [integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_tensorMoment_entry]

/-- Index map used to contract one tensor factor of the Choi matrix. -/
def snocIdx {d m : ℕ} (x0 j : Fin d) :
    (Fin m → Fin d) × (Fin m → Fin d) → (Fin (m + 1) → Fin d) × (Fin (m + 1) → Fin d) :=
  fun y => (Fin.snoc y.1 j, Fin.snoc y.2 x0)

lemma choiTwirl_snoc {d m : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (x0 : Fin d) :
    choiTwirl ν m = ∑ j : Fin d, (choiTwirl ν (m + 1)).submatrix (snocIdx x0 j) (snocIdx x0 j) := by
  funext y z
  rw [Matrix.sum_apply]
  simp only [choiTwirl, Matrix.submatrix_apply, snocIdx]
  rw [momentOp_snoc ν x0]

lemma psd_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → Matrix ι ι ℂ)
    (hA : ∀ j, (A j).PosSemidef) : (∑ j, A j).PosSemidef := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hA a).add ih

lemma approx_design_succ {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ]
    (m : ℕ) (mu : ℝ) (h : IsApproxDesign μ ν (m + 1) mu) : IsApproxDesign μ ν m mu := by
  haveI := h.1
  set x0 : Fin d := ⟨0, hd⟩
  refine ⟨h.1, ?_, ?_⟩
  · have heq : choiTwirl ν m - ((1 - mu : ℝ) : ℂ) • choiTwirl μ m =
        ∑ j : Fin d, (choiTwirl ν (m + 1) - ((1 - mu : ℝ) : ℂ) • choiTwirl μ (m + 1)).submatrix
          (snocIdx x0 j) (snocIdx x0 j) := by
      rw [choiTwirl_snoc ν x0, choiTwirl_snoc μ x0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [heq]
    exact psd_sum _ (fun j => h.2.1.submatrix _)
  · have heq : ((1 + mu : ℝ) : ℂ) • choiTwirl μ m - choiTwirl ν m =
        ∑ j : Fin d, (((1 + mu : ℝ) : ℂ) • choiTwirl μ (m + 1) - choiTwirl ν (m + 1)).submatrix
          (snocIdx x0 j) (snocIdx x0 j) := by
      rw [choiTwirl_snoc ν x0, choiTwirl_snoc μ x0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [heq]
    exact psd_sum _ (fun j => h.2.2.submatrix _)

lemma approx_design_le {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ]
    (k m : ℕ) (mu : ℝ) (hkm : k ≤ m) (h : IsApproxDesign μ ν m mu) : IsApproxDesign μ ν k mu := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih (by omega) (approx_design_succ hd μ ν m mu h)
    · have : k = m + 1 := by omega
      subst this; exact h

lemma abs_prod_moment_le {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (s : Multiset ℕ) (hs : ∀ c ∈ s, 1 ≤ c) : |(s.map (moment ρ)).prod| ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    have h1 : |moment ρ a| ≤ 1 :=
      S3Aux.moment_abs_le ρ hρ a (hs a (Multiset.mem_cons_self a s))
    have h2 : |(s.map (moment ρ)).prod| ≤ 1 :=
      ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
    calc |moment ρ a| * |(s.map (moment ρ)).prod| ≤ 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma zeta_abs_le_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    |zeta ρ k| ≤ 1 := by
  rw [S3Aux.zeta_eq ρ hρ k]
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hcw : ∀ π : Equiv.Perm (Fin k), |cycWeight (moment ρ) π| ≤ 1 := by
    intro π
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    exact abs_prod_moment_le ρ hρ _ (fun c hc => le_trans (by norm_num)
      (Equiv.Perm.two_le_of_mem_cycleType hc))
  have hfac : (0 : ℝ) < k.factorial := by positivity
  rw [abs_mul, abs_inv, abs_of_pos hfac]
  rw [inv_mul_le_iff₀ hfac, mul_one]
  calc |∑ π : Equiv.Perm (Fin k), cycWeight (moment ρ) π|
      ≤ ∑ π : Equiv.Perm (Fin k), |cycWeight (moment ρ) π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ π : Equiv.Perm (Fin k), (1 : ℝ) := Finset.sum_le_sum (fun π _ => hcw π)
    _ = k.factorial := by simp [Fintype.card_perm]

end TS1Aux
namespace TS1Aux

lemma second_moment {X : Type} [Fintype X] {NU : ℕ} (q g : X → ℝ) (hq1 : ∑ b, q b = 1)
    (hg0 : ∑ b, q b * g b = 0) :
    ∑ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2 = NU * ∑ b, q b * g b ^ 2 := by
  classical
  have key : ∀ s s' : Fin NU, ∑ bs : Fin NU → X, (∏ r, q (bs r)) * (g (bs s) * g (bs s')) =
      if s = s' then ∑ b, q b * g b ^ 2 else 0 := by
    intro s s'
    have h1 : ∀ bs : Fin NU → X, (∏ r, q (bs r)) * (g (bs s) * g (bs s')) =
        ∏ r, (q (bs r) * ((if r = s then g (bs r) else 1) * (if r = s' then g (bs r) else 1))) := by
      intro bs
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ s (fun r => g (bs r)),
        Finset.prod_ite_eq' Finset.univ s' (fun r => g (bs r))]
      simp
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun r b => q b * ((if r = s then g b else 1) * (if r = s' then g b else 1)))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    have hrest : ∀ r ∈ Finset.univ.erase s,
        ∑ b, q b * ((if r = s then g b else 1) * (if r = s' then g b else 1)) =
          if r = s' then 0 else 1 := by
      intro r hr
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      by_cases hrs' : r = s'
      · subst hrs'
        simp [hrs, hg0]
      · simp [hrs, hrs', hq1]
    rw [Finset.prod_congr rfl hrest]
    by_cases hss : s = s'
    · subst hss
      have hrest' : ∏ r ∈ Finset.univ.erase s, (if r = s then (0:ℝ) else 1) = 1 :=
        Finset.prod_eq_one (fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)])
      rw [hrest', mul_one, if_pos rfl]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp [sq]
    · rw [if_neg hss]
      have h0 : ∑ b, q b * ((if s = s then g b else 1) * (if s = s' then g b else 1)) = 0 := by
        simp [hss, hg0]
      rw [h0, zero_mul]
  have hexp : ∀ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2 =
      ∑ s, ∑ s', (∏ r, q (bs r)) * (g (bs s) * g (bs s')) := by
    intro bs
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
  calc ∑ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2
      = ∑ bs : Fin NU → X, ∑ s, ∑ s', (∏ r, q (bs r)) * (g (bs s) * g (bs s')) :=
        Finset.sum_congr rfl (fun bs _ => hexp bs)
    _ = ∑ s : Fin NU, ∑ s' : Fin NU, ∑ bs : Fin NU → X,
          (∏ r, q (bs r)) * (g (bs s) * g (bs s')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ s : Fin NU, ∑ s' : Fin NU, (if s = s' then ∑ b, q b * g b ^ 2 else 0) := by
        simp_rw [key]
    _ = NU * ∑ b, q b * g b ^ 2 := by
        simp [Finset.sum_ite_eq]

lemma chebyshev_discrete {X : Type} [Fintype X] {NU : ℕ} (hNU : 0 < NU) (q f : X → ℝ)
    (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (m : ℝ) (hm : ∑ b, q b * f b = m) (η : ℝ)
    (hη : 0 < η) :
    ∑ bs : Fin NU → X, (if η < |(NU : ℝ)⁻¹ * ∑ s, f (bs s) - m| then ∏ s, q (bs s) else 0) ≤
      (∑ b, q b * (f b - m) ^ 2) / (NU * η ^ 2) := by
  classical
  have hg0 : ∑ b, q b * (f b - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_mul, hq1, one_mul, sub_self]
  have h2 := second_moment (NU := NU) q (fun b => f b - m) hq1 hg0
  have hNUr : (0:ℝ) < NU := by exact_mod_cast hNU
  have hpt : ∀ bs : Fin NU → X,
      (if η < |(NU : ℝ)⁻¹ * ∑ s, f (bs s) - m| then ∏ s, q (bs s) else 0) ≤
        (∏ s, q (bs s)) * (∑ s, (f (bs s) - m)) ^ 2 / ((NU : ℝ) ^ 2 * η ^ 2) := by
    intro bs
    have hw : 0 ≤ ∏ s, q (bs s) := Finset.prod_nonneg fun s _ => hq0 _
    split_ifs with h
    · have heq : (NU : ℝ)⁻¹ * ∑ s, f (bs s) - m = (NU : ℝ)⁻¹ * ∑ s, (f (bs s) - m) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [heq, abs_mul, abs_inv, abs_of_pos hNUr] at h
      have h3 : η * NU < |∑ s, (f (bs s) - m)| := by
        have := mul_lt_mul_of_pos_left h hNUr
        rw [← mul_assoc, mul_inv_cancel₀ hNUr.ne', one_mul] at this
        linarith
      have h4 : (η * NU) ^ 2 ≤ (∑ s, (f (bs s) - m)) ^ 2 := by
        rw [← sq_abs (∑ s, (f (bs s) - m))]
        exact pow_le_pow_left₀ (by positivity) h3.le 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hw, h4]
    · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (by positivity)
  calc _ ≤ ∑ bs : Fin NU → X,
        (∏ s, q (bs s)) * (∑ s, (f (bs s) - m)) ^ 2 / ((NU : ℝ) ^ 2 * η ^ 2) :=
        Finset.sum_le_sum (fun bs _ => hpt bs)
    _ = (NU * ∑ b, q b * (f b - m) ^ 2) / ((NU : ℝ) ^ 2 * η ^ 2) := by
        rw [← Finset.sum_div, h2]
    _ = _ := by field_simp

lemma union_bound {Y : Type} [Fintype Y] (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (K : Finset ℕ)
    (bad : ℕ → Y → Prop) [∀ k y, Decidable (bad k y)] [∀ y, Decidable (∃ k ∈ K, bad k y)] :
    ∑ y, (if ∃ k ∈ K, bad k y then w y else 0) ≤ ∑ k ∈ K, ∑ y, (if bad k y then w y else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun y _ => ?_)
  split_ifs with h
  · obtain ⟨k, hk, hb⟩ := h
    calc w y = (if bad k y then w y else 0) := by rw [if_pos hb]
      _ ≤ ∑ k' ∈ K, (if bad k' y then w y else 0) :=
        Finset.single_le_sum (f := fun k' => if bad k' y then w y else 0)
          (fun k' _ => by split_ifs; exact hw y; exact le_refl 0) hk
  · exact Finset.sum_nonneg (fun k _ => by split_ifs; exact hw y; exact le_refl 0)

end TS1Aux
namespace TS1Aux

lemma rpow_identity (t : ℕ) (D ε : ℝ) (hD : 0 < D) (hε0 : 0 < ε) :
    D ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ)) = D * (D * ε ^ 2) ^ (-(1 / (t : ℝ))) := by
  have hε2 : (ε ^ 2 : ℝ) = ε ^ (2 : ℝ) := by norm_cast
  rw [Real.mul_rpow hD.le (by positivity), hε2, ← Real.rpow_mul hε0.le,
    Real.rpow_sub hD, Real.rpow_one, Real.rpow_neg hD.le]
  rw [show (2:ℝ) * -(1 / (t:ℝ)) = -(2 / t) by ring, Real.rpow_neg hε0.le]
  field_simp

lemma param_bound (t k : ℕ) (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hkt : k ≤ t) (D ε K c₁ c₂ : ℝ)
    (NU NM : ℕ) (hD : 1 ≤ D) (hε0 : 0 < ε) (hK : 0 < K) (hc₁ : K ≤ c₁) (hc₂ : K ≤ c₂)
    (hc₂1 : 1 ≤ c₂) (hNU1 : 1 ≤ (NU : ℝ)) (hNUc : c₁ / (D * ε ^ 2) ≤ NU)
    (hNM : c₂ * min (D ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ))) D ≤ NM) :
    K * max (1 / D) (D ^ (k - 1) / (NM : ℝ) ^ k) ≤ NU * ε ^ 2 := by
  have hDpos : 0 < D := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have htpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [rpow_identity t D ε hDpos hε0] at hNM
  set u := D * ε ^ 2 with hu
  have hupos : 0 < u := by positivity
  have ha : K * (1 / D) ≤ NU * ε ^ 2 := by
    have h1 : K / (D * ε ^ 2) ≤ NU :=
      le_trans (div_le_div_of_nonneg_right hc₁ (by positivity)) hNUc
    rw [div_le_iff₀ (by positivity)] at h1
    calc K * (1 / D) = K / D := by ring
      _ ≤ NU * ε ^ 2 := by rw [div_le_iff₀ hDpos]; nlinarith [h1]
  rw [mul_max_of_nonneg _ _ hK.le]
  refine max_le ha ?_
  set m := min (u ^ (-(1 / (t : ℝ)))) 1 with hm
  have hmin : min (D * u ^ (-(1 / (t : ℝ)))) D = D * m := by
    rw [hm, mul_min_of_nonneg _ _ hDpos.le, mul_one]
  rw [hmin] at hNM
  have hmpos : 0 < m := lt_min (Real.rpow_pos_of_pos hupos _) one_pos
  have hNMpos : 0 < (NM : ℝ) := lt_of_lt_of_le (by positivity) hNM
  have hpow : c₂ * (D ^ k * m ^ k) ≤ (NM : ℝ) ^ k := by
    have h1 : (c₂ * D * m) ^ k ≤ (NM : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [hNM]) k
    have h2 : c₂ ≤ c₂ ^ k := le_self_pow₀ hc₂1 (by omega)
    calc c₂ * (D ^ k * m ^ k) ≤ c₂ ^ k * (D ^ k * m ^ k) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (c₂ * D * m) ^ k := by ring
      _ ≤ _ := h1
  have hb1 : D ^ (k - 1) / (NM : ℝ) ^ k ≤ 1 / (c₂ * D * m ^ k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hDk : D ^ k = D ^ (k - 1) * D := by
      rw [← pow_succ]; congr 1; omega
    calc D ^ (k - 1) * (c₂ * D * m ^ k) = c₂ * (D ^ k * m ^ k) := by rw [hDk]; ring
      _ ≤ (NM : ℝ) ^ k := hpow
      _ = 1 * (NM : ℝ) ^ k := by ring
  calc K * (D ^ (k - 1) / (NM : ℝ) ^ k) ≤ K * (1 / (c₂ * D * m ^ k)) :=
        mul_le_mul_of_nonneg_left hb1 hK.le
    _ ≤ NU * ε ^ 2 := by
      rcases le_total u 1 with hu1 | hu1
      · have hm1 : m = 1 := by
          rw [hm]; apply min_eq_right
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hupos hu1
            (by have : 0 < 1 / (t : ℝ) := by positivity
                linarith)
        rw [hm1, one_pow, mul_one]
        calc K * (1 / (c₂ * D)) ≤ K * (1 / D) := by
              apply mul_le_mul_of_nonneg_left _ hK.le
              apply one_div_le_one_div_of_le hDpos; nlinarith
          _ ≤ _ := ha
      · have hm1 : m = u ^ (-(1 / (t : ℝ))) := by
          rw [hm]; apply min_eq_left
          exact Real.rpow_le_one_of_one_le_of_nonpos hu1
            (by have : 0 < 1 / (t : ℝ) := by positivity
                linarith)
        have hmk : m ^ k = u ^ (-((k : ℝ) / t)) := by
          rw [hm1, ← Real.rpow_natCast, ← Real.rpow_mul hupos.le]
          congr 1; field_simp
        have hukt : u ^ ((k : ℝ) / t) ≤ u := by
          calc u ^ ((k : ℝ) / t) ≤ u ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hu1
                  (by rw [div_le_one htpos]; exact_mod_cast hkt)
            _ = u := Real.rpow_one u
        rw [hmk]
        have hinv : 1 / (c₂ * D * u ^ (-((k : ℝ) / t))) = u ^ ((k : ℝ) / t) / (c₂ * D) := by
          rw [Real.rpow_neg hupos.le]; field_simp
        rw [hinv]
        have hKc : K / c₂ ≤ 1 := by rw [div_le_one (by linarith)]; exact hc₂
        calc K * (u ^ ((k : ℝ) / t) / (c₂ * D)) = (K / c₂) * (u ^ ((k : ℝ) / t) / D) := by
              field_simp
          _ ≤ 1 * (u / D) := by
              apply mul_le_mul hKc (div_le_div_of_nonneg_right hukt hDpos.le)
                (by positivity) zero_le_one
          _ = ε ^ 2 := by rw [hu]; field_simp
          _ ≤ NU * ε ^ 2 := by nlinarith

end TS1Aux
namespace TS1Aux

lemma arith1 (NU ε δ M η : ℝ) (hη : η = ε / M) :
    (NU * ε ^ 2) * δ / (8 * M ^ 2) = δ * (NU * η ^ 2) / 8 := by
  subst hη; ring

lemma arith2 (δ ε t M : ℝ) (ht : t ≠ 0) (hM : M ≠ 0) :
    3 * (δ / (48 * t * M ^ 3) * ε ^ 2) * t = δ * ε ^ 2 / (16 * M ^ 3) := by
  field_simp; ring

lemma arith3 (K Cmax M t δ mx : ℝ) (hK : K = 8 * Cmax * M ^ 2 * t / δ) (hδ : δ ≠ 0)
    (hM : M ≠ 0) : (Cmax * mx) * t = (K * mx) * δ / (8 * M ^ 2) := by
  subst hK; field_simp

lemma arith4 (δ NU ε M : ℝ) :
    δ * (NU * ε ^ 2) / (8 * M ^ 2) = δ * (NU * (ε ^ 2 / M ^ 2)) / 8 := by
  ring

end TS1Aux

theorem solution (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ε : ℝ) (μH ν : Measure (U (2 ^ n))) [IsProbabilityMeasure ν]
        (NU NM : ℕ),
        IsDensity ρ → 0 < ε → ε < 1 → IsHaarProb μH →
        IsApproxDesign μH ν (2 * t) (c₃ * ε ^ 2) →
        NU = ⌈max 1 (c₁ / ((2 ^ n : ℝ) * ε ^ 2))⌉₊ →
        c₂ * min ((2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ))) (2 ^ n : ℝ) ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
          cbneLaw ν ρ NU NM {ω | ∀ k ∈ Finset.Icc 2 t, |pHat ω k - moment ρ k| ≤ ε} := by
  obtain ⟨C3, hC3, hS3⟩ := QNonlinSingle.lemma_S3 t ht
  choose! C5 hC5pos hC5 using (fun k (hk : 2 ≤ k) => QNonlinSingle.lemma_S5 k hk)
  set Cmax : ℝ := ∑ k ∈ Finset.Icc 2 t, C5 k with hCmax
  have hCmax_ge : ∀ k ∈ Finset.Icc 2 t, C5 k ≤ Cmax := fun k hk =>
    Finset.single_le_sum (f := C5) (fun j hj => (hC5pos j (Finset.mem_Icc.mp hj).1).le) hk
  have hCmax_pos : 0 < Cmax :=
    lt_of_lt_of_le (hC5pos 2 le_rfl) (hCmax_ge 2 (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))
  set M : ℝ := max 1 C3 with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have htpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  set K : ℝ := 8 * Cmax * M ^ 2 * t / δ with hK
  have hKpos : 0 < K := by positivity
  set c₃ : ℝ := δ / (48 * t * M ^ 3) with hc₃
  have hc₃pos : 0 < c₃ := by positivity
  refine ⟨K + 1, max (t : ℝ) (K + 1), c₃, by positivity, by positivity, hc₃pos, ?_⟩
  intro n ρ ε μH ν _ NU NM hρ hε0 hε1 hH hν hNU hNM
  have hD1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := one_le_pow₀ (by norm_num)
  have hdpos : 0 < 2 ^ n := by positivity
  haveI := hH.1
  have hNU1 : 1 ≤ (NU : ℝ) := by
    rw [hNU]; exact le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hNUc : (K + 1) / ((2 ^ n : ℝ) * ε ^ 2) ≤ NU := by
    rw [hNU]; exact le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hNUpos : 0 < NU := by exact_mod_cast (lt_of_lt_of_le one_pos hNU1)
  have hA1 : 1 ≤ (2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ)) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hε0 _), one_mul]
    calc ε ^ (2 / (t : ℝ)) ≤ 1 := Real.rpow_le_one hε0.le hε1.le (by positivity)
      _ ≤ (2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) := Real.one_le_rpow hD1
          (by rw [sub_nonneg, div_le_one htpos]; exact_mod_cast (show 1 ≤ t by omega))
  have hNMt : (t : ℝ) ≤ NM := by
    calc (t : ℝ) ≤ max (t : ℝ) (K + 1) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max (t : ℝ) (K + 1) * min ((2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ)))
            (2 ^ n : ℝ) :=
          mul_le_mul_of_nonneg_left (le_min hA1 hD1) (by positivity)
      _ ≤ NM := hNM
  have hq0 : ∀ b : Fin NM → Fin (2 ^ n), 0 ≤ TS1Aux.qw ν ρ b := TS1Aux.qw_nonneg ν ρ hρ
  have hq1 : ∑ b : Fin NM → Fin (2 ^ n), TS1Aux.qw ν ρ b = 1 := TS1Aux.sum_qw ν ρ hρ
  set mu : ℝ := c₃ * ε ^ 2 with hmu
  have hmu0 : 0 ≤ mu := by positivity
  have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le hε1.le (by norm_num)
  have hM3 : 96 * M ≤ 48 * t * M ^ 3 := by
    have h1 : M ≤ M ^ 3 := le_self_pow₀ hM1 (by norm_num)
    have h2 : 0 ≤ (t - 2) * M ^ 3 := mul_nonneg (by linarith) (by positivity)
    have h3 : 48 * t * M ^ 3 = 48 * ((t - 2) * M ^ 3) + 96 * M ^ 3 := by ring
    linarith
  have hmu1 : mu ≤ 1 := by
    have : c₃ ≤ 1 := by
      rw [hc₃, div_le_one (by positivity)]; linarith [hM3, hM1]
    calc mu = c₃ * ε ^ 2 := rfl
      _ ≤ 1 * 1 := mul_le_mul this (le_trans hε2 hε1.le) (by positivity) zero_le_one
      _ = 1 := by ring
  set η : ℝ := ε / M with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by linarith)]; linarith
  have hC3η : C3 * η ≤ ε := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_right 1 C3, hε0.le]
  have hmuη : mu ≤ η / 2 := by
    have h1 : mu ≤ ε / (48 * t * M ^ 3) := by
      rw [hmu, hc₃, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc δ * ε ^ 2 ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hδ1.le (by positivity)
        _ ≤ ε := by rw [one_mul]; exact hε2
    have h2 : ε / (48 * t * M ^ 3) ≤ ε / (96 * M) :=
      div_le_div_of_nonneg_left hε0.le (by positivity) hM3
    have h3 : ε / (96 * M) ≤ η / 2 := by
      rw [hη, div_div]
      apply div_le_div_of_nonneg_left hε0.le (by positivity)
      linarith
    linarith
  set mk : ℕ → ℝ := fun k => ∑ b, TS1Aux.qw ν ρ b * Mhat (d := 2 ^ n) k b with hmk
  set F : ℕ → (Fin NU → Fin NM → Fin (2 ^ n)) → ℝ := fun k bs =>
    (NU : ℝ)⁻¹ * ∑ s, Mhat (d := 2 ^ n) k (bs s) - mk k with hF
  set w : (Fin NU → Fin NM → Fin (2 ^ n)) → ℝ := fun bs => ∏ s, TS1Aux.qw ν ρ (bs s) with hw
  have hw0 : ∀ bs, 0 ≤ w bs := fun bs => Finset.prod_nonneg fun s _ => hq0 _
  have hw1 : ∑ bs, w bs = 1 := by
    rw [hw]
    rw [← Fintype.prod_sum (fun (_ : Fin NU) (b : Fin NM → Fin (2 ^ n)) => TS1Aux.qw ν ρ b)]
    simp [hq1]
  have hbias : ∀ k ∈ Finset.Icc 2 t, |mk k - zeta ρ k| ≤ mu := by
    intro k hk
    obtain ⟨hk2, hkt⟩ := Finset.mem_Icc.mp hk
    have hkNMr : (k : ℝ) ≤ NM := le_trans (by exact_mod_cast hkt) hNMt
    have hkNM : k ≤ NM := by exact_mod_cast hkNMr
    have hdes1 : IsApproxDesign μH ν k mu :=
      TS1Aux.approx_design_le hdpos μH ν k (2 * t) mu (by omega) hν
    have h4 := QNonlinSingle.lemma_S4 n k NM (by omega) hkNM ρ hρ μH ν mu hH hdes1
    rw [TS1Aux.expect_snd_eq ν ρ hρ] at h4
    have hz := TS1Aux.zeta_abs_le_one ρ hρ k
    calc |mk k - zeta ρ k| ≤ mu * zeta ρ k := h4
      _ ≤ mu * 1 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hz) hmu0
      _ = mu := mul_one mu
  have hbad : ∀ k ∈ Finset.Icc 2 t,
      ∑ bs, (if η / 2 < |F k bs| then w bs else 0) ≤ δ / t := by
    intro k hk
    obtain ⟨hk2, hkt⟩ := Finset.mem_Icc.mp hk
    have hdes2 : IsApproxDesign μH ν (2 * k) mu :=
      TS1Aux.approx_design_le hdpos μH ν (2 * k) (2 * t) mu (by omega) hν
    have hvar := (hC5 k hk2) n NM ρ μH ν mu hρ hH hmu1 hdes2
    rw [TS1Aux.var_snd_eq ν ρ hρ, TS1Aux.expect_snd_eq ν ρ hρ] at hvar
    have hcheb := TS1Aux.chebyshev_discrete hNUpos (TS1Aux.qw ν ρ)
      (fun b => Mhat (d := 2 ^ n) k b) hq0 hq1 (mk k) rfl (η / 2) (by positivity)
    refine le_trans hcheb ?_
    have hpb := TS1Aux.param_bound t k ht (by omega) hkt (2 ^ n : ℝ) ε K (K + 1)
      (max (t : ℝ) (K + 1)) NU NM hD1 hε0 hKpos (by linarith)
      (le_trans (by linarith) (le_max_right _ _))
      (le_trans (by exact_mod_cast (show 1 ≤ t by omega)) (le_max_left _ _)) hNU1 hNUc hNM
    set mx := max (1 / (2 ^ n : ℝ)) ((2 ^ n : ℝ) ^ (k - 1) / (NM : ℝ) ^ k) with hmx
    have hmx0 : 0 ≤ mx := le_trans (by positivity) (le_max_left _ _)
    have hNUη : 0 < (NU : ℝ) * (η / 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hNUη htpos]
    have hpart1 : (C5 k * mx) * t ≤ δ * (NU * η ^ 2) / 8 := by
      calc (C5 k * mx) * t ≤ (Cmax * mx) * t := by
            apply mul_le_mul_of_nonneg_right _ htpos.le
            exact mul_le_mul_of_nonneg_right (hCmax_ge k hk) hmx0
        _ = (K * mx) * δ / (8 * M ^ 2) := TS1Aux.arith3 K Cmax M t δ mx hK hδ0.ne' (by positivity)
        _ ≤ (NU * ε ^ 2) * δ / (8 * M ^ 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hpb hδ0.le
        _ = δ * (NU * η ^ 2) / 8 := TS1Aux.arith1 NU ε δ M η hη
    have hpart2 : (3 * mu) * t ≤ δ * (NU * η ^ 2) / 8 := by
      rw [hmu, hc₃, hη]
      have hNUε : ε ^ 2 ≤ NU * ε ^ 2 := le_mul_of_one_le_left (by positivity) hNU1
      rw [div_pow]
      have hM2 : 0 < M ^ 2 := by positivity
      have key : 3 * (δ / (48 * t * M ^ 3) * ε ^ 2) * t = δ * ε ^ 2 / (16 * M ^ 3) :=
        TS1Aux.arith2 δ ε t M htpos.ne' (by positivity)
      rw [key]
      have h1 : δ * ε ^ 2 / (16 * M ^ 3) ≤ δ * ε ^ 2 / (8 * M ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have h0 : 0 ≤ M ^ 2 * (2 * M - 1) := mul_nonneg (by positivity) (by linarith)
        have h00 : 16 * M ^ 3 = 8 * M ^ 2 + 8 * (M ^ 2 * (2 * M - 1)) := by ring
        linarith
      calc δ * ε ^ 2 / (16 * M ^ 3) ≤ δ * ε ^ 2 / (8 * M ^ 2) := h1
        _ ≤ δ * (NU * ε ^ 2) / (8 * M ^ 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hNUε hδ0.le
        _ = δ * (NU * (ε ^ 2 / M ^ 2)) / 8 := TS1Aux.arith4 δ NU ε M
    calc (∑ b, TS1Aux.qw ν ρ b * (Mhat (d := 2 ^ n) k b - mk k) ^ 2) * t
        ≤ (C5 k * mx + 3 * mu) * t := mul_le_mul_of_nonneg_right hvar htpos.le
      _ = (C5 k * mx) * t + (3 * mu) * t := by ring
      _ ≤ δ * (NU * η ^ 2) / 8 + δ * (NU * η ^ 2) / 8 := add_le_add hpart1 hpart2
      _ = δ * (NU * (η / 2) ^ 2) := by ring
  have hsumbad : ∑ k ∈ Finset.Icc 2 t, ∑ bs, (if η / 2 < |F k bs| then w bs else 0) ≤ δ := by
    calc ∑ k ∈ Finset.Icc 2 t, ∑ bs, (if η / 2 < |F k bs| then w bs else 0)
        ≤ ∑ k ∈ Finset.Icc 2 t, δ / t := Finset.sum_le_sum hbad
      _ = ((t + 1 - 2 : ℕ) : ℝ) * (δ / t) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ δ := by
          have h1 : ((t + 1 - 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show t + 1 - 2 ≤ t by omega)
          calc ((t + 1 - 2 : ℕ) : ℝ) * (δ / t) ≤ t * (δ / t) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = δ := by field_simp
  set G : Set (Fin NU → Fin NM → Fin (2 ^ n)) := {bs | ∀ k ∈ Finset.Icc 2 t, |F k bs| ≤ η / 2}
    with hG
  have hsub : {ω : (Fin NU → U (2 ^ n)) × (Fin NU → Fin NM → Fin (2 ^ n)) | ω.2 ∈ G} ⊆
      {ω | ∀ k ∈ Finset.Icc 2 t, |pHat ω k - moment ρ k| ≤ ε} := by
    intro ω hω
    have hz : ∀ k ∈ Finset.Icc 2 t, |zetaHat ω k - zeta ρ k| ≤ η := by
      intro k hk
      have h1 : |F k ω.2| ≤ η / 2 := hω k hk
      have h2 := hbias k hk
      have : zetaHat ω k - zeta ρ k = F k ω.2 + (mk k - zeta ρ k) := by
        simp only [hF, zetaHat]; ring
      rw [this]
      calc |F k ω.2 + (mk k - zeta ρ k)| ≤ |F k ω.2| + |mk k - zeta ρ k| := abs_add_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add h1 (le_trans h2 hmuη)
        _ = η := by ring
    intro k hk
    exact le_trans (hS3 n ρ η (zetaHat ω) hρ hηpos hη1 hz k hk) hC3η
  refine le_trans ?_ (measure_mono hsub)
  rw [TS1Aux.cbneLaw_snd ν ρ hρ G]
  set g : (Fin NU → Fin NM → Fin (2 ^ n)) → ℝ := fun bs =>
    w bs - ∑ k ∈ Finset.Icc 2 t, (if η / 2 < |F k bs| then w bs else 0) with hg
  have hgsum : 1 - δ ≤ ∑ bs, g bs := by
    rw [hg]
    simp only
    rw [Finset.sum_sub_distrib, hw1, Finset.sum_comm]
    linarith
  have hterm_nn : ∀ bs (k : ℕ), 0 ≤ (if η / 2 < |F k bs| then w bs else 0) := by
    intro bs k; split_ifs; exact hw0 bs; exact le_refl 0
  calc ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (∑ bs, max (g bs) 0) := by
        apply ENNReal.ofReal_le_ofReal
        exact le_trans hgsum (Finset.sum_le_sum (fun bs _ => le_max_left _ _))
    _ = ∑ bs, ENNReal.ofReal (max (g bs) 0) :=
        ENNReal.ofReal_sum_of_nonneg (fun bs _ => le_max_right _ _)
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun bs _ => ?_)
        split_ifs with h
        · apply ENNReal.ofReal_le_ofReal
          refine max_le ?_ (hw0 bs)
          have : 0 ≤ ∑ k ∈ Finset.Icc 2 t, (if η / 2 < |F k bs| then w bs else 0) :=
            Finset.sum_nonneg (fun k _ => hterm_nn bs k)
          simp only [hg]
          show w bs - _ ≤ ∏ s, TS1Aux.qw ν ρ (bs s)
          linarith
        · have hnot : ∃ k ∈ Finset.Icc 2 t, η / 2 < |F k bs| := by
            by_contra hc
            exact h (fun k hk => not_lt.mp (fun hb => hc ⟨k, hk, hb⟩))
          obtain ⟨k, hk, hb⟩ := hnot
          have hge : w bs ≤ ∑ k ∈ Finset.Icc 2 t, (if η / 2 < |F k bs| then w bs else 0) := by
            calc w bs = (if η / 2 < |F k bs| then w bs else 0) := by rw [if_pos hb]
              _ ≤ _ := Finset.single_le_sum (f := fun k' => if η / 2 < |F k' bs| then w bs else 0)
                  (fun k' _ => hterm_nn bs k') hk
          have : g bs ≤ 0 := by simp only [hg]; linarith
          rw [max_eq_right this, ENNReal.ofReal_zero]
