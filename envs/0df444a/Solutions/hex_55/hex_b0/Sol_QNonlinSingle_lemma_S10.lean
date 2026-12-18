-- Prove2me | solution 1 for QNonlinSingle.lemma_S10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:39:05.560725+00:00
-- url     : https://prove2.me/submissions/ec779a39-bd7a-4945-bf24-41fb6e378134

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace S10Aux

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

lemma mem_cycleType_lt {k : ℕ} (π : Equiv.Perm (Fin k)) (hπ : π.cycleType ≠ {k}) (c : ℕ)
    (hc : c ∈ π.cycleType) : c < k := by
  have h1 := Equiv.Perm.le_card_support_of_mem_cycleType hc
  have h2 : π.support.card ≤ k := by
    have := Finset.card_le_univ π.support; simpa using this
  rcases Nat.lt_or_ge c k with h | h
  · exact h
  · exfalso
    have hck : c = k := by omega
    subst hck
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hc
    have hsum := Equiv.Perm.sum_cycleType π
    rw [hrest, Multiset.sum_cons] at hsum
    have hr0 : rest.sum = 0 := by omega
    have hrest0 : rest = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hx2 : 2 ≤ x := Equiv.Perm.two_le_of_mem_cycleType (by rw [hrest]; exact Multiset.mem_cons_of_mem hx)
      have := Multiset.le_sum_of_mem hx
      omega
    apply hπ
    rw [hrest, hrest0]
    rfl

lemma inv_identity (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (k : ℕ) (hk : 2 ≤ k) :
    moment ρ k = (k : ℝ) * (zeta ρ k - ((k.factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
        cycWeight (fun j => if j < k then moment ρ j else 0) π) := by
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hcongr : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
      cycWeight (fun j => if j < k then moment ρ j else 0) π = cycWeight (moment ρ) π := by
    intro π hπ
    have hπ' : π.cycleType ≠ {k} := (Finset.mem_filter.1 hπ).2
    unfold cycWeight
    have h1k : (1 : ℕ) < k := by omega
    simp only [h1k, if_true]
    congr 2
    apply Multiset.map_congr rfl
    intro c hc
    simp only [mem_cycleType_lt π hπ' c hc, if_true]
  rw [Finset.sum_congr rfl hcongr]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun π => π.cycleType = {k}) (cycWeight (moment ρ))
  have hkcyc : ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType = {k}),
      cycWeight (moment ρ) π = ((k - 1).factorial : ℝ) * moment ρ k := by
    have hc : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType = {k}),
        cycWeight (moment ρ) π = moment ρ k := by
      intro π hπ
      have := (Finset.mem_filter.1 hπ).2
      unfold cycWeight
      rw [this, hm1, one_pow, mul_one]
      simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard := Equiv.Perm.card_of_cycleType_singleton (α := Fin k) hk (by simp)
    simp only [Fintype.card_fin, Nat.choose_self, mul_one] at hcard
    exact_mod_cast hcard
  have hz := zeta_eq ρ hρ k
  rw [← hsplit, hkcyc] at hz
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      congr 1; omega
    exact_mod_cast this
  have hkf0 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [hz, hkf]
  field_simp
  ring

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

lemma multiset_prod_diff (s : Multiset ℕ) (a b : ℕ → ℝ) (δ M : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hab : ∀ c ∈ s, |a c - b c| ≤ δ) (ha : ∀ c ∈ s, |a c| ≤ M) (hb : ∀ c ∈ s, |b c| ≤ 1) :
    |(s.map a).prod| ≤ M ^ s.card ∧
      |(s.map a).prod - (s.map b).prod| ≤ s.card * M ^ s.card * δ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    have ih' := ih (fun x hx => hab x (Multiset.mem_cons_of_mem hx))
      (fun x hx => ha x (Multiset.mem_cons_of_mem hx)) (fun x hx => hb x (Multiset.mem_cons_of_mem hx))
    obtain ⟨hA, hAB⟩ := ih'
    have hac := ha c (Multiset.mem_cons_self c s)
    have hbc := hb c (Multiset.mem_cons_self c s)
    have habc := hab c (Multiset.mem_cons_self c s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set A := (s.map a).prod
    set B := (s.map b).prod
    have hM0 : 0 ≤ M := by linarith
    have hMp : 1 ≤ M ^ s.card := one_le_pow₀ hM
    constructor
    · rw [abs_mul, pow_succ']
      exact mul_le_mul hac hA (abs_nonneg _) hM0
    · have hdecomp : a c * A - b c * B = (a c - b c) * A + b c * (A - B) := by ring
      rw [hdecomp]
      calc |(a c - b c) * A + b c * (A - B)| ≤ |(a c - b c) * A| + |b c * (A - B)| := abs_add_le _ _
        _ = |a c - b c| * |A| + |b c| * |A - B| := by rw [abs_mul, abs_mul]
        _ ≤ δ * M ^ s.card + 1 * (s.card * M ^ s.card * δ) := by
            apply add_le_add
            · exact mul_le_mul habc hA (abs_nonneg _) hδ
            · exact mul_le_mul hbc hAB (abs_nonneg _) zero_le_one
        _ = ((s.card : ℝ) + 1) * M ^ s.card * δ := by ring
        _ ≤ ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * δ := by
            push_cast
            apply mul_le_mul_of_nonneg_right _ hδ
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [pow_succ]
            nlinarith [pow_nonneg hM0 s.card]

lemma invZeta_one (ζh : ℕ → ℝ) : invZeta ζh 1 = 1 := by
  rw [invZeta, if_pos le_rfl]

lemma invZeta_ge2 (ζh : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    invZeta ζh k = (k : ℝ) * (ζh k - ((k.factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
        cycWeight (fun j => if j < k then invZeta ζh j else 0) π) := by
  rw [invZeta, if_neg (by omega)]

lemma card_cycleType_le {k : ℕ} (π : Equiv.Perm (Fin k)) : π.cycleType.card ≤ k := by
  have h1 := Equiv.Perm.sum_cycleType_le π
  simp only [Fintype.card_fin] at h1
  have h2 : π.cycleType.card • 1 ≤ π.cycleType.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => by
      have := Equiv.Perm.two_le_of_mem_cycleType hx; omega)
  simp at h2
  omega


lemma minimalPeriod_eq_card_cycleOf {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) (hx : π x ≠ x) :
    Function.minimalPeriod π x = (π.cycleOf x).support.card := by
  have hc : (π.cycleOf x).IsCycle := π.isCycle_cycleOf hx
  have hcx : (π.cycleOf x) x ≠ x := by rw [Equiv.Perm.cycleOf_apply_self]; exact hx
  have key : ∀ n, Function.minimalPeriod π x ∣ n ↔ (π.cycleOf x).support.card ∣ n := by
    intro n
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, ← hc.orderOf, orderOf_dvd_iff_pow_eq_one,
      hc.pow_eq_one_iff' hcx, Equiv.Perm.cycleOf_pow_apply_self]
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

lemma pt_conj_gen {m : ℕ} (B : Fin m → Matrix ι ι ℂ) (g π : Equiv.Perm (Fin m)) :
    pt B (g * π * g⁻¹) = pt (fun l => B (g l)) π := by
  unfold pt
  have h1 : ∀ i : Fin m → ι, ∏ l, B ((g * π * g⁻¹) l) (i ((g * π * g⁻¹) l)) (i l) =
      ∏ l, B (g (π l)) ((i ∘ g) (π l)) ((i ∘ g) l) := by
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
  exact Equiv.sum_comp e (fun i' => ∏ l, B (g (π l)) (i' (π l)) (i' l))

lemma cycleRange_moves_le {k : ℕ} (i : Fin (k + 1)) (j : Fin (k + 1))
    (hj : Fin.cycleRange i j ≠ j) : j ≤ i := by
  by_contra h
  push Not at h
  exact hj (Fin.cycleRange_of_gt h)

lemma cycleRange_inv_pow {k : ℕ} (i : Fin (k + 1)) :
    ∀ n (hn : n ≤ (i : ℕ)), ((Fin.cycleRange i)⁻¹ ^ n) (⟨n, by omega⟩ : Fin (k + 1)) = 0 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : (Fin.cycleRange i)⁻¹ (⟨n + 1, by omega⟩ : Fin (k + 1)) = ⟨n, by omega⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      have hlt : (⟨n, by omega⟩ : Fin (k + 1)) < i := by rw [Fin.lt_def]; simp; omega
      rw [Fin.cycleRange_of_lt hlt]
      ext
      rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last i))]
    rw [h1]
    exact ih (by omega)

section obs

variable (ρ O : Matrix ι ι ℂ) (hρ1 : ρ.trace = 1)
include hρ1

lemma pt_cycleRange_M : ∀ (k : ℕ) (i : Fin (k + 1)) (M : Matrix ι ι ℂ),
    pt (fun l : Fin (k + 1) => if l = 0 then M else ρ) (Fin.cycleRange i) =
      (ρ ^ (i : ℕ) * M).trace := by
  intro k
  induction k with
  | zero =>
    intro i M
    have hi : i = 0 := by ext; have := i.isLt; simp only [Fin.val_zero]; omega
    subst hi
    rw [Fin.cycleRange_zero, pt_one]
    simp
  | succ k ih =>
    intro i M
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.cycleRange_zero, pt_one, Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero, hρ1]
    · rw [cycleRange_succ_eq, pt_succ]
      have hfun : Function.update (fun j : Fin (k + 1) =>
          (fun l : Fin (k + 2) => if l = 0 then M else ρ) j.succ) 0
          ((fun l : Fin (k + 2) => if l = 0 then M else ρ) (0 : Fin (k + 1)).succ *
            (fun l : Fin (k + 2) => if l = 0 then M else ρ) 0) =
          fun l : Fin (k + 1) => if l = 0 then ρ * M else ρ := by
        funext j
        by_cases hj : j = 0
        · subst hj
          rw [Function.update_self]
          simp [Fin.succ_ne_zero]
        · rw [Function.update_of_ne hj]
          simp [Fin.succ_ne_zero, hj]
      rw [hfun, ih i' (ρ * M)]
      rw [Fin.val_succ, pow_succ, Matrix.mul_assoc]

/-- The trace around one cycle carrying `O` at the slot `last`. -/
lemma pt_cycle_O {k : ℕ} (c : Equiv.Perm (Fin (k + 1))) (hc : c.IsCycle)
    (hlast : c (Fin.last k) ≠ Fin.last k) :
    pt (fun l => if l = Fin.last k then O else ρ) c = (O * ρ ^ (c.support.card - 1)).trace := by
  have h2 := hc.two_le_card_support
  have hle : c.support.card ≤ k + 1 := by
    have := Finset.card_le_univ c.support; simpa using this
  set i : Fin (k + 1) := ⟨c.support.card - 1, by omega⟩ with hi
  have hi0 : i ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [hi] at this; omega
  have hct : (Fin.cycleRange i).cycleType = c.cycleType := by
    rw [Fin.cycleType_cycleRange hi0, hc.cycleType]
    congr 1
    simp [hi]; omega
  obtain ⟨g0, hg0⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 hct.symm)
  set j := g0 (Fin.last k) with hjdef
  have hjmove : Fin.cycleRange i j ≠ j := by
    intro h
    apply hlast
    have : (g0 * c * g0⁻¹) j = j := by rw [hg0]; exact h
    simp only [Equiv.Perm.mul_apply, hjdef] at this
    have h' : g0⁻¹ (g0 (Fin.last k)) = Fin.last k := by simp
    rw [h'] at this
    exact g0.injective this
  have hjle : j ≤ i := cycleRange_moves_le i j hjmove
  set h := (Fin.cycleRange i)⁻¹ ^ (j : ℕ) with hh
  have hcomm : h * Fin.cycleRange i * h⁻¹ = Fin.cycleRange i := by
    have : Commute h (Fin.cycleRange i) := (Commute.inv_left (Commute.refl _)).pow_left _
    rw [this.eq, mul_inv_cancel_right]
  have hj0 : h j = 0 := by
    have := cycleRange_inv_pow i (j : ℕ) (Fin.le_def.1 hjle)
    rw [hh]
    convert this using 2
  set g := h * g0 with hg
  have hgc : g * c * g⁻¹ = Fin.cycleRange i := by
    rw [hg, _root_.mul_inv_rev]
    calc h * g0 * c * (g0⁻¹ * h⁻¹) = h * (g0 * c * g0⁻¹) * h⁻¹ := by group
      _ = Fin.cycleRange i := by rw [hg0, hcomm]
  have hglast : g (Fin.last k) = 0 := by rw [hg, Equiv.Perm.mul_apply, ← hjdef, hj0]
  -- transport
  set B : Fin (k + 1) → Matrix ι ι ℂ := fun l => if l = 0 then O else ρ with hB
  have hBA : (fun l => B (g l)) = fun l => if l = Fin.last k then O else ρ := by
    funext l
    simp only [hB]
    by_cases hl : l = Fin.last k
    · rw [if_pos hl, hl, hglast, if_pos rfl]
    · rw [if_neg hl, if_neg]
      intro h0
      apply hl
      apply g.injective
      rw [h0, hglast]
  have := pt_conj_gen B g c
  rw [hgc, hBA] at this
  rw [← this, pt_cycleRange_M ρ hρ1 k i O]
  rw [Matrix.trace_mul_comm]

theorem pt_obs {k : ℕ} (A : Fin (k + 1) → Matrix ι ι ℂ)
    (hA : A = fun l => if l = Fin.last k then O else ρ) (π : Equiv.Perm (Fin (k + 1))) :
    pt A π =
      (O * ρ ^ (Function.minimalPeriod π (Fin.last k) - 1)).trace *
      ((π.cycleType.erase (Function.minimalPeriod π (Fin.last k))).map
        (fun j => (ρ ^ j).trace)).prod := by
  by_cases hfix : π (Fin.last k) = Fin.last k
  · -- the slot of `O` is a fixed point
    have hl1 : Function.minimalPeriod π (Fin.last k) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix
    have herase : π.cycleType.erase 1 = π.cycleType := by
      apply Multiset.erase_of_notMem
      intro h; have := Equiv.Perm.two_le_of_mem_cycleType h; omega
    rw [hl1, herase, Nat.sub_self, pow_zero, Matrix.mul_one, ← pt_eq_cycleType ρ hρ1]
    let p : Fin (k + 1) → Prop := fun l => π.SameCycle (Fin.last k) l
    have hp : ∀ l, p (π l) ↔ p l := fun l => Equiv.Perm.sameCycle_apply_right
    have hpeq : ∀ l, p l → l = Fin.last k := fun l hl => (hl.eq_of_left hfix).symm
    rw [pt_split ρ hρ1 A π p hp, pt_split ρ hρ1 (fun _ => ρ) π p hp]
    have hcard : Fintype.card {l // p l} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨Fin.last k, Equiv.Perm.SameCycle.refl _ _⟩,
        fun y => Subtype.ext (hpeq y.1 y.2)⟩
    have hX : ∀ (M : Matrix ι ι ℂ) (B : Fin (k + 1) → Matrix ι ι ℂ), B (Fin.last k) = M →
        (∑ x : {l // p l} → ι, ∏ l : {l // p l}, B (π l) (x ⟨π l, (hp l).2 l.2⟩) (x l)) = M.trace := by
      intro M B hB
      have hl : ∀ l : {l // p l}, (⟨π l, (hp l).2 l.2⟩ : {l // p l}) = l := by
        intro l; apply Subtype.ext; simp only; rw [hpeq l.1 l.2, hfix]
      have hBl : ∀ l : {l // p l}, B (π l) = M := by
        intro l; rw [hpeq l.1 l.2, hfix, hB]
      simp only [hl, hBl]
      rw [← Fintype.prod_sum (fun (_ : {l // p l}) (a : ι) => M a a)]
      rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]; rfl
    refine (congrArg (· * _) (hX O A (by simp [hA]))).trans ?_
    refine congrArg (O.trace * ·) ?_
    refine Eq.trans ?_ (congrArg (· * _) (hX ρ (fun _ => ρ) rfl)).symm
    rw [hρ1, one_mul]
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : A (π l) = ρ := by
      rw [hA]; simp only; rw [if_neg]; intro h
      apply l.2
      apply (hp l).1
      show π.SameCycle (Fin.last k) (π ↑l)
      rw [h]
    rw [this]
  · -- the slot of `O` moves
    set c := π.cycleOf (Fin.last k) with hcdef
    have hc : c.IsCycle := π.isCycle_cycleOf hfix
    have hcl : c (Fin.last k) ≠ Fin.last k := by rw [hcdef, Equiv.Perm.cycleOf_apply_self]; exact hfix
    have hmp := minimalPeriod_eq_card_cycleOf π (Fin.last k) hfix
    rw [hmp, ← hcdef]
    set τ := π * c⁻¹ with hτdef
    have hcmem : c ∈ π.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hfix)
    have hτct : τ.cycleType = π.cycleType.erase c.support.card := by
      rw [hτdef, Equiv.Perm.cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hcmem, hc.cycleType,
        Multiset.sub_singleton]
    rw [← hτct, ← pt_eq_cycleType ρ hρ1, ← pt_cycle_O ρ O hρ1 c hc hcl, ← hA]
    let p : Fin (k + 1) → Prop := fun l => π.SameCycle (Fin.last k) l
    have hpl : p (Fin.last k) := Equiv.Perm.SameCycle.refl _ _
    have hcp : ∀ l, p l → c l = π l := by
      intro l hl; rw [hcdef, Equiv.Perm.cycleOf_apply, if_pos hl]
    have hcnp : ∀ l, ¬ p l → c l = l := by
      intro l hl; rw [hcdef, Equiv.Perm.cycleOf_apply, if_neg hl]
    have hπp : ∀ l, p (π l) ↔ p l := fun l => Equiv.Perm.sameCycle_apply_right
    have hcpp : ∀ l, p (c l) ↔ p l := by
      intro l; by_cases hl : p l
      · rw [hcp l hl]; exact hπp l
      · rw [hcnp l hl]
    have hτp1 : ∀ l, p l → τ l = l := by
      intro l hl
      rw [hτdef, Equiv.Perm.mul_apply]
      set y := c⁻¹ l with hy
      have hcy : c y = l := by rw [hy]; simp
      have hpy : p y := by
        by_contra hny
        have := hcnp y hny
        rw [hcy] at this
        rw [← this] at hny
        exact hny hl
      rw [← hcp y hpy, hcy]
    have hτp2 : ∀ l, ¬ p l → τ l = π l := by
      intro l hl
      rw [hτdef, Equiv.Perm.mul_apply]
      have : c⁻¹ l = l := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (hcnp l hl).symm
      rw [this]
    have hτp : ∀ l, p (τ l) ↔ p l := by
      intro l; by_cases hl : p l
      · rw [hτp1 l hl]
      · rw [hτp2 l hl]; exact hπp l
    have hAρ : ∀ l, ¬ p l → A l = ρ := by
      intro l hl; simp only [hA]; rw [if_neg]; intro h; rw [h] at hl; exact hl hpl
    rw [pt_split ρ hρ1 A π p hπp, pt_split ρ hρ1 A c p hcpp, pt_split ρ hρ1 (fun _ => ρ) τ p hτp]
    have e1 : (∑ x : {l // p l} → ι, ∏ l : {l // p l}, A (c l) (x ⟨c l, (hcpp l).2 l.2⟩) (x l)) =
        ∑ x : {l // p l} → ι, ∏ l : {l // p l}, A (π l) (x ⟨π l, (hπp l).2 l.2⟩) (x l) := by
      refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
      have h1 : (⟨c l, (hcpp l).2 l.2⟩ : {l // p l}) = ⟨π l, (hπp l).2 l.2⟩ :=
        Subtype.ext (hcp l l.2)
      rw [h1, hcp l l.2]
    have e2 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        A (c l) (y ⟨c l, fun h => l.2 ((hcpp l).1 h)⟩) (y l)) = 1 := by
      rw [← sum_prod_diag ρ hρ1 (S := {l // ¬ p l})]
      refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
      have h1 : (⟨c l, fun h => l.2 ((hcpp l).1 h)⟩ : {l // ¬ p l}) = l := Subtype.ext (hcnp l l.2)
      rw [h1, hcnp l l.2, hAρ l l.2]
    have e3 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
        (fun _ => ρ) (τ l) (x ⟨τ l, (hτp l).2 l.2⟩) (x l)) = 1 := by
      rw [← sum_prod_diag ρ hρ1 (S := {l // p l})]
      refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
      have h1 : (⟨τ l, (hτp l).2 l.2⟩ : {l // p l}) = l := Subtype.ext (hτp1 l l.2)
      rw [h1]
    have e4 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        (fun _ => ρ) (τ l) (y ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩) (y l)) =
        ∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
          A (π l) (y ⟨π l, fun h => l.2 ((hπp l).1 h)⟩) (y l) := by
      refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
      have h1 : (⟨τ l, fun h => l.2 ((hτp l).1 h)⟩ : {l // ¬ p l}) =
          ⟨π l, fun h => l.2 ((hπp l).1 h)⟩ := Subtype.ext (hτp2 l l.2)
      have h2 : A (π l) = ρ := hAρ (π l) (fun h => l.2 ((hπp l).1 h))
      rw [h1, h2]
    rw [e1, e2, e3, e4, mul_one, one_mul]

end obs

lemma rhoThenObs_eq {k : ℕ} (ρ O : Matrix ι ι ℂ) :
    rhoThenObs (k := k) ρ O = fun l => if l = Fin.last k then O else ρ := by
  funext l
  unfold rhoThenObs
  by_cases h : l = Fin.last k
  · rw [if_pos h, if_neg]; rw [h]; simp
  · rw [if_neg h, if_pos]
    have := Fin.lt_last_iff_ne_last.2 h
    rw [Fin.lt_def] at this; simpa using this

lemma trace_mul_pow_real (ρ O : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hO : O.IsHermitian) (j : ℕ) :
    (O * ρ ^ j).trace = (((O * ρ ^ j).trace.re : ℝ) : ℂ) := by
  have h := hρ.pow j
  have h2 : star (O * ρ ^ j).trace = (O * ρ ^ j).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h.eq, hO.eq, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma cycleType_of_period_full {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin (k + 1)))
    (h : Function.minimalPeriod π (Fin.last k) = k + 1) : π.cycleType = {k + 1} := by
  have hfix : π (Fin.last k) ≠ Fin.last k := by
    intro hf
    have := Function.minimalPeriod_eq_one_iff_isFixedPt.2 hf
    omega
  rw [minimalPeriod_eq_card_cycleOf π _ hfix] at h
  have hmem : π.cycleOf (Fin.last k) ∈ π.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hfix)
  have hle := Equiv.Perm.cycleType_le_of_mem_cycleFactorsFinset hmem
  rw [(π.isCycle_cycleOf hfix).cycleType, h] at hle
  have hin : k + 1 ∈ π.cycleType := Multiset.singleton_le.1 hle
  by_contra hne
  have := mem_cycleType_lt π hne (k + 1) hin
  omega

lemma period_of_cycleType {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (h : π.cycleType = {k + 1}) :
    Function.minimalPeriod π (Fin.last k) = k + 1 := by
  have hcyc : π.IsCycle := Equiv.Perm.card_cycleType_eq_one.1 (by rw [h]; simp)
  have hsupp : π.support.card = k + 1 := by
    have := Equiv.Perm.sum_cycleType π
    rw [h] at this; simpa using this.symm
  have hall : π.support = Finset.univ := by
    apply Finset.eq_univ_of_card; simpa using hsupp
  have hfix : π (Fin.last k) ≠ Fin.last k := by
    rw [← Equiv.Perm.mem_support, hall]; exact Finset.mem_univ _
  rw [minimalPeriod_eq_card_cycleOf π _ hfix, hcyc.cycleOf_eq hfix, hsupp]

lemma xi_eq (ρ O : Matrix ι ι ℂ) (hρ : IsDensity ρ) (hO : O.IsHermitian) (k : ℕ) :
    xi ρ O k = (((k + 1).factorial : ℝ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (k + 1)), obsCycWeight (obsMoment O ρ) (moment ρ) π := by
  unfold xi
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hterm : ∀ π : Equiv.Perm (Fin (k + 1)), permTrace (rhoThenObs (k := k) ρ O) π =
      ((obsCycWeight (obsMoment O ρ) (moment ρ) π : ℝ) : ℂ) := by
    intro π
    rw [permTrace_eq_pt, pt_obs ρ O hρ.2 _ (rhoThenObs_eq ρ O) π]
    unfold obsCycWeight
    rw [hm1, one_pow, mul_one]
    push_cast
    congr 1
    · unfold obsMoment; exact trace_mul_pow_real ρ O hρ.1.1 hO _
    · rw [show (((Multiset.map (moment ρ) (π.cycleType.erase (Function.minimalPeriod π (Fin.last k)))).prod : ℝ) : ℂ) =
          Complex.ofRealHom (Multiset.map (moment ρ) (π.cycleType.erase (Function.minimalPeriod π (Fin.last k)))).prod from rfl,
        map_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro j _
      simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
      exact trace_pow_real ρ hρ.1.1 j
  simp only [hterm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma inv_identity_obs (ρ O : Matrix ι ι ℂ) (hρ : IsDensity ρ) (hO : O.IsHermitian) (k : ℕ)
    (hk : 1 ≤ k) :
    obsMoment O ρ k = ((k : ℝ) + 1) * (xi ρ O k - (((k + 1).factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
          (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) ≠ k + 1),
        obsCycWeight (fun j => if j < k then obsMoment O ρ j else 0) (moment ρ) π) := by
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hcongr : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
      (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) ≠ k + 1),
      obsCycWeight (fun j => if j < k then obsMoment O ρ j else 0) (moment ρ) π =
        obsCycWeight (obsMoment O ρ) (moment ρ) π := by
    intro π hπ
    have hπ' := (Finset.mem_filter.1 hπ).2
    have hle : Function.minimalPeriod π (Fin.last k) ≤ k + 1 := by
      have := Function.minimalPeriod_le_card (f := π) (x := Fin.last k); simpa using this
    unfold obsCycWeight
    have hlt : Function.minimalPeriod π (Fin.last k) - 1 < k := by omega
    simp only [hlt, if_true]
  rw [Finset.sum_congr rfl hcongr]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin (k + 1))))
    (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) = k + 1)
    (obsCycWeight (obsMoment O ρ) (moment ρ))
  have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
      (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) = k + 1) =
      (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter (fun π => π.cycleType = {k + 1}) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨cycleType_of_period_full hk π, period_of_cycleType π⟩
  have hkcyc : ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
      (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) = k + 1),
      obsCycWeight (obsMoment O ρ) (moment ρ) π = (k.factorial : ℝ) * obsMoment O ρ k := by
    have hc : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
        (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) = k + 1),
        obsCycWeight (obsMoment O ρ) (moment ρ) π = obsMoment O ρ k := by
      intro π hπ
      have h1 := (Finset.mem_filter.1 hπ).2
      have h2 := cycleType_of_period_full hk π h1
      unfold obsCycWeight
      rw [h1, h2, hm1, one_pow, mul_one]
      simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hfilt]
    congr 1
    have hcard := Equiv.Perm.card_of_cycleType_singleton (α := Fin (k + 1)) (by omega : 2 ≤ k + 1) (by simp)
    simp only [Fintype.card_fin, Nat.choose_self, mul_one, Nat.add_sub_cancel] at hcard
    exact_mod_cast hcard
  have hz := xi_eq ρ O hρ hO k
  rw [← hsplit, hkcyc] at hz
  have hkf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hkf0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hz, hkf]
  field_simp
  ring

lemma tr_mul_conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1)
    (v : ι → ℂ) (Y : Matrix ι ι ℂ) (c : ℕ) :
    (Y * (U * diagonal v * star U) ^ c).trace = ∑ i, (star U * Y * U) i i * v i ^ c := by
  rw [conj_pow U hU hU']
  have : Y * (U * diagonal (fun i => v i ^ c) * star U) =
      (Y * U) * diagonal (fun i => v i ^ c) * star U := by simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.mul_assoc]


lemma obsMoment_psd_bound (ρ O : Matrix ι ι ℂ) (hρ : IsDensity ρ) (hO : O.PosSemidef) (m : ℕ) :
    |obsMoment O ρ m| ≤ O.trace.re := by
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
  set O' := star U * O * U with hO'def
  have hO'p : O'.PosSemidef := by
    rw [hO'def, Matrix.star_eq_conjTranspose]; exact hO.conjTranspose_mul_mul_same U
  have htrO' : O'.trace = O.trace := by rw [hO'def, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  clear_value U lam O'
  subst hspec
  unfold obsMoment
  rw [tr_mul_conj_pow U hU1 hU2, ← hO'def, Complex.re_sum]
  have hd : ∀ i, 0 ≤ (O' i i).re ∧ (O' i i).im = 0 := by
    intro i
    have h0 := Complex.nonneg_iff.1 (hO'p.diag_nonneg (i := i))
    exact ⟨h0.1, h0.2.symm⟩
  have hterm : ∀ i, (O' i i * ((lam i : ℂ)) ^ m).re = (O' i i).re * lam i ^ m := by
    intro i
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hd i).2]
    ring
  simp only [hterm]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hd i).1 (pow_nonneg (hl0 i) _))),
    ← htrO', Matrix.trace, Complex.re_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  calc (O' i i).re * lam i ^ m ≤ (O' i i).re * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (hl0 i) (hl1 i)) (hd i).1
    _ = (Matrix.diag O' i).re := by simp [Matrix.diag]

lemma invXi_zero (o0 : ℝ) (ph ξh : ℕ → ℝ) : invXi o0 ph ξh 0 = o0 := by
  rw [invXi, if_pos rfl]

lemma invXi_pos (o0 : ℝ) (ph ξh : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    invXi o0 ph ξh k = ((k : ℝ) + 1) * (ξh k - (((k + 1).factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
          (fun π : Equiv.Perm (Fin (k + 1)) => Function.minimalPeriod π (Fin.last k) ≠ k + 1),
        obsCycWeight (fun j => if j < k then invXi o0 ph ξh j else 0) ph π) := by
  rw [invXi, if_neg (by omega)]


section opnorm
open scoped Matrix.Norms.L2Operator

lemma entry_le_l2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have hc : (A *ᵥ (EuclideanSpace.single j (1 : ℂ))) i = A i j := by
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]
  rw [← hc]
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin d) ℂ).symm
    (A *ᵥ (EuclideanSpace.single j (1 : ℂ)))) i
  exact h2

lemma unitary_norm_le {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, hU] at h
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty (Fin d) with he | he
    · simp [Subsingleton.elim (1 : Matrix (Fin d) (Fin d) ℂ) 0]
    · simp
  nlinarith [norm_nonneg U]

lemma obsMoment_opNorm_bound {d : ℕ} (ρ X : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (m : ℕ)
    (hm : 1 ≤ m) : |obsMoment X ρ m| ≤ ‖X‖ := by
  have hH := hρ.1.1
  set U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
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
  have hUn : ‖U‖ ≤ 1 := unitary_norm_le U hU1
  have hUsn : ‖star U‖ ≤ 1 := unitary_norm_le (star U) (by rw [star_star]; exact hU2)
  have hX' : ‖star U * X * U‖ ≤ ‖X‖ := by
    calc ‖star U * X * U‖ ≤ ‖star U * X‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star U‖ * ‖X‖) * ‖U‖ := by
          apply mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖X‖) * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hUsn (norm_nonneg _)) hUn (norm_nonneg _)
          positivity
      _ = ‖X‖ := by ring
  clear_value U lam
  subst hspec
  unfold obsMoment
  rw [tr_mul_conj_pow U hU1 hU2]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(star U * X * U) i i * ((lam i : ℂ)) ^ m‖ ≤ ∑ i, ‖X‖ * lam i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hl0 i)]
        exact mul_le_mul ((entry_le_l2 _ i i).trans hX') (pow_le_of_le_one (hl0 i) (hl1 i) (by omega))
          (pow_nonneg (hl0 i) _) (norm_nonneg _)
    _ = ‖X‖ := by rw [← Finset.mul_sum, hlsum, mul_one]

lemma traceless_norm_le {n : ℕ} (O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hO : ‖O‖ ≤ 1) :
    ‖traceless O‖ ≤ 2 ∧ ‖O.trace‖ / (2 ^ n : ℝ) ≤ 1 := by
  have hd : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have htr : ‖O.trace‖ ≤ (2 ^ n : ℝ) := by
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Matrix.diag O i‖ ≤ ∑ _i : Fin (2 ^ n), (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (entry_le_l2 O i i).trans hO)
      _ = (2 ^ n : ℝ) := by simp
  have hq : ‖O.trace‖ / (2 ^ n : ℝ) ≤ 1 := by rw [div_le_one hd]; exact htr
  refine ⟨?_, hq⟩
  have h1 : ‖(1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 := by simp
  unfold traceless
  calc ‖O - (O.trace / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖
      ≤ ‖O‖ + ‖(O.trace / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := by
        apply add_le_add hO
        rw [norm_smul]
        calc ‖O.trace / ((2 ^ n : ℕ) : ℂ)‖ * ‖(1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖
            ≤ 1 * 1 := by
              apply mul_le_mul _ h1 (norm_nonneg _) zero_le_one
              rw [norm_div, Complex.norm_natCast]; push_cast; exact hq
          _ = 1 := one_mul 1
    _ = 2 := by norm_num

end opnorm

lemma traceless_herm {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    (traceless O).IsHermitian := by
  unfold traceless
  have hreal : star (O.trace / (d : ℂ)) = O.trace / (d : ℂ) := by
    rw [star_div₀, ← Matrix.trace_conjTranspose, hO.eq]
    simp
  apply Matrix.IsHermitian.sub hO
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hreal]

lemma traceless_trace {d : ℕ} (hd : 0 < d) (O : Matrix (Fin d) (Fin d) ℂ) : (traceless O).trace = 0 := by
  unfold traceless
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

lemma obsMoment_split {n : ℕ} (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : ρ.IsHermitian)
    (hO : O.IsHermitian) (k : ℕ) :
    obsMoment O ρ k = obsMoment (traceless O) ρ k + O.trace.re * moment ρ k / (2 ^ n : ℝ) := by
  unfold obsMoment traceless moment
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have htrO : O.trace = ((O.trace.re : ℝ) : ℂ) := by
    have h2 : star O.trace = O.trace := by rw [← Matrix.trace_conjTranspose, hO.eq]
    apply Complex.ext
    · simp
    · have := congrArg Complex.im h2
      simp only [Complex.star_def, Complex.conj_im] at this
      simp only [Complex.ofReal_im]; linarith
  rw [trace_pow_real ρ hρ k, htrO]
  simp only [Complex.sub_re]
  have : ((((O.trace.re : ℝ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) * (((ρ ^ k).trace.re : ℝ) : ℂ)).re =
      O.trace.re * (ρ ^ k).trace.re / (2 ^ n : ℝ) := by
    rw [show ((2 ^ n : ℕ) : ℂ) = (((2 ^ n : ℕ) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast; ring
  rw [this]; simp only [Complex.ofReal_re]; ring

open scoped Matrix.Norms.L2Operator in
theorem main_bound_S10 : ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (η : ℝ) (ph ξh : ℕ → ℝ),
      IsDensity ρ → O.IsHermitian → opNorm O ≤ 1 → 0 < η → η < 1 →
      (∀ k ∈ Finset.Icc 2 t, |ph k - moment ρ k| ≤ η) →
      (∀ k ∈ Finset.Icc 1 t, |ξh k - xi ρ (traceless O) k| ≤ η) →
      ∀ k ∈ Finset.Icc 1 t,
        |invXi 0 (fun k => if k = 1 then 1 else ph k) ξh k - obsMoment (traceless O) ρ k| ≤ C * η := by
  intro t
  induction t with
  | zero => exact ⟨0, le_rfl, fun n ρ O η ph ξh _ _ _ _ _ _ _ k hk => by
      simp only [Finset.mem_Icc] at hk; omega⟩
  | succ t ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set M : ℝ := 2 with hMdef
    set K : ℝ := ((t + 1 : ℕ) + 1 : ℝ) * (1 + (C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2)) with hKdef
    refine ⟨max C K, le_max_of_le_left hC0, ?_⟩
    intro n ρ O η ph ξh hρ hO hO1 hη0 hη1 hph hξ k hk
    have hk' := Finset.mem_Icc.1 hk
    have hph' : ∀ k ∈ Finset.Icc 2 t, |ph k - moment ρ k| ≤ η := fun k hk2 => by
      apply hph; simp only [Finset.mem_Icc] at hk2 ⊢; omega
    have hξ' : ∀ k ∈ Finset.Icc 1 t, |ξh k - xi ρ (traceless O) k| ≤ η := fun k hk2 => by
      apply hξ; simp only [Finset.mem_Icc] at hk2 ⊢; omega
    by_cases hkt : k ≤ t
    · exact (hC n ρ O η ph ξh hρ hO hO1 hη0 hη1 hph' hξ' k (by simp only [Finset.mem_Icc]; omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le)
    · have hk1 : k = t + 1 := by omega
      subst hk1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0.le)
      set pf : ℕ → ℝ := fun k => if k = 1 then 1 else ph k with hpf
      set O₀ := traceless O with hO₀
      have hO₀H : O₀.IsHermitian := traceless_herm O hO
      have hO₀tr : O₀.trace = 0 := traceless_trace (by positivity) O
      have hO₀n : ‖O₀‖ ≤ 2 := (traceless_norm_le O hO1).1
      have hδ0 : 0 ≤ η := hη0.le
      have hM1 : 1 ≤ M := by rw [hMdef]; norm_num
      have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
      have ho0 : obsMoment O₀ ρ 0 = 0 := by unfold obsMoment; simp [hO₀tr]
      set F := (Finset.univ : Finset (Equiv.Perm (Fin (t + 1 + 1)))).filter
        (fun π : Equiv.Perm (Fin (t + 1 + 1)) => Function.minimalPeriod π (Fin.last (t + 1)) ≠ t + 1 + 1)
        with hF
      have hper : ∀ π ∈ F,
          |obsCycWeight (fun j => if j < t + 1 then invXi 0 pf ξh j else 0) pf π -
            obsCycWeight (fun j => if j < t + 1 then obsMoment O₀ ρ j else 0) (moment ρ) π| ≤
          (C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η := by
        intro π hπ
        have hπ' := (Finset.mem_filter.1 hπ).2
        have hle : Function.minimalPeriod π (Fin.last (t + 1)) ≤ t + 1 + 1 := by
          have := Function.minimalPeriod_le_card (f := π) (x := Fin.last (t + 1)); simpa using this
        have hct : π.cycleType ≠ {t + 1 + 1} := fun h => hπ' (period_of_cycleType π h)
        set ℓ := Function.minimalPeriod π (Fin.last (t + 1)) with hℓ
        have hlt : ℓ - 1 < t + 1 := by omega
        unfold obsCycWeight
        rw [← hℓ]
        simp only [hlt, if_true, hpf, if_pos rfl, hm1, one_pow, mul_one]
        -- the o-factor
        have hodiff : |invXi 0 pf ξh (ℓ - 1) - obsMoment O₀ ρ (ℓ - 1)| ≤ C * η := by
          rcases Nat.eq_zero_or_pos (ℓ - 1) with h0 | h0
          · rw [h0, invXi_zero, ho0, sub_self, abs_zero]; positivity
          · exact hC n ρ O η ph ξh hρ hO hO1 hη0 hη1 hph' hξ' (ℓ - 1)
              (by simp only [Finset.mem_Icc]; omega)
        have hobd : |obsMoment O₀ ρ (ℓ - 1)| ≤ 2 := by
          rcases Nat.eq_zero_or_pos (ℓ - 1) with h0 | h0
          · rw [h0, ho0, abs_zero]; norm_num
          · exact (obsMoment_opNorm_bound ρ O₀ hρ (ℓ - 1) h0).trans hO₀n
        -- the p-factors
        have hmem : ∀ c ∈ π.cycleType.erase ℓ, 2 ≤ c ∧ c ≤ t + 1 := by
          intro c hc
          have hc' := Multiset.mem_of_mem_erase hc
          exact ⟨Equiv.Perm.two_le_of_mem_cycleType hc',
            by have := mem_cycleType_lt π hct c hc'; omega⟩
        have hab : ∀ c ∈ π.cycleType.erase ℓ,
            |(fun k => if k = 1 then 1 else ph k) c - moment ρ c| ≤ η := by
          intro c hc
          obtain ⟨h2, h3⟩ := hmem c hc
          simp only [show c ≠ 1 by omega, if_false]
          exact hph c (by simp only [Finset.mem_Icc]; omega)
        have hb : ∀ c ∈ π.cycleType.erase ℓ, |moment ρ c| ≤ 1 := by
          intro c hc
          exact moment_abs_le ρ hρ c (by have := (hmem c hc).1; omega)
        have ha : ∀ c ∈ π.cycleType.erase ℓ, |(fun k => if k = 1 then 1 else ph k) c| ≤ M := by
          intro c hc
          have h1 := hab c hc
          have h2 := hb c hc
          have : |(fun k => if k = 1 then 1 else ph k) c| ≤
              |(fun k => if k = 1 then 1 else ph k) c - moment ρ c| + |moment ρ c| := by
            have := abs_add_le ((fun k => if k = 1 then 1 else ph k) c - moment ρ c) (moment ρ c)
            simpa using this
          rw [hMdef]; linarith
        obtain ⟨hPa, hPd⟩ := multiset_prod_diff (π.cycleType.erase ℓ) _ _ η M hM1 hδ0
          hab ha hb
        have hcard : (π.cycleType.erase ℓ).card ≤ t + 2 := by
          have h1 := Multiset.card_erase_le (a := ℓ) (s := π.cycleType)
          have h2 := card_cycleType_le π
          omega
        set Pa := ((π.cycleType.erase ℓ).map (fun k => if k = 1 then 1 else ph k)).prod with hPa_def
        set Pb := ((π.cycleType.erase ℓ).map (moment ρ)).prod with hPb_def
        set oa := invXi 0 pf ξh (ℓ - 1)
        set ob := obsMoment O₀ ρ (ℓ - 1)
        have hMp : M ^ (π.cycleType.erase ℓ).card ≤ M ^ (t + 2) := pow_le_pow_right₀ hM1 hcard
        have hPa' : |Pa| ≤ M ^ (t + 2) := hPa.trans hMp
        have hPd' : |Pa - Pb| ≤ ((t + 1 : ℕ) + 1 : ℝ) * M ^ (t + 2) * η := by
          refine hPd.trans ?_
          apply mul_le_mul_of_nonneg_right _ hδ0
          apply mul_le_mul (by exact_mod_cast hcard) hMp (by positivity) (by positivity)
        have hdecomp : oa * Pa - ob * Pb = (oa - ob) * Pa + ob * (Pa - Pb) := by ring
        rw [hdecomp]
        calc |(oa - ob) * Pa + ob * (Pa - Pb)| ≤ |oa - ob| * |Pa| + |ob| * |Pa - Pb| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (C * η) * M ^ (t + 2) + 2 *
                (((t + 1 : ℕ) + 1 : ℝ) * M ^ (t + 2) * η) := by
              apply add_le_add
              · exact mul_le_mul hodiff hPa' (abs_nonneg _) (by positivity)
              · exact mul_le_mul hobd hPd' (abs_nonneg _) (by norm_num)
          _ = (C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η := by ring
      have hsum : |∑ π ∈ F, (obsCycWeight (fun j => if j < t + 1 then invXi 0 pf ξh j else 0) pf π -
            obsCycWeight (fun j => if j < t + 1 then obsMoment O₀ ρ j else 0) (moment ρ) π)| ≤
          ((t + 1 + 1).factorial : ℝ) * ((C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum hper).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : F.card ≤ (t + 1 + 1).factorial := by
          calc F.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin (t + 1 + 1)))).card :=
                Finset.card_filter_le _ _
            _ = (t + 1 + 1).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact_mod_cast this
      rw [invXi_pos _ _ _ (t + 1) (by omega), inv_identity_obs ρ O₀ hρ hO₀H (t + 1) (by omega)]
      have hfac : (0 : ℝ) < ((t + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hdiff : ((((t + 1 : ℕ) : ℝ) + 1) * (ξh (t + 1) - (((t + 1 + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, obsCycWeight (fun j => if j < t + 1 then invXi 0 pf ξh j else 0) pf π)) -
          ((((t + 1 : ℕ) : ℝ) + 1) * (xi ρ O₀ (t + 1) - (((t + 1 + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, obsCycWeight (fun j => if j < t + 1 then obsMoment O₀ ρ j else 0) (moment ρ) π)) =
          (((t + 1 : ℕ) : ℝ) + 1) * ((ξh (t + 1) - xi ρ O₀ (t + 1)) - (((t + 1 + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, (obsCycWeight (fun j => if j < t + 1 then invXi 0 pf ξh j else 0) pf π -
            obsCycWeight (fun j => if j < t + 1 then obsMoment O₀ ρ j else 0) (moment ρ) π)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
      have hz := hξ (t + 1) (by simp only [Finset.mem_Icc]; omega)
      have hterm : |(ξh (t + 1) - xi ρ O₀ (t + 1)) - (((t + 1 + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, (obsCycWeight (fun j => if j < t + 1 then invXi 0 pf ξh j else 0) pf π -
            obsCycWeight (fun j => if j < t + 1 then obsMoment O₀ ρ j else 0) (moment ρ) π)| ≤
          η + (C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η := by
        refine (abs_sub _ _).trans (add_le_add hz ?_)
        rw [abs_mul, abs_of_pos (inv_pos.2 hfac)]
        calc (((t + 1 + 1).factorial : ℝ))⁻¹ * |∑ π ∈ F, _|
            ≤ (((t + 1 + 1).factorial : ℝ))⁻¹ * (((t + 1 + 1).factorial : ℝ) *
                ((C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η := by field_simp
      calc (((t + 1 : ℕ) : ℝ) + 1) * |(ξh (t + 1) - xi ρ O₀ (t + 1)) - (((t + 1 + 1).factorial : ℝ))⁻¹ *
            ∑ π ∈ F, (obsCycWeight (fun j => if j < t + 1 then invXi 0 pf ξh j else 0) pf π -
              obsCycWeight (fun j => if j < t + 1 then obsMoment O₀ ρ j else 0) (moment ρ) π)|
          ≤ (((t + 1 : ℕ) : ℝ) + 1) * (η + (C + 2 * ((t + 1 : ℕ) + 1 : ℝ)) * M ^ (t + 2) * η) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = K * η := by rw [hKdef]; ring

end S10Aux

open S10Aux

theorem solution (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (η : ℝ) (ph ξh : ℕ → ℝ),
      IsDensity ρ → O.IsHermitian → opNorm O ≤ 1 → 0 < η → η < 1 →
      (∀ k ∈ Finset.Icc 2 t, |ph k - moment ρ k| ≤ η) →
      (∀ k ∈ Finset.Icc 1 t, |ξh k - xi ρ (traceless O) k| ≤ η) →
      let pfull : ℕ → ℝ := fun k => if k = 1 then 1 else ph k
      ∀ k ∈ Finset.Icc 1 t,
        |invXi 0 pfull ξh k - obsMoment (traceless O) ρ k| ≤ C * η ∧
        |invXi 0 pfull ξh k + O.trace.re * pfull k / (2 ^ n : ℝ) - obsMoment O ρ k| ≤ C * η := by
  obtain ⟨C, hC0, hC⟩ := main_bound_S10 t
  refine ⟨C + 1, by linarith, fun n ρ O η ph ξh hρ hO hO1 hη0 hη1 hph hξ => ?_⟩
  intro pfull k hk
  have h1 := hC n ρ O η ph ξh hρ hO hO1 hη0 hη1 hph hξ k hk
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) hη0.le), ?_⟩
  have hsplit := obsMoment_split ρ O hρ.1.1 hO k
  have hq : |O.trace.re| / (2 ^ n : ℝ) ≤ 1 := by
    have h2 := (traceless_norm_le O hO1).2
    have h3 : |O.trace.re| ≤ ‖O.trace‖ := Complex.abs_re_le_norm _
    have hd : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc |O.trace.re| / (2 ^ n : ℝ) ≤ ‖O.trace‖ / (2 ^ n : ℝ) := div_le_div_of_nonneg_right h3 hd.le
      _ ≤ 1 := h2
  have hpk : |pfull k - moment ρ k| ≤ η := by
    have hk' := Finset.mem_Icc.1 hk
    simp only [pfull]
    by_cases hk1 : k = 1
    · subst hk1; simp only [if_true]
      have : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
      rw [this, sub_self, abs_zero]; exact hη0.le
    · rw [if_neg hk1]; exact hph k (by simp only [Finset.mem_Icc]; omega)
  have hd : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hdecomp : invXi 0 pfull ξh k + O.trace.re * pfull k / (2 ^ n : ℝ) - obsMoment O ρ k =
      (invXi 0 pfull ξh k - obsMoment (traceless O) ρ k) +
        (O.trace.re / (2 ^ n : ℝ)) * (pfull k - moment ρ k) := by
    rw [hsplit]; field_simp; ring
  rw [hdecomp]
  calc |(invXi 0 pfull ξh k - obsMoment (traceless O) ρ k) +
        (O.trace.re / (2 ^ n : ℝ)) * (pfull k - moment ρ k)|
      ≤ |invXi 0 pfull ξh k - obsMoment (traceless O) ρ k| +
          |O.trace.re / (2 ^ n : ℝ)| * |pfull k - moment ρ k| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C * η + 1 * η := by
        apply add_le_add h1
        apply mul_le_mul _ hpk (abs_nonneg _) zero_le_one
        rw [abs_div, abs_of_pos hd]; exact hq
    _ = (C + 1) * η := by ring
