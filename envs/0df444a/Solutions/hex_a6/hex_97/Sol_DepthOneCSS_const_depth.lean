-- Prove2me | solution 1 for DepthOneCSS.const_depth
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:52:30.61843+00:00
-- url     : https://prove2.me/submissions/d642cb96-7a14-4ce4-ab58-d7b18c752b2c

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_8b.hex_47.Def_DepthOneCSS_Circuit
import Theorems.hex_93.hex_7e.Thm_DepthOneCSS_correctable

set_option autoImplicit false
open Finset Matrix Complex
open DepthOneCSS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CDAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `O` acts on `A` only: it vanishes unless the two strings agree off `A`, and otherwise depends
only on their restrictions to `A`. -/
def Loc (A : Finset ι) (O : Op ι) : Prop :=
  (∀ x y : BVec ι, (∃ i, i ∉ A ∧ x i ≠ y i) → O x y = 0) ∧
  (∀ x y x' y' : BVec ι, (∀ i ∈ A, x i = x' i) → (∀ i ∈ A, y i = y' i) →
    (∀ i, i ∉ A → x i = y i) → (∀ i, i ∉ A → x' i = y' i) → O x y = O x' y')

lemma loc_of_supp {A : Finset ι} {O : Op ι} (h : SupportedOn A O) : Loc A O := by
  obtain ⟨OA, hOA⟩ := h
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hx hy hxy hxy' => ?_⟩
  · rw [hOA, if_neg]; push Not; exact ⟨i, hi, hxy⟩
  · rw [hOA, hOA, if_pos hxy, if_pos hxy']
    congr 1
    · funext i; exact hx i.1 i.2
    · funext i; exact hy i.1 i.2

/-- Extension of a string on `A` by zero. -/
def extA (A : Finset ι) (x : {i // i ∈ A} → ZMod 2) : BVec ι :=
  fun i => if h : i ∈ A then x ⟨i, h⟩ else 0

lemma supp_of_loc {A : Finset ι} {O : Op ι} (h : Loc A O) : SupportedOn A O := by
  refine ⟨fun x' y' => O (extA A x') (extA A y'), fun x y => ?_⟩
  split_ifs with hxy
  · apply h.2
    · intro i hi; simp [extA, hi]
    · intro i hi; simp [extA, hi]
    · exact hxy
    · intro i hi; simp [extA, hi]
  · push Not at hxy
    exact h.1 x y hxy

lemma loc_mono {A A' : Finset ι} (hAA : A ⊆ A') {O : Op ι} (h : Loc A O) : Loc A' O := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => h.1 x y ⟨i, fun hA => hi (hAA hA), hxy⟩,
    fun x y x' y' hx hy hxy hxy' => ?_⟩
  by_cases hc : ∀ i, i ∉ A → x i = y i
  · have hc' : ∀ i, i ∉ A → x' i = y' i := by
      intro i hi
      by_cases hi' : i ∈ A'
      · rw [← hx i hi', ← hy i hi']; exact hc i hi
      · exact hxy' i hi'
    exact h.2 x y x' y' (fun i hi => hx i (hAA hi)) (fun i hi => hy i (hAA hi)) hc hc'
  · push Not at hc
    obtain ⟨i, hi, hne⟩ := hc
    rw [h.1 x y ⟨i, hi, hne⟩]
    symm
    apply h.1
    refine ⟨i, hi, ?_⟩
    by_cases hi' : i ∈ A'
    · rw [← hx i hi', ← hy i hi']; exact hne
    · exact absurd (hxy i hi') hne

lemma loc_conjT {A : Finset ι} {O : Op ι} (h : Loc A O) : Loc A Oᴴ := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hx hy hxy hxy' => ?_⟩
  · rw [Matrix.conjTranspose_apply, h.1 y x ⟨i, hi, Ne.symm hxy⟩, star_zero]
  · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      h.2 y x y' x' hy hx (fun i hi => (hxy i hi).symm) (fun i hi => (hxy' i hi).symm)]

lemma loc_mul {A B : Finset ι} {X Y : Op ι} (hX : Loc A X) (hY : Loc B Y) :
    Loc (A ∪ B) (X * Y) := by
  refine ⟨fun x y ⟨i, hi, hxy⟩ => ?_, fun x y x' y' hx hy hxy hxy' => ?_⟩
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    simp only [Finset.mem_union, not_or] at hi
    by_cases hxz : x i = z i
    · rw [hY.1 z y ⟨i, hi.2, fun e => hxy (hxz.trans e)⟩, mul_zero]
    · rw [hX.1 x z ⟨i, hi.1, hxz⟩, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    set d : BVec ι := fun i => if i ∈ A ∪ B then 0 else x' i - x i with hd
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]
    by_cases hz : ∀ i, i ∉ A ∪ B → z i = x i
    · have hzd : ∀ i, i ∈ A ∪ B → (z + d) i = z i := by
        intro i hi
        show z i + d i = z i
        have : d i = 0 := by rw [hd]; exact if_pos hi
        rw [this, add_zero]
      have hzd' : ∀ i, i ∉ A ∪ B → (z + d) i = x' i := by
        intro i hi
        show z i + d i = x' i
        have : d i = x' i - x i := by rw [hd]; exact if_neg hi
        rw [this, hz i hi]
        ring
      congr 1
      · by_cases hc : ∀ i, i ∉ A → x i = z i
        · apply hX.2
          · intro i hi; exact hx i (Finset.mem_union_left _ hi)
          · intro i hi; exact (hzd i (Finset.mem_union_left _ hi)).symm
          · exact hc
          · intro i hi
            by_cases hiB : i ∈ A ∪ B
            · rw [hzd i hiB, ← hx i hiB]; exact hc i hi
            · rw [hzd' i hiB]
        · push Not at hc
          obtain ⟨i, hi, hne⟩ := hc
          rw [hX.1 x z ⟨i, hi, hne⟩]
          symm
          apply hX.1
          refine ⟨i, hi, ?_⟩
          by_cases hiB : i ∈ A ∪ B
          · rw [hzd i hiB, ← hx i hiB]; exact hne
          · exact absurd (hz i hiB).symm hne
      · by_cases hc : ∀ i, i ∉ B → z i = y i
        · apply hY.2
          · intro i hi; exact (hzd i (Finset.mem_union_right _ hi)).symm
          · intro i hi; exact hy i (Finset.mem_union_right _ hi)
          · exact hc
          · intro i hi
            by_cases hiB : i ∈ A ∪ B
            · rw [hzd i hiB, ← hy i hiB]; exact hc i hi
            · rw [hzd' i hiB]; exact hxy' i hiB
        · push Not at hc
          obtain ⟨i, hi, hne⟩ := hc
          rw [hY.1 z y ⟨i, hi, hne⟩]
          symm
          apply hY.1
          refine ⟨i, hi, ?_⟩
          by_cases hiB : i ∈ A ∪ B
          · rw [hzd i hiB, ← hy i hiB]; exact hne
          · exact absurd ((hz i hiB).trans (hxy i hiB)) hne
    · push Not at hz
      obtain ⟨i, hi, hne⟩ := hz
      have hi' := hi
      simp only [Finset.mem_union, not_or] at hi'
      rw [hX.1 x z ⟨i, hi'.1, Ne.symm hne⟩, zero_mul]
      have : (z + d) i ≠ x' i := by
        have hdi : d i = x' i - x i := by rw [hd]; exact if_neg hi
        show z i + d i ≠ x' i
        rw [hdi]
        intro e
        apply hne
        linear_combination e
      rw [hX.1 x' (z + d) ⟨i, hi'.1, Ne.symm this⟩, zero_mul]

lemma loc_comm {A B : Finset ι} {X Y : Op ι} (hX : Loc A X) (hY : Loc B Y) (hAB : Disjoint A B) :
    X * Y = Y * X := by
  ext x y
  by_cases hout : ∃ i, i ∉ A ∪ B ∧ x i ≠ y i
  · rw [(loc_mul hX hY).1 x y hout, (loc_mul hY hX).1 x y
      (by obtain ⟨i, hi, h⟩ := hout; exact ⟨i, by rw [Finset.union_comm]; exact hi, h⟩)]
  push Not at hout
  have hdis : ∀ i, i ∈ A → i ∉ B := fun i hi hiB => Finset.disjoint_left.mp hAB hi hiB
  set z0 : BVec ι := fun i => if i ∈ A then y i else x i with hz0
  set z1 : BVec ι := fun i => if i ∈ B then y i else x i with hz1
  have e1 : (X * Y) x y = X x z0 * Y z0 y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · intro z _ hz
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ z0 i := by
        by_contra h; push Not at h; exact hz (funext h)
      by_cases hiA : i ∈ A
      · have : z i ≠ y i := by simpa [hz0, hiA] using hi
        rw [hY.1 z y ⟨i, hdis i hiA, this⟩, mul_zero]
      · have : x i ≠ z i := by
          intro e; apply hi; simp [hz0, hiA, e]
        rw [hX.1 x z ⟨i, hiA, this⟩, zero_mul]
    · simp
  have e2 : (Y * X) x y = Y x z1 * X z1 y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z1]
    · intro z _ hz
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ z1 i := by
        by_contra h; push Not at h; exact hz (funext h)
      by_cases hiB : i ∈ B
      · have hiA : i ∉ A := fun hiA => hdis i hiA hiB
        have : z i ≠ y i := by simpa [hz1, hiB] using hi
        rw [hX.1 z y ⟨i, hiA, this⟩, mul_zero]
      · have : x i ≠ z i := by
          intro e; apply hi; simp [hz1, hiB, e]
        rw [hY.1 x z ⟨i, hiB, this⟩, zero_mul]
    · simp
  have hXe : X x z0 = X z1 y := by
    apply hX.2
    · intro i hi; simp [hz1, hdis i hi]
    · intro i hi; simp [hz0, hi]
    · intro i hi; simp [hz0, hi]
    · intro i hi
      by_cases hiB : i ∈ B
      · simp [hz1, hiB]
      · simp only [hz1, if_neg hiB]
        exact hout i (by simp [hi, hiB])
  have hYe : Y z0 y = Y x z1 := by
    apply hY.2
    · intro i hi
      have hiA : i ∉ A := fun hiA => hdis i hiA hi
      simp [hz0, hiA]
    · intro i hi; simp [hz1, hi]
    · intro i hi
      by_cases hiA : i ∈ A
      · simp [hz0, hiA]
      · simp only [hz0, if_neg hiA]
        exact hout i (by simp [hi, hiA])
    · intro i hi; simp [hz1, hi]
  rw [e1, e2, hXe, hYe, mul_comm]

/-- The operator `M ⊗ I` with `M` acting on `A`. -/
def extOp (A : Finset ι) (M : Matrix ({i // i ∈ A} → ZMod 2) ({i // i ∈ A} → ZMod 2) ℂ) : Op ι :=
  Matrix.of fun x y => if (∀ i, i ∉ A → x i = y i) then M (fun i => x i.1) (fun i => y i.1) else 0

lemma extOp_mul (A : Finset ι)
    (M N : Matrix ({i // i ∈ A} → ZMod 2) ({i // i ∈ A} → ZMod 2) ℂ) :
    extOp A M * extOp A N = extOp A (M * N) := by
  ext x y
  simp only [extOp, Matrix.mul_apply, Matrix.of_apply]
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => ZMod 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  by_cases hxy : ∀ i, i ∉ A → x i = y i
  · rw [if_pos hxy]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single (fun i => x i.1)]
    · have h1 : ∀ i, i ∉ A → x i = (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => ZMod 2)).symm
          (w, fun i => x i.1) i := by
        intro i hi; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      have h2 : ∀ i, i ∉ A → (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ => ZMod 2)).symm
          (w, fun i => x i.1) i = y i := by
        intro i hi; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hxy i hi]
      rw [if_pos h1, if_pos h2]
      congr 2 <;> funext i <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
    · intro u _ hu
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ x i.1 := by
        by_contra h; push Not at h; exact hu (funext h)
      rw [if_neg, zero_mul]
      intro h
      apply hi
      have := h i.1 i.2
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2] at this
      exact this.symm
    · simp
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero; intro w _
    apply Finset.sum_eq_zero; intro u _
    push Not at hxy
    obtain ⟨i, hi, hne⟩ := hxy
    by_cases hu : u ⟨i, hi⟩ = x i
    · apply mul_eq_zero_of_right
      rw [if_neg]
      intro h
      apply hne
      have := h i hi
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi] at this
      rw [← hu, this]
    · rw [if_neg, zero_mul]
      intro h
      apply hu
      have := h i hi
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi] at this
      exact this.symm

lemma extOp_one (A : Finset ι) : extOp A (1 : Matrix ({i // i ∈ A} → ZMod 2) _ ℂ) = 1 := by
  ext x y
  simp only [extOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso; apply hxy; funext i
      by_cases hi : i ∈ A
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    · rfl
    · rfl

lemma extOp_conjT (A : Finset ι)
    (M : Matrix ({i // i ∈ A} → ZMod 2) ({i // i ∈ A} → ZMod 2) ℂ) :
    (extOp A M)ᴴ = extOp A Mᴴ := by
  ext x y
  simp only [extOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ i, i ∉ A → x i = y i
  · rw [if_pos (fun i hi => (h i hi).symm), if_pos h]
  · rw [if_neg (fun h' => h (fun i hi => (h' i hi).symm)), if_neg h, star_zero]

lemma extOp_unitary (A : Finset ι)
    (M : Matrix ({i // i ∈ A} → ZMod 2) ({i // i ∈ A} → ZMod 2) ℂ)
    (hM : M ∈ Matrix.unitaryGroup _ ℂ) :
    (extOp A M)ᴴ * extOp A M = 1 ∧ extOp A M * (extOp A M)ᴴ = 1 := by
  rw [extOp_conjT, extOp_mul, extOp_mul]
  rw [Matrix.mem_unitaryGroup_iff'] at hM
  have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
  exact ⟨by rw [show Mᴴ * M = 1 from hM, extOp_one], by rw [hM', extOp_one]⟩

lemma loc_extOp (A : Finset ι) (M : Matrix ({i // i ∈ A} → ZMod 2) ({i // i ∈ A} → ZMod 2) ℂ) :
    Loc A (extOp A M) := loc_of_supp ⟨M, fun x y => rfl⟩

lemma gate_op_eq (g : NGate ι) : g.op = extOp g.supp g.U := rfl

/-! ### Part (a): the circuit is a layer on the components -/

section PL

variable {β : Type*} [Fintype β] [DecidableEq β] (B : ι → β)

/-- Strings split along the partition `B`. -/
def splitEquiv : BVec ι ≃ ((c : β) → ({i // B i = c} → ZMod 2)) where
  toFun z := fun c i => z i.1
  invFun W := fun i => W (B i) ⟨i, rfl⟩
  left_inv z := rfl
  right_inv W := by
    funext c i
    obtain ⟨i, hi⟩ := i
    subst hi
    rfl

lemma PL_mul (U V : (c : β) → Matrix ({i // B i = c} → ZMod 2) ({i // B i = c} → ZMod 2) ℂ) :
    partLayer B U * partLayer B V = partLayer B (fun c => U c * V c) := by
  ext x y
  simp only [partLayer, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  simp_rw [← Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (splitEquiv B) _ _ (fun z => rfl)

lemma PL_one : partLayer B (fun _ => (1 : Matrix _ _ ℂ)) = (1 : Op ι) := by
  ext x y
  simp only [partLayer, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ (B i))
    rw [if_neg]
    intro h
    exact hi (congrFun h ⟨i, rfl⟩)

/-- Operators of the form `partLayer B U`. -/
def IsPL (O : Op ι) : Prop := ∃ U : (c : β) → Matrix ({i // B i = c} → ZMod 2)
  ({i // B i = c} → ZMod 2) ℂ, O = partLayer B U

lemma isPL_one : IsPL B (1 : Op ι) := ⟨fun _ => 1, (PL_one B).symm⟩

lemma isPL_mul {O O' : Op ι} (h : IsPL B O) (h' : IsPL B O') : IsPL B (O * O') := by
  obtain ⟨U, rfl⟩ := h
  obtain ⟨V, rfl⟩ := h'
  exact ⟨_, PL_mul B U V⟩

lemma isPL_prod (l : List (Op ι)) (h : ∀ O ∈ l, IsPL B O) : IsPL B l.prod := by
  induction l with
  | nil => exact isPL_one B
  | cons O l ih =>
    rw [List.prod_cons]
    exact isPL_mul B (h O List.mem_cons_self) (ih (fun O' hO' => h O' (List.mem_cons_of_mem _ hO')))

lemma isPL_of_loc (A : Finset ι) (c0 : β) (hA : ∀ i ∈ A, B i = c0) (O : Op ι) (hO : Loc A O) :
    IsPL B O := by
  obtain ⟨OA, hOA⟩ := supp_of_loc hO
  refine ⟨fun c => Matrix.of fun xc yc =>
    if (∀ i : {i // B i = c}, i.1 ∉ A → xc i = yc i) then
      (if h : c = c0 then OA (fun j => xc ⟨j.1, (hA j.1 j.2).trans h.symm⟩)
        (fun j => yc ⟨j.1, (hA j.1 j.2).trans h.symm⟩) else 1) else 0, ?_⟩
  ext x y
  rw [hOA x y]
  simp only [partLayer, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_compl c0]
  by_cases hxy : ∀ i, i ∉ A → x i = y i
  · rw [if_pos hxy, if_pos (show ∀ (i : {i // B i = c0}), i.1 ∉ A → x i.1 = y i.1 from
      fun i hi => hxy i.1 hi), dif_pos rfl]
    rw [Finset.prod_eq_one, mul_one]
    intro c hc
    have hc0 : c ≠ c0 := by simpa using hc
    rw [if_pos (show ∀ (i : {i // B i = c}), i.1 ∉ A → x i.1 = y i.1 from
      fun i hi => hxy i.1 hi), dif_neg hc0]
  · rw [if_neg hxy]
    push Not at hxy
    obtain ⟨i, hi, hne⟩ := hxy
    by_cases hic : B i = c0
    · rw [if_neg, zero_mul]
      push Not
      exact ⟨⟨i, hic⟩, hi, hne⟩
    · rw [Finset.prod_eq_zero (i := B i) (by simp [hic]), mul_zero]
      rw [if_neg]
      push Not
      exact ⟨⟨i, rfl⟩, hi, hne⟩

end PL

lemma reach_of_gate {Δ : ℕ} (C : NCircuit ι Δ) (t : Fin Δ) (g : NGate ι) (hg : g ∈ C t)
    (i j : ι) (hi : i ∈ g.supp) (hj : j ∈ g.supp) : (supportGraph C).Reachable i j := by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simp only [supportGraph, SimpleGraph.fromRel_adj]
    exact ⟨hij, Or.inl ⟨t, g, hg, hi, hj⟩⟩

lemma comp_eq_of_reach {Δ : ℕ} (C : NCircuit ι Δ) (i j : ι)
    (h : (supportGraph C).Reachable i j) : componentOf C i = componentOf C j := by
  ext k
  simp only [componentOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩

lemma partA {Δ : ℕ} (C : NCircuit ι Δ) :
    ∃ U : (c : Finset ι) → Matrix ({i // componentOf C i = c} → ZMod 2)
        ({i // componentOf C i = c} → ZMod 2) ℂ,
      circuitOp C = partLayer (componentOf C) U := by
  have hgate : ∀ t, ∀ g ∈ C t, IsPL (componentOf C) g.op := by
    intro t g hg
    by_cases hne : g.supp.Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      exact isPL_of_loc (componentOf C) g.supp (componentOf C i0)
        (fun j hj => comp_eq_of_reach C j i0 (reach_of_gate C t g hg j i0 hj hi0)) g.op
        (loc_extOp g.supp g.U)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact isPL_of_loc (componentOf C) g.supp ∅ (fun j hj => by rw [hne] at hj; simp at hj) g.op
        (loc_extOp g.supp g.U)
  have hlayer : ∀ t, IsPL (componentOf C) (layerOp (C t)) := by
    intro t
    apply isPL_prod
    intro O hO
    rw [List.mem_map] at hO
    obtain ⟨g, hg, rfl⟩ := hO
    exact hgate t g hg
  apply isPL_prod
  intro O hO
  rw [List.mem_reverse, List.mem_ofFn] at hO
  obtain ⟨t, rfl⟩ := hO
  exact hlayer t

/-! ### Part (d): the light cone of a faulty gate -/

/-- A well-formed layer: unitary gates of width at most `ℓ` with disjoint supports. -/
def LayerWF (ℓ : ℕ) (L : NLayer ι) : Prop :=
  (∀ g ∈ L, g.IsUnitaryGate ∧ g.supp.card ≤ ℓ) ∧ L.Pairwise fun g h => Disjoint g.supp h.supp

/-- The support of the gate of the layer containing `i` (or `{i}`). -/
def nbr : NLayer ι → ι → Finset ι
  | [], i => {i}
  | g :: rest, i => if i ∈ g.supp then g.supp else nbr rest i

lemma nbr_cases (gs : NLayer ι) (i : ι) :
    nbr gs i = {i} ∨ ∃ h ∈ gs, i ∈ h.supp ∧ nbr gs i = h.supp := by
  induction gs with
  | nil => left; rfl
  | cons g rest ih =>
    simp only [nbr]
    split_ifs with hi
    · right; exact ⟨g, List.mem_cons_self, hi, rfl⟩
    · rcases ih with h | ⟨h, hh, hih, he⟩
      · left; exact h
      · right; exact ⟨h, List.mem_cons_of_mem _ hh, hih, he⟩

lemma self_mem_nbr (gs : NLayer ι) (i : ι) : i ∈ nbr gs i := by
  rcases nbr_cases gs i with h | ⟨h, -, hih, he⟩
  · rw [h]; exact Finset.mem_singleton_self i
  · rw [he]; exact hih

lemma nbr_of_not_mem (gs : NLayer ι) (i : ι) (h : ∀ g ∈ gs, i ∉ g.supp) : nbr gs i = {i} := by
  rcases nbr_cases gs i with h' | ⟨g, hg, hig, -⟩
  · exact h'
  · exact absurd hig (h g hg)

lemma nbr_card (ℓ : ℕ) (gs : NLayer ι) (hgs : ∀ g ∈ gs, g.supp.card ≤ ℓ) (i : ι) :
    (nbr gs i).card ≤ max ℓ 1 := by
  rcases nbr_cases gs i with h | ⟨g, hg, -, he⟩
  · rw [h, Finset.card_singleton]; exact le_max_right _ _
  · rw [he]; exact le_trans (hgs g hg) (le_max_left _ _)

lemma layer_unitary (gs : NLayer ι) (hgs : ∀ g ∈ gs, g.IsUnitaryGate) :
    (layerOp gs)ᴴ * layerOp gs = 1 ∧ layerOp gs * (layerOp gs)ᴴ = 1 := by
  induction gs with
  | nil => simp [layerOp]
  | cons g rest ih =>
    have hg := extOp_unitary g.supp g.U (hgs g List.mem_cons_self)
    obtain ⟨ih1, ih2⟩ := ih (fun h hh => hgs h (List.mem_cons_of_mem _ hh))
    have e : layerOp (g :: rest) = g.op * layerOp rest := by simp [layerOp]
    rw [e, gate_op_eq]
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (extOp g.supp g.U)ᴴ,
        hg.1, Matrix.one_mul, ih1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (layerOp rest),
        ih2, Matrix.one_mul, hg.2]

lemma conj_layer (gs : NLayer ι) (hU : ∀ g ∈ gs, g.IsUnitaryGate)
    (hP : gs.Pairwise fun g h => Disjoint g.supp h.supp) (A : Finset ι) (E : Op ι)
    (hE : Loc A E) : Loc (A.biUnion (nbr gs)) (layerOp gs * E * (layerOp gs)ᴴ) := by
  induction gs generalizing A E with
  | nil =>
    have : A.biUnion (nbr []) = A := by
      ext i; simp [nbr]
    simpa [layerOp, this] using hE
  | cons g rest ih =>
    rw [List.pairwise_cons] at hP
    have hUr : ∀ h ∈ rest, h.IsUnitaryGate := fun h hh => hU h (List.mem_cons_of_mem _ hh)
    have IH := ih hUr hP.2 A E hE
    set A1 := A.biUnion (nbr rest) with hA1
    have e : layerOp (g :: rest) * E * (layerOp (g :: rest))ᴴ =
        g.op * (layerOp rest * E * (layerOp rest)ᴴ) * g.opᴴ := by
      simp only [layerOp, List.map_cons, List.prod_cons, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    rw [e]
    have hg := extOp_unitary g.supp g.U (hU g List.mem_cons_self)
    have hgL : Loc g.supp g.op := loc_extOp g.supp g.U
    -- gates of `rest` miss `g`
    have hmiss : ∀ i ∈ g.supp, ∀ h ∈ rest, i ∉ h.supp := by
      intro i hi h hh hih
      exact Finset.disjoint_left.mp (hP.1 h hh) hi hih
    by_cases hdis : Disjoint g.supp A1
    · have hc := loc_comm hgL IH hdis
      have e2 : g.op * (layerOp rest * E * (layerOp rest)ᴴ) * g.opᴴ =
          layerOp rest * E * (layerOp rest)ᴴ := by
        rw [hc, Matrix.mul_assoc, gate_op_eq, hg.2, Matrix.mul_one]
      rw [e2]
      apply loc_mono _ IH
      intro x hx
      rw [hA1, Finset.mem_biUnion] at hx
      obtain ⟨i, hiA, hxi⟩ := hx
      rw [Finset.mem_biUnion]
      refine ⟨i, hiA, ?_⟩
      simp only [nbr]
      split_ifs with hig
      · exfalso
        apply Finset.disjoint_left.mp hdis hig
        rw [hA1, Finset.mem_biUnion]
        exact ⟨i, hiA, self_mem_nbr rest i⟩
      · exact hxi
    · have hL := loc_mul (loc_mul hgL IH) (loc_conjT hgL)
      apply loc_mono _ hL
      rw [Finset.not_disjoint_iff] at hdis
      obtain ⟨j, hjg, hjA1⟩ := hdis
      rw [hA1, Finset.mem_biUnion] at hjA1
      obtain ⟨i0, hi0A, hji0⟩ := hjA1
      have hi0g : i0 ∈ g.supp := by
        rcases nbr_cases rest i0 with h | ⟨h, hh, hih, he⟩
        · rw [h, Finset.mem_singleton] at hji0; rw [← hji0]; exact hjg
        · rw [he] at hji0
          exact absurd hji0 (hmiss j hjg h hh)
      intro x hx
      rw [Finset.mem_biUnion]
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact ⟨i0, hi0A, by simp [nbr, hi0g, hx]⟩
      · rw [hA1, Finset.mem_biUnion] at hx
        obtain ⟨i, hiA, hxi⟩ := hx
        refine ⟨i, hiA, ?_⟩
        simp only [nbr]
        split_ifs with hig
        · rw [nbr_of_not_mem rest i (hmiss i hig), Finset.mem_singleton] at hxi
          rw [hxi]; exact hig
        · exact hxi
      · exact ⟨i0, hi0A, by simp [nbr, hi0g, hx]⟩

lemma card_biUnion_nbr (ℓ : ℕ) (gs : NLayer ι) (hgs : ∀ g ∈ gs, g.supp.card ≤ ℓ) (A : Finset ι) :
    (A.biUnion (nbr gs)).card ≤ A.card * max ℓ 1 := by
  calc (A.biUnion (nbr gs)).card ≤ ∑ i ∈ A, (nbr gs i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, max ℓ 1 := Finset.sum_le_sum (fun i _ => nbr_card ℓ gs hgs i)
    _ = A.card * max ℓ 1 := by rw [Finset.sum_const, smul_eq_mul]

/-- The operator of a list of layers, the first layer acting first. -/
def cOp (ls : List (NLayer ι)) : Op ι := (ls.map layerOp).reverse.prod

lemma cOp_cons (L : NLayer ι) (ls : List (NLayer ι)) : cOp (L :: ls) = cOp ls * layerOp L := by
  simp [cOp]

lemma light_cone (ℓ : ℕ) (ls : List (NLayer ι)) (hls : ∀ L ∈ ls, LayerWF ℓ L) :
    ∀ (A : Finset ι) (E : Op ι), Loc A E →
      ∃ A' : Finset ι, A'.card ≤ A.card * max ℓ 1 ^ ls.length ∧
        Loc A' (cOp ls * E * (cOp ls)ᴴ) := by
  induction ls with
  | nil =>
    intro A E hE
    exact ⟨A, by simp, by simpa [cOp] using hE⟩
  | cons L rest ih =>
    intro A E hE
    have hL := hls L List.mem_cons_self
    have h1 := conj_layer L (fun g hg => (hL.1 g hg).1) hL.2 A E hE
    obtain ⟨A', hcard, hloc⟩ := ih (fun L' hL' => hls L' (List.mem_cons_of_mem _ hL')) _ _ h1
    refine ⟨A', ?_, ?_⟩
    · calc A'.card ≤ (A.biUnion (nbr L)).card * max ℓ 1 ^ rest.length := hcard
        _ ≤ (A.card * max ℓ 1) * max ℓ 1 ^ rest.length := by
            gcongr; exact card_biUnion_nbr ℓ L (fun g hg => (hL.1 g hg).2) A
        _ = A.card * max ℓ 1 ^ (L :: rest).length := by
            rw [List.length_cons, pow_succ]; ring
    · have e : cOp (L :: rest) * E * (cOp (L :: rest))ᴴ =
          cOp rest * (layerOp L * E * (layerOp L)ᴴ) * (cOp rest)ᴴ := by
        simp only [cOp_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [e]; exact hloc

lemma layerOp_split (pre suf : NLayer ι) (h : NGate ι) :
    layerOp (pre ++ h :: suf) = layerOp pre * h.op * layerOp suf := by
  simp [layerOp, List.map_append, List.prod_append, Matrix.mul_assoc]

lemma faulty_layer (ℓ : ℕ) (L : NLayer ι) (hL : LayerWF ℓ L) (k : ℕ) (hk : k < L.length)
    (g' : NGate ι) (hg' : g'.supp = (L[k]'hk).supp) (hU' : g'.IsUnitaryGate) :
    Loc (L[k]'hk).supp (layerOp (L.set k g') * (layerOp L)ᴴ) := by
  set g := L[k]'hk with hgdef
  have hsplit : L = L.take k ++ g :: L.drop (k + 1) := by
    rw [hgdef, List.getElem_cons_drop_succ_eq_drop, List.take_append_drop]
  have hset : L.set k g' = L.take k ++ g' :: L.drop (k + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos hk]
  set pre := L.take k
  set suf := L.drop (k + 1)
  have hmem : ∀ h ∈ pre ++ g :: suf, h ∈ L := fun h hh => by rw [← hsplit] at hh; exact hh
  have hPa : (pre ++ g :: suf).Pairwise fun g h => Disjoint g.supp h.supp := by
    rw [← hsplit]; exact hL.2
  rw [List.pairwise_append] at hPa
  have hpreU : ∀ h ∈ pre, h.IsUnitaryGate :=
    fun h hh => (hL.1 h (hmem h (List.mem_append_left _ hh))).1
  have hsufU : ∀ h ∈ suf, h.IsUnitaryGate :=
    fun h hh => (hL.1 h (hmem h (List.mem_append_right _ (List.mem_cons_of_mem _ hh)))).1
  have hS := layer_unitary suf hsufU
  have e : layerOp (L.set k g') * (layerOp L)ᴴ =
      layerOp pre * (g'.op * g.opᴴ) * (layerOp pre)ᴴ := by
    rw [hset]
    conv_lhs => rw [hsplit]
    rw [layerOp_split, layerOp_split]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (layerOp suf) (layerOp suf)ᴴ, hS.2, Matrix.one_mul]
  rw [e]
  have hF : Loc g.supp (g'.op * g.opᴴ) := by
    have := loc_mul (loc_extOp g'.supp g'.U) (loc_conjT (loc_extOp g.supp g.U))
    exact loc_mono (by rw [hg', Finset.union_self]) this
  have h1 := conj_layer pre hpreU hPa.1 g.supp _ hF
  have hb : g.supp.biUnion (nbr pre) = g.supp := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      rw [nbr_of_not_mem pre i (fun h hh hih =>
        Finset.disjoint_left.mp (hPa.2.2 h hh g List.mem_cons_self) hih hi),
        Finset.mem_singleton] at hx
      rw [hx]; exact hi
    · intro hx; exact ⟨x, hx, self_mem_nbr pre x⟩
  rw [hb] at h1
  exact h1

lemma faulty_list (ℓ : ℕ) : ∀ (ls : List (NLayer ι)), (∀ L ∈ ls, LayerWF ℓ L) →
    ∀ (t : ℕ) (ht : t < ls.length) (k : ℕ) (hk : k < (ls[t]'ht).length) (g' : NGate ι),
      g'.supp = ((ls[t]'ht)[k]'hk).supp → g'.IsUnitaryGate →
      ∃ A : Finset ι, A.card ≤ ℓ * max ℓ 1 ^ (ls.length - 1 - t) ∧
        Loc A (cOp (ls.set t ((ls[t]'ht).set k g')) * (cOp ls)ᴴ) := by
  intro ls
  induction ls with
  | nil => intro _ t ht; simp at ht
  | cons L rest ih =>
    intro hls t ht k hk g' hg' hU'
    cases t with
    | zero =>
      have hL := hls L List.mem_cons_self
      simp only [List.getElem_cons_zero] at hk hg' ⊢
      have hF := faulty_layer ℓ L hL k hk g' hg' hU'
      obtain ⟨A', hcard, hloc⟩ := light_cone ℓ rest
        (fun L' hL' => hls L' (List.mem_cons_of_mem _ hL')) _ _ hF
      refine ⟨A', ?_, ?_⟩
      · calc A'.card ≤ (L[k]'hk).supp.card * max ℓ 1 ^ rest.length := hcard
          _ ≤ ℓ * max ℓ 1 ^ rest.length := by
              gcongr; exact (hL.1 _ (List.getElem_mem hk)).2
          _ = ℓ * max ℓ 1 ^ ((L :: rest).length - 1 - 0) := by simp
      · have e : cOp ((L :: rest).set 0 (L.set k g')) * (cOp (L :: rest))ᴴ =
            cOp rest * (layerOp (L.set k g') * (layerOp L)ᴴ) * (cOp rest)ᴴ := by
          simp only [List.set_cons_zero, cOp_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [e]; exact hloc
    | succ t' =>
      have ht' : t' < rest.length := by simpa using ht
      simp only [List.getElem_cons_succ] at hk hg' ⊢
      obtain ⟨A, hcard, hloc⟩ := ih (fun L' hL' => hls L' (List.mem_cons_of_mem _ hL')) t' ht'
        k hk g' hg' hU'
      refine ⟨A, ?_, ?_⟩
      · calc A.card ≤ ℓ * max ℓ 1 ^ (rest.length - 1 - t') := hcard
          _ = ℓ * max ℓ 1 ^ ((L :: rest).length - 1 - (t' + 1)) := by
              congr 2; simp; omega
      · have hL := hls L List.mem_cons_self
        have hU := layer_unitary L (fun g hg => (hL.1 g hg).1)
        have e : cOp ((L :: rest).set (t' + 1) ((rest[t']'ht').set k g')) * (cOp (L :: rest))ᴴ =
            cOp (rest.set t' ((rest[t']'ht').set k g')) * (cOp rest)ᴴ := by
          simp only [List.set_cons_succ, cOp_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (layerOp L) (layerOp L)ᴴ, hU.2, Matrix.one_mul]
        rw [e]; exact hloc

lemma ofFn_update {α : Type*} {Δ : ℕ} (f : Fin Δ → α) (t : Fin Δ) (a : α) :
    List.ofFn (Function.update f t a) = (List.ofFn f).set t a := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases hn : t.val = n
    · rw [if_pos hn]
      have : (⟨n, by simpa using h1⟩ : Fin Δ) = t := Fin.ext hn.symm
      rw [this, Function.update_self]
    · rw [if_neg hn, Function.update_of_ne]
      intro e; apply hn; rw [← e]

lemma circuitOp_eq {Δ : ℕ} (C : NCircuit ι Δ) : circuitOp C = cOp (List.ofFn C) := by
  simp only [circuitOp, cOp, List.map_ofFn]
  rfl

lemma partD {Δ ℓ : ℕ} (C : NCircuit ι Δ) (hC : C.IsWellFormed ℓ) (t : Fin Δ) (k : ℕ)
    (hk : k < (C t).length) (g' : NGate ι) (hs : g'.supp = ((C t)[k]'hk).supp)
    (hU : g'.IsUnitaryGate) :
    ∃ A : Finset ι, A.card ≤ ℓ ^ Δ ∧
      SupportedOn A (circuitOp (C.replaceGate t k g') * (circuitOp C)ᴴ) := by
  have hls : ∀ L ∈ List.ofFn C, LayerWF ℓ L := by
    intro L hL
    rw [List.mem_ofFn] at hL
    obtain ⟨s, rfl⟩ := hL
    exact hC s
  have ht : t.val < (List.ofFn C).length := by simp
  have hget : (List.ofFn C)[t.val]'ht = C t := by simp
  have hk' : k < ((List.ofFn C)[t.val]'ht).length := by rw [hget]; exact hk
  have hs' : g'.supp = (((List.ofFn C)[t.val]'ht)[k]'hk').supp := by
    rw [hs]; congr 1; simp
  obtain ⟨A, hcard, hloc⟩ := faulty_list ℓ (List.ofFn C) hls t.val ht k hk' g' hs' hU
  refine ⟨A, ?_, ?_⟩
  · calc A.card ≤ ℓ * max ℓ 1 ^ ((List.ofFn C).length - 1 - t.val) := hcard
      _ ≤ ℓ ^ Δ := by
          rw [List.length_ofFn]
          rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
          · rw [h0, zero_mul]; exact Nat.zero_le _
          · have hm : max ℓ 1 = ℓ := max_eq_left hpos
            rw [hm, ← pow_succ']
            exact Nat.pow_le_pow_right hpos (by omega)
  · apply supp_of_loc
    rw [circuitOp_eq, circuitOp_eq, NCircuit.replaceGate, ofFn_update, ← hget]
    exact hloc

/-! ### Parts (b), (c), (e) -/

lemma dist_le_supp (Q : CSSCode ι) (a b : BVec ι) (h : Q.IsNontrivialLogical a b) :
    Q.dist ≤ ((pauliSupp a b).card : ℕ∞) := by
  obtain ⟨ha, hb, hn⟩ := h
  by_cases haX : a ∈ Q.SX
  · have hbZ : b ∉ Q.SZ := fun hbZ => hn ⟨haX, hbZ⟩
    have hLZ : b ∈ Q.LZ := ⟨hb, hbZ⟩
    calc Q.dist ≤ Q.dZ := min_le_right _ _
      _ ≤ (wt b : ℕ∞) := iInf₂_le b hLZ
      _ ≤ _ := by
          rw [Nat.cast_le]
          apply Finset.card_le_card
          intro i hi
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [pauliSupp, hi]
  · have hLX : a ∈ Q.LX := ⟨ha, haX⟩
    calc Q.dist ≤ Q.dX := min_le_left _ _
      _ ≤ (wt a : ℕ∞) := iInf₂_le a hLX
      _ ≤ _ := by
          rw [Nat.cast_le]
          apply Finset.card_le_card
          intro i hi
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [pauliSupp, hi]

lemma KL_mono (Q : CSSCode ι) {e1 e2 : Set (Op ι)} (h : e1 ⊆ e2) (hK : KLCorrectable Q e2) :
    KLCorrectable Q e1 := fun E hE F hF => hK E (h hE) F (h hF)

lemma partC {Δ : ℕ} (C : NCircuit ι Δ) (Q : CSSCode ι) (hQ : Q.IsValid) :
    KLCorrectable Q (errorsOnParts (componentOf C) 1) ↔ 3 ≤ Q.partDist (componentOf C) := by
  have := (DepthOneCSS.correctable Q hQ (componentOf C)).1 1
  rw [this]
  norm_num

lemma partB {Δ : ℕ} (C : NCircuit ι Δ) (Q : CSSCode ι) (hQ : Q.IsValid)
    (hd : ((2 * effWidth C + 1 : ℕ) : ℕ∞) ≤ Q.dist) :
    KLCorrectable Q (errorsOnParts (componentOf C) 1) := by
  rw [partC C Q hQ]
  unfold CSSCode.partDist
  apply le_iInf₂
  rintro ⟨a, b⟩ hp
  simp only [Set.mem_setOf_eq] at hp
  by_contra hlt
  push Not at hlt
  have hle : CSSCode.partsMet (componentOf C) (pauliSupp a b) ≤ 2 := by
    have : (CSSCode.partsMet (componentOf C) (pauliSupp a b) : ℕ∞) < 3 := hlt
    have h3 : ((3 : ℕ) : ℕ∞) = 3 := rfl
    rw [← h3, Nat.cast_lt] at this
    omega
  have hcard : (pauliSupp a b).card ≤ effWidth C * CSSCode.partsMet (componentOf C) (pauliSupp a b) := by
    apply Finset.card_le_mul_card_image
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨i0, -, rfl⟩ := hc
    calc ((pauliSupp a b).filter fun x => componentOf C x = componentOf C i0).card
        ≤ (componentOf C i0).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          rw [← hx.2]
          simp [componentOf]
      _ ≤ effWidth C := Finset.le_sup (f := fun i => (componentOf C i).card) (Finset.mem_univ i0)
  have h1 := dist_le_supp Q a b hp
  have h2 : (pauliSupp a b).card ≤ 2 * effWidth C := by
    calc (pauliSupp a b).card ≤ effWidth C * CSSCode.partsMet (componentOf C) (pauliSupp a b) := hcard
      _ ≤ effWidth C * 2 := Nat.mul_le_mul_left _ hle
      _ = 2 * effWidth C := by ring
  have h3 : ((2 * effWidth C + 1 : ℕ) : ℕ∞) ≤ ((pauliSupp a b).card : ℕ∞) := le_trans hd h1
  rw [Nat.cast_le] at h3
  omega

lemma partE {Δ ℓ : ℕ} (C : NCircuit ι Δ) (hC : C.IsWellFormed ℓ) (Q : CSSCode ι)
    (hQ : Q.IsValid) (hd : ((2 * ℓ ^ Δ + 1 : ℕ) : ℕ∞) ≤ Q.dist) :
    KLCorrectable Q {E | ∃ (t : Fin Δ) (k : ℕ) (hk : k < (C t).length) (g' : NGate ι),
      g'.supp = ((C t)[k]'hk).supp ∧ g'.IsUnitaryGate ∧
      E = circuitOp (C.replaceGate t k g') * (circuitOp C)ᴴ} := by
  have hpd : Q.dist ≤ Q.partDist id := by
    unfold CSSCode.partDist
    apply le_iInf₂
    rintro ⟨a, b⟩ hp
    simp only [Set.mem_setOf_eq] at hp
    have := dist_le_supp Q a b hp
    simpa [CSSCode.partsMet] using this
  have hK : KLCorrectable Q (errorsOnParts (id : ι → ι) (ℓ ^ Δ)) :=
    ((DepthOneCSS.correctable Q hQ (id : ι → ι)).1 (ℓ ^ Δ)).mpr (le_trans hd hpd)
  apply KL_mono Q _ hK
  rintro E ⟨t, k, hk, g', hs, hU, rfl⟩
  obtain ⟨A, hcard, hsupp⟩ := partD C hC t k hk g' hs hU
  refine ⟨A, hcard, ?_⟩
  have : (Finset.univ.filter fun i => (id i : ι) ∈ A) = A := by ext i; simp
  rw [this]
  exact hsupp

end CDAux

open CDAux in
/-- Constant-depth circuits (Appendix A 4, p. 17). Let `C` be a circuit of `Δ` layers of disjoint
unitary native gates of width at most `ℓ`, and `Q` a CSS code.
(a) `C` equals one depth-one layer whose gate supports are the connected components of the union
of its gate supports (the merged native gate on a component is the restriction of the circuit).
(b) One arbitrary faulty merged gate is correctable when `d ≥ 2 ℓ_eff + 1`, `ℓ_eff` the size of the
largest component, and (c) in general exactly when the partition into components has
`d_part ≥ 3`.
(d) A fault of one original gate (the gate replaced by an arbitrary unitary on its support)
multiplies the circuit by an error supported on at most `ℓ^Δ` qubits (its forward light cone), so
(e) such faults are correctable when `d ≥ 2 ℓ^Δ + 1`. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {Δ ℓ : ℕ} (C : NCircuit ι Δ)
    (hC : C.IsWellFormed ℓ) (Q : CSSCode ι) (hQ : Q.IsValid) :
    (∃ U : (c : Finset ι) → Matrix ({i // componentOf C i = c} → ZMod 2)
        ({i // componentOf C i = c} → ZMod 2) ℂ,
      circuitOp C = partLayer (componentOf C) U) ∧
    (((2 * effWidth C + 1 : ℕ) : ℕ∞) ≤ Q.dist →
      KLCorrectable Q (errorsOnParts (componentOf C) 1)) ∧
    (KLCorrectable Q (errorsOnParts (componentOf C) 1) ↔ 3 ≤ Q.partDist (componentOf C)) ∧
    (∀ (t : Fin Δ) (k : ℕ) (hk : k < (C t).length) (g' : NGate ι),
      g'.supp = ((C t)[k]'hk).supp → g'.IsUnitaryGate →
        ∃ A : Finset ι, A.card ≤ ℓ ^ Δ ∧
          SupportedOn A (circuitOp (C.replaceGate t k g') * (circuitOp C)ᴴ)) ∧
    (((2 * ℓ ^ Δ + 1 : ℕ) : ℕ∞) ≤ Q.dist →
      KLCorrectable Q {E | ∃ (t : Fin Δ) (k : ℕ) (hk : k < (C t).length) (g' : NGate ι),
        g'.supp = ((C t)[k]'hk).supp ∧ g'.IsUnitaryGate ∧
        E = circuitOp (C.replaceGate t k g') * (circuitOp C)ᴴ}) :=
  ⟨partA C, partB C Q hQ, partC C Q hQ, fun t k hk g' hs hU => partD C hC t k hk g' hs hU,
    partE C hC Q hQ⟩
