-- Prove2me | solution 1 for CompPermOracle.proposition_4_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:16.409082+00:00
-- url     : https://prove2.me/submissions/6e647492-10e5-436f-89a4-dcdbfb1daca3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f4.hex_8c.Thm_CompPermOracle_proposition_4_7
import Theorems.hex_b7.hex_03.Thm_CompPermOracle_lemma_4_10
import Theorems.hex_8c.hex_85.Thm_CompPermOracle_lemma_4_6
import Theorems.hex_2d.hex_85.Thm_CompPermOracle_lemma_4_5

open CompPermOracle

set_option autoImplicit false

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31P

lemma ket_apply {X : Type} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  unfold ket; rw [PiLp.single_apply]

lemma ketBra_apply {X Y : Type} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  unfold ketBra
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma inner_ket_left {X : Type} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  unfold ket; rw [EuclideanSpace.inner_single_left]; simp

lemma ketTensor_apply {A X : Type} (u : Hil A) (v : Hil X) (p : A × X) :
    ketTensor u v p = u p.1 * v p.2 := rfl

lemma sum_apply' {X : Type} {I : Type} (s : Finset I) (f : I → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

lemma expand {X : Type} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x, v x • ket x := by
  ext y
  rw [sum_apply']
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma clm_apply_eq_sum {X Y : Type} [Fintype X] [DecidableEq X]
    (S : Hil X →L[ℂ] Hil Y) (v : Hil X) : S v = ∑ x, v x • S (ket x) := by
  conv_lhs => rw [expand v]
  rw [map_sum]
  simp only [map_smul]

lemma opTensor_apply {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (Φ : Hil (A × X)) (b : B) (y : Y) :
    opTensor S T Φ (b, y) = ∑ p : A × X, Φ p * (S (ket p.1) b * T (ket p.2) y) := by
  unfold opTensor
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [ketBra_apply, inner_ket_left, PiLp.smul_apply, ketTensor_apply, smul_eq_mul]

/-- Slice along the first register: `(sliceL Φ r) a = Φ (a, r)`. -/
noncomputable def sliceL {C R : Type} (Φ : Hil (C × R)) (r : R) : Hil C :=
  WithLp.toLp 2 fun a => Φ (a, r)

lemma opTensor_one_right_apply {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (Φ : Hil (A × X)) (b : B) (y : X) :
    opTensor S (1 : Hil X →L[ℂ] Hil X) Φ (b, y) = S (sliceL Φ y) b := by
  rw [opTensor_apply, clm_apply_eq_sum S (sliceL Φ y), sum_apply', Fintype.sum_prod_type]
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single y]
  · simp [sliceL]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma norm_sq_eq_sum {X : Type} [Fintype X] (v : Hil X) : ‖v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

lemma norm_sq_prod' {C R : Type} [Fintype C] [Fintype R] (Φ : Hil (C × R)) :
    ‖Φ‖ ^ 2 = ∑ r, ‖sliceL Φ r‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [norm_sq_eq_sum]
  rfl

end W31P

namespace W31P
lemma sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]


lemma norm_ket {X : Type} [DecidableEq X] [Fintype X] (x : X) : ‖(ket x : Hil X)‖ = 1 := by
  unfold ket; rw [EuclideanSpace.norm_single]; simp
end W31P

namespace W31P

variable {N : ℕ}

lemma addPair_apply {f : PartialPerm N} {x y : Fin N} (hx : NotInDom f x) (hy : NotInIm f y)
    (u : Fin N) : addPair f x y u = if u = x then some y else f u := by
  unfold addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_self {f : PartialPerm N} {x y : Fin N} (hx : NotInDom f x) (hy : NotInIm f y) :
    addPair f x y x = some y := by
  rw [addPair_apply hx hy]; simp

lemma addPair_ne_of_notInDom {f g : PartialPerm N} {x y : Fin N} (hx : NotInDom f x)
    (hy : NotInIm f y) (hg : NotInDom g x) : addPair f x y ≠ g := by
  intro h
  have h1 := addPair_self hx hy
  rw [h] at h1
  unfold NotInDom at hg
  rw [hg] at h1
  exact absurd h1 (by simp)

lemma addPair_inj {f g : PartialPerm N} {x y y' : Fin N} (hf : NotInDom f x)
    (hy : NotInIm f y) (hg : NotInDom g x) (hy' : NotInIm g y')
    (h : addPair f x y = addPair g x y') : f = g ∧ y = y' := by
  have hfun : ∀ u, addPair f x y u = addPair g x y' u := fun u => by rw [h]
  constructor
  · ext1 u
    by_cases hu : u = x
    · subst hu
      unfold NotInDom at hf hg
      rw [hf, hg]
    · have := hfun u
      rw [addPair_apply hf hy, addPair_apply hg hy', if_neg hu, if_neg hu] at this
      exact this
  · have := hfun x
    rw [addPair_self hf hy, addPair_self hg hy'] at this
    exact Option.some_injective _ this

lemma freeIm_nonempty {f : PartialPerm N} {x : Fin N} (hx : NotInDom f x) :
    (freeIm f).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hall : ∀ y, (f.symm y).isSome := by
    intro y
    by_contra hy
    have : y ∈ freeIm f := by
      unfold freeIm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold NotInIm
      simpa using hy
    rw [hne] at this
    simp at this
  set g : Fin N → Fin N := fun y => (f.symm y).get (hall y) with hg
  have hgspec : ∀ y, f (g y) = some y := by
    intro y
    have : f.symm y = some (g y) := by simp [hg]
    exact (f.inv _ _).mp this
  have hinj : Function.Injective g := by
    intro y y' hyy
    have h1 := hgspec y
    rw [hyy, hgspec y'] at h1
    exact (Option.some_injective _ h1).symm
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj x
  have := hgspec y
  rw [hy] at this
  unfold NotInDom at hx
  rw [hx] at this
  exact absurd this (by simp)

lemma plusState_apply (x : Fin N) (h g : PartialPerm N) :
    plusState x h g = ((Real.sqrt ((freeIm h).card : ℝ))⁻¹ : ℂ) *
      ∑ y ∈ freeIm h, (if g = addPair h x y then 1 else 0) := by
  unfold plusState
  rw [PiLp.smul_apply, sum_apply', smul_eq_mul]
  simp only [ket_apply]

/-- `v_h = |h⟩ − |+_{x,h}⟩`. -/
noncomputable def vh (x : Fin N) (h : PartialPerm N) : Hil (PartialPerm N) :=
  ket h - plusState x h

lemma inner_ket_plus {x : Fin N} {h g : PartialPerm N} (hh : NotInDom h x)
    (hg : NotInDom g x) : inner ℂ (ket g) (plusState x h) = 0 := by
  rw [inner_ket_left, plusState_apply]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y hy
  have hy' : NotInIm h y := by simpa [freeIm] using hy
  rw [if_neg (Ne.symm (addPair_ne_of_notInDom hh hy' hg))]

lemma inner_plus_plus {x : Fin N} {h g : PartialPerm N} (hh : NotInDom h x)
    (hg : NotInDom g x) : inner ℂ (plusState x g) (plusState x h) = if g = h then 1 else 0 := by
  have hket : ∀ a b : PartialPerm N, inner ℂ (ket a : Hil (PartialPerm N)) (ket b) =
      if a = b then 1 else 0 := by
    intro a b; rw [inner_ket_left, ket_apply]
  unfold plusState
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, hket]
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl]
    have hcard : (0 : ℝ) < ((freeIm g).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (freeIm_nonempty hg)
    have hsum : ∑ y ∈ freeIm g, ∑ y' ∈ freeIm g,
        (if addPair g x y = addPair g x y' then (1 : ℂ) else 0) = ((freeIm g).card : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hy' : NotInIm g y := by simpa [freeIm] using hy
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' hy'' hne
        have hy''' : NotInIm g y' := by simpa [freeIm] using hy''
        rw [if_neg]
        intro heq
        exact hne (addPair_inj hg hy' hg hy''' heq).2.symm
      · intro hy0; exact absurd hy hy0
    rw [hsum]
    have hs : ((Real.sqrt ((freeIm g).card : ℝ) : ℂ)) ^ 2 = ((freeIm g).card : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hcard.le]; simp
    have hs0 : ((Real.sqrt ((freeIm g).card : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hcard).ne'
    rw [map_inv₀, Complex.conj_ofReal]
    field_simp
    rw [hs]
  · rw [if_neg hgh]
    rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro y hy
    refine Finset.sum_eq_zero (fun y' hy' => ?_)
    have h1 : NotInIm g y := by simpa [freeIm] using hy
    have h2 : NotInIm h y' := by simpa [freeIm] using hy'
    rw [if_neg]
    intro heq
    exact hgh (addPair_inj hg h1 hh h2 heq).1

lemma inner_vh {x : Fin N} {g h : PartialPerm N} (hg : NotInDom g x) (hh : NotInDom h x) :
    inner ℂ (vh x g) (vh x h) = if g = h then 2 else 0 := by
  unfold vh
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_ket_left, ket_apply,
    inner_ket_plus hh hg, inner_plus_plus hh hg]
  have h3 : inner ℂ (plusState x g) (ket h : Hil (PartialPerm N)) = 0 := by
    rw [← inner_conj_symm, inner_ket_plus hg hh, map_zero]
  rw [h3]
  by_cases hgh : g = h
  · subst hgh; simp; norm_num
  · simp [hgh, Ne.symm hgh]

lemma compressU_apply (x : Fin N) (v : Hil (PartialPerm N)) :
    compressU x v = v - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (vh x h) v • vh x h := by
  unfold compressU
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply]
  rfl

lemma inner_compressU (x : Fin N) (u w : Hil (PartialPerm N)) :
    inner ℂ (compressU x u) (compressU x w) = inner ℂ u w := by
  rw [compressU_apply, compressU_apply]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  have hin : ∀ i ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      ∑ j ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
        (starRingEnd ℂ) (inner ℂ (vh x j) u) * inner ℂ (vh x j) (vh x i) =
        2 * (starRingEnd ℂ) (inner ℂ (vh x i) u) := by
    intro i hi
    have hi' : NotInDom i x := by simpa using hi
    rw [Finset.sum_eq_single i]
    · rw [inner_vh hi' hi', if_pos rfl]; ring
    · intro j hj hji
      have hj' : NotInDom j x := by simpa using hj
      rw [inner_vh hj' hi', if_neg hji]; ring
    · intro hi0; exact absurd hi hi0
  have h3 : ∑ i ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (vh x i) w * (inner ℂ u (vh x i) -
        ∑ j ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
          (starRingEnd ℂ) (inner ℂ (vh x j) u) * inner ℂ (vh x j) (vh x i)) =
      ∑ i ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (vh x i) w * ((starRingEnd ℂ) (inner ℂ (vh x i) u) -
        2 * (starRingEnd ℂ) (inner ℂ (vh x i) u)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hin i hi]
    congr 2
    exact (inner_conj_symm _ _).symm
  rw [h3]
  have e : ∀ i, inner ℂ (vh x i) w * ((starRingEnd ℂ) (inner ℂ (vh x i) u) -
      2 * (starRingEnd ℂ) (inner ℂ (vh x i) u)) =
      -((starRingEnd ℂ) (inner ℂ (vh x i) u) * inner ℂ (vh x i) w) := fun i => by ring
  simp only [e, Finset.sum_neg_distrib]
  ring

lemma norm_compressU (x : Fin N) (v : Hil (PartialPerm N)) : ‖compressU x v‖ = ‖v‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  have h := inner_compressU x v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

lemma compressU_adjoint (x : Fin N) :
    ContinuousLinearMap.adjoint (compressU x) = compressU x := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u w
  rw [compressU_apply, compressU_apply]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [inner_conj_symm]
  ring

end W31P

namespace W31P

variable {N : ℕ}

lemma swapOp_apply {N : ℕ} (z : Fin N) (u : Hil (Ans N)) (b : Ans N) :
    swapOp z u b = u (Equiv.swap none (some z) b) := by
  unfold swapOp
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.swap none (some z) b)]
  · simp
  · intro a _ ha
    have : b ≠ Equiv.swap none (some z) a := by
      intro h; apply ha; rw [h, Equiv.swap_apply_self]
    simp [this]
  · simp

lemma norm_swapOp {N : ℕ} (z : Fin N) (u : Hil (Ans N)) : ‖swapOp z u‖ = ‖u‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [norm_sq_eq_sum, norm_sq_eq_sum u]
  simp only [swapOp_apply]
  exact Equiv.sum_comp (Equiv.swap none (some z)) (fun b => ‖u b‖ ^ 2)

lemma clm_ext_ket {X Y : Type} [Fintype X] [DecidableEq X] (L L' : Hil X →L[ℂ] Hil Y)
    (h : ∀ x, L (ket x) = L' (ket x)) : L = L' := by
  ext1 v
  rw [clm_apply_eq_sum L v, clm_apply_eq_sum L' v]
  simp only [h]

lemma opTensor_ketTensor {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (u : Hil A) (w : Hil X) : opTensor S T (ketTensor u w) = ketTensor (S u) (T w) := by
  ext ⟨b, y⟩
  rw [opTensor_apply, ketTensor_apply, clm_apply_eq_sum S u, clm_apply_eq_sum T w,
    sum_apply', sum_apply', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => ?_))
  simp only [ketTensor_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma ket_pair {A X : Type} [DecidableEq A] [DecidableEq X] (a : A) (x : X) :
    (ket (a, x) : Hil (A × X)) = ketTensor (ket a) (ket x) := by
  ext ⟨b, y⟩
  rw [ketTensor_apply, ket_apply, ket_apply, ket_apply]
  by_cases hb : b = a <;> by_cases hy : y = x <;> simp [hb, hy]

lemma opTensor_comp {A B C X Y Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X]
    [Fintype Y] [Fintype Z] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (S : Hil B →L[ℂ] Hil C) (T : Hil Y →L[ℂ] Hil Z) (S' : Hil A →L[ℂ] Hil B)
    (T' : Hil X →L[ℂ] Hil Y) :
    (opTensor S T).comp (opTensor S' T') = opTensor (S.comp S') (T.comp T') := by
  apply clm_ext_ket
  rintro ⟨a, x⟩
  rw [ContinuousLinearMap.comp_apply, ket_pair, opTensor_ketTensor, opTensor_ketTensor,
    opTensor_ketTensor]
  rfl

variable {N : ℕ}

lemma assertL_ket (x y : Fin N) (g f : PartialPerm N) :
    assertL x y (ket g) f = if f = g ∧ g x = some y then 1 else 0 := by
  unfold assertL
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hg : g x = some y
  · rw [Finset.sum_eq_single g]
    · by_cases hf : f = g <;> simp [hf, hg]
    · intro b _ hb; simp [Ne.symm hb, hb]
    · intro hg'; simp [hg] at hg'
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    · intro b hb
      have hb' : b x = some y := by simpa using hb
      have : g ≠ b := fun h => hg (h ▸ hb')
      simp [this, Ne.symm this]

lemma assertLBot_ket (x : Fin N) (g f : PartialPerm N) :
    assertLBot x (ket g) f = if f = g ∧ NotInDom g x then 1 else 0 := by
  unfold assertLBot
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hg : NotInDom g x
  · rw [Finset.sum_eq_single g]
    · by_cases hf : f = g <;> simp [hf, hg]
    · intro b _ hb; simp [Ne.symm hb, hb]
    · intro hg'; simp [hg] at hg'
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    · intro b hb
      have hb' : NotInDom b x := by simpa using hb
      have : g ≠ b := fun h => hg (h ▸ hb')
      simp [this, Ne.symm this]

lemma assertL_apply (x y : Fin N) (w : Hil (PartialPerm N)) (f : PartialPerm N) :
    assertL x y w f = if f x = some y then w f else 0 := by
  rw [clm_apply_eq_sum (assertL x y) w, sum_apply']
  simp only [PiLp.smul_apply, assertL_ket, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases h : f x = some y <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma assertLBot_apply (x : Fin N) (w : Hil (PartialPerm N)) (f : PartialPerm N) :
    assertLBot x w f = if NotInDom f x then w f else 0 := by
  rw [clm_apply_eq_sum (assertLBot x) w, sum_apply']
  simp only [PiLp.smul_apply, assertLBot_ket, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases h : NotInDom f x <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end W31P

namespace W31P

variable {N : ℕ}

lemma norm_sq_sum_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type}
    (s : Finset ι) (a : ι → E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (a i) (a j) = 0) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h1 : inner ℂ (∑ i ∈ s, a i) (∑ i ∈ s, a i) = ∑ i ∈ s, inner ℂ (a i) (a i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact h i hi j hj (Ne.symm hji)
    · intro hi'; exact absurd hi hi'
  have h2 := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at h2
  simp only [inner_self_eq_norm_sq_to_K] at h2
  exact_mod_cast h2

lemma Hle_mono (r : ℕ) : Hle N r ≤ Hle N (r + 1) := by
  unfold Hle
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, by omega, rfl⟩

lemma Hle_mono' {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  induction s with
  | zero => have : r = 0 := by omega
            subst this; exact le_rfl
  | succ s ih =>
    rcases Nat.lt_or_ge r (s + 1) with h' | h'
    · exact le_trans (ih (by omega)) (Hle_mono s)
    · have : r = s + 1 := by omega
      subst this; exact le_rfl

lemma Hlevel_le_Hle (r : ℕ) : Hlevel N r ≤ Hle N r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact inf_le_left

/-- `Π_{≤ r+1} = Π_{≤ r} + Π_{r+1}`. -/
lemma ProjLe_succ (r : ℕ) : ProjLe N (r + 1) = ProjLe N r + ProjLevel N (r + 1) := by
  ext1 v
  rw [ContinuousLinearMap.add_apply]
  unfold ProjLe ProjLevel Hlevel
  have hK : (Hle N r).starProjection v ∈ Hle N (r + 1) :=
    Hle_mono r (Submodule.starProjection_apply_mem _ _)
  have key : (Hle N (r + 1) ⊓ (Hle N r)ᗮ).starProjection v =
      (Hle N (r + 1)).starProjection v - (Hle N r).starProjection v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hK, ?_⟩
      show _ ∈ (Hle N r)ᗮ
      rw [Submodule.mem_orthogonal]
      intro k hk
      rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Hle_mono r hk),
        Submodule.starProjection_eq_self_iff.mpr hk, sub_self]
    · intro w hw
      rw [inner_eq_zero_symm]
      obtain ⟨hw1, hw2⟩ := hw
      have e1 : inner ℂ w (v - (Hle N (r + 1)).starProjection v) = 0 := by
        rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hw1, sub_self]
      have e2 : inner ℂ w ((Hle N r).starProjection v) = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hw2 _ (Submodule.starProjection_apply_mem _ _)
      have : v - ((Hle N (r + 1)).starProjection v - (Hle N r).starProjection v) =
          (v - (Hle N (r + 1)).starProjection v) + (Hle N r).starProjection v := by abel
      rw [this, inner_add_right, e1, e2, add_zero]
  rw [key]
  abel

lemma ProjLe_eq_sum (t : ℕ) : ProjLe N t = ∑ s ∈ Finset.range (t + 1), ProjLevel N s := by
  induction t with
  | zero => simp [ProjLe, ProjLevel, Hlevel]
  | succ t ih => rw [ProjLe_succ, ih, Finset.sum_range_succ _ (t + 1)]

end W31P

namespace W31P

variable {N : ℕ}

/-- The restriction of a permutation to all points except `x₀`. -/
def dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : PartialPerm N where
  toFun x := if x = x₀ then none else some (φ x)
  invFun y := if y = φ x₀ then none else some (φ.symm y)
  inv := by
    intro x y
    by_cases hx : x = x₀
    · subst hx
      simp only [if_true, reduceCtorEq, iff_false]
      split_ifs with hy
      · simp
      · intro h
        apply hy
        have := Option.some_injective _ h
        rw [← this]; simp
    · simp only [hx, if_false, Option.some.injEq]
      split_ifs with hy
      · simp only [reduceCtorEq, false_iff]
        intro h
        apply hx
        exact φ.injective (h.trans hy)
      · constructor
        · intro h
          have h' := Option.some_injective _ h
          rw [← h']; simp
        · intro h; rw [← h]; simp

lemma dropOne_apply (φ : Equiv.Perm (Fin N)) (x₀ x : Fin N) :
    dropOne φ x₀ x = if x = x₀ then none else some (φ x) := rfl

lemma size_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : size (dropOne φ x₀) = N - 1 := by
  unfold size
  have : (Finset.univ.filter fun x => ¬ NotInDom (dropOne φ x₀) x) = Finset.univ.erase x₀ := by
    ext x
    rw [Finset.mem_filter, Finset.mem_erase]
    unfold NotInDom
    rw [dropOne_apply]
    by_cases h : x = x₀ <;> simp [h]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma completion_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) :
    completion (dropOne φ x₀) = ket φ := by
  unfold completion
  have hset : (Finset.univ.filter fun ψ : Equiv.Perm (Fin N) =>
      ∀ x y, dropOne φ x₀ x = some y → ψ x = y) = {φ} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hne : ∀ x, x ≠ x₀ → ψ x = φ x := by
        intro x hx; apply h x; rw [dropOne_apply, if_neg hx]
      ext1 x
      by_cases hx : x = x₀
      · subst hx
        obtain ⟨w, hw⟩ := φ.surjective (ψ x)
        by_cases hwx : w = x
        · rw [← hw, hwx]
        · have := hne w hwx
          rw [hw] at this
          exact absurd (ψ.injective this) hwx
      · exact hne x hx
    · rintro rfl x y hxy
      rw [dropOne_apply] at hxy
      split_ifs at hxy
      exact Option.some_injective _ hxy
  rw [hset, Finset.sum_singleton, size_dropOne]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 x₀)
  have : N - (N - 1) = 1 := by omega
  rw [this]
  simp

lemma Hle_top (hN : 1 ≤ N) : Hle N (N - 1) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  rw [expand v]
  refine Submodule.sum_mem _ (fun φ _ => Submodule.smul_mem _ _ ?_)
  have x₀ : Fin N := ⟨0, by omega⟩
  rw [← completion_dropOne φ x₀]
  exact Submodule.subset_span ⟨dropOne φ x₀, by rw [size_dropOne], rfl⟩

lemma ProjLe_top (hN : 1 ≤ N) : ProjLe N (N - 1) = 1 := by
  ext1 v
  unfold ProjLe
  rw [ContinuousLinearMap.one_apply, Submodule.starProjection_eq_self_iff, Hle_top hN]
  trivial

lemma sum_ProjLevel (hN : 1 ≤ N) : ∑ s ∈ Finset.range N, ProjLevel N s = 1 := by
  have h := ProjLe_eq_sum (N := N) (N - 1)
  rw [ProjLe_top hN, show N - 1 + 1 = N by omega] at h
  exact h.symm

lemma Hlevel_bot {r : ℕ} (hr : N ≤ r) (hN : 1 ≤ N) : Hlevel N r = ⊥ := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  show Hle N (r' + 1) ⊓ (Hle N r')ᗮ = ⊥
  have : Hle N r' = ⊤ := by
    rw [eq_top_iff, ← Hle_top hN]; exact Hle_mono' (by omega)
  rw [this, Submodule.top_orthogonal_eq_bot, inf_bot_eq]

end W31P

namespace W31P

variable {N : ℕ}

lemma level_orth {r s : ℕ} (h : r < s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hφ' : φ ∈ (Hle N s')ᗮ := hφ.2
  have hψ' : ψ ∈ Hle N s' := Hle_mono' (by omega) (Hlevel_le_Hle r hψ)
  rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal' _ _).mp hφ' ψ hψ'

lemma level_orth' {r s : ℕ} (h : r ≠ s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact level_orth h' hψ hφ
  · rw [inner_eq_zero_symm]; exact level_orth h' hφ hψ

lemma ProjLevel_mem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : ProjLevel N r v ∈ Hlevel N r :=
  Submodule.starProjection_apply_mem _ _

lemma ProjLevel_idem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLevel N r (ProjLevel N r v) = ProjLevel N r v := by
  unfold ProjLevel
  rw [Submodule.starProjection_eq_self_iff]
  exact Submodule.starProjection_apply_mem _ _

lemma ProjLevel_of_mem {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r) :
    ProjLevel N r v = v := by
  unfold ProjLevel; rw [Submodule.starProjection_eq_self_iff]; exact hv

lemma ProjLevel_of_mem_ne {r s : ℕ} (h : r ≠ s) {v : Hil (Equiv.Perm (Fin N))}
    (hv : v ∈ Hlevel N r) : ProjLevel N s v = 0 := by
  unfold ProjLevel
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro u hu
  rw [sub_zero]
  exact level_orth' h hv hu

lemma Lsub_coord {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := by
  unfold Lsub at ha
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    rw [ket_apply, if_neg]
    intro h; subst h; exact hg hf
  | zero => simp
  | add x y _ _ hx hy => rw [PiLp.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [PiLp.smul_apply, hx, smul_zero]

lemma Lsub_orth {r s : ℕ} (h : r ≠ s) {a b : Hil (PartialPerm N)} (ha : a ∈ Lsub N r)
    (hb : b ∈ Lsub N s) : inner ℂ a b = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun g _ => ?_)
  by_cases hg : size g = r
  · rw [Lsub_coord hb g (by omega)]; simp
  · rw [Lsub_coord ha g hg]; simp

lemma synth_ket (r : ℕ) (g : PartialPerm N) :
    synth N r (ket g) = if size g = r then completion g else 0 := by
  unfold synth
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply]
  by_cases hg : size g = r
  · rw [if_pos hg, Finset.sum_eq_single g]
    · simp
    · intro f _ hf; simp [hf]
    · intro hg'; simp [levelSet, hg] at hg'
  · rw [if_neg hg, Finset.sum_eq_zero]
    intro f hf
    have hf' : size f = r := by simpa [levelSet] using hf
    have : g ≠ f := by intro h; subst h; exact hg hf'
    simp [this, Ne.symm this]

lemma adjSynth_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (synth N r) w ∈ Lsub N r := by
  set u := ContinuousLinearMap.adjoint (synth N r) w
  rw [expand u]
  refine Submodule.sum_mem _ (fun g _ => ?_)
  by_cases hg : size g = r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  · have : u g = 0 := by
      rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, synth_ket, if_neg hg,
        inner_zero_left]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

lemma adjGam_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) w ∈ Lsub N r := by
  unfold Gam
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  exact adjSynth_mem r _

lemma Vtr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vtr N r w ∈ Lsub N r := by
  unfold Vtr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vr N r w ∈ Lsub N r := by
  unfold Vr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vtmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vtmap N ψ = ∑ r ∈ Finset.range N, Vtr N r (ProjLevel N r ψ) := by
  unfold Vtmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma Vmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vmap N ψ = ∑ r ∈ Finset.range N, Vr N r (ProjLevel N r ψ) := by
  unfold Vmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma norm_sq_levels (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ r ∈ Finset.range N, ‖ProjLevel N r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h1 : ψ = ∑ r ∈ Finset.range N, ProjLevel N r ψ := by
    rw [← ContinuousLinearMap.sum_apply, sum_ProjLevel hN]; rfl
  conv_rhs => rw [h1]
  rw [norm_sq_sum_orth]
  intro i _ j _ hij
  exact level_orth' hij (ProjLevel_mem i ψ) (ProjLevel_mem j ψ)

lemma norm_Vtr_level (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ‖Vtr N r (ProjLevel N r v)‖ = ‖ProjLevel N r v‖ := by
  have hD := (lemma_4_10 (N := N) (r := r)).2.2.2.1
  have h : inner ℂ (Vtr N r (ProjLevel N r v)) (Vtr N r (ProjLevel N r v)) =
      inner ℂ (ProjLevel N r v) (ProjLevel N r v) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hD,
      ProjLevel_idem]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  exact_mod_cast h

lemma Vtmap_isometry (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) : ‖Vtmap N ψ‖ = ‖ψ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [Vtmap_apply, norm_sq_sum_orth, ← norm_sq_levels hN ψ]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [norm_Vtr_level]
  · intro i _ j _ hij
    exact Lsub_orth hij (Vtr_mem i _) (Vtr_mem j _)

lemma Vtmap_level (hN : 1 ≤ N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) (hψ : ψ ∈ Hlevel N r) :
    Vtmap N ψ ∈ Lsub N r := by
  by_cases hr : r < N
  · rw [Vtmap_apply, Finset.sum_eq_single r]
    · rw [ProjLevel_of_mem hψ]; exact Vtr_mem r ψ
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hψ, map_zero]
    · intro hr'; exact absurd (Finset.mem_range.mpr hr) hr'
  · rw [Hlevel_bot (by omega) hN] at hψ
    rw [(Submodule.mem_bot ℂ).mp hψ, map_zero]
    exact Submodule.zero_mem _

end W31P

namespace W31P

open scoped ComplexOrder

variable {N : ℕ}

lemma size_eq_zero_iff (f : PartialPerm N) : size f = 0 ↔ f = ⊥ := by
  constructor
  · intro h
    unfold size at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    ext1 x
    have := h (Finset.mem_univ x)
    unfold NotInDom at this
    push Not at this
    rw [this]; rfl
  · rintro rfl
    unfold size
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    unfold NotInDom
    simp

lemma completion_bot : completion (⊥ : PartialPerm N) = uniformPerm N := by
  unfold completion uniformPerm
  rw [(size_eq_zero_iff (⊥ : PartialPerm N)).mpr rfl, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext φ
  simp

lemma uniformPerm_mem : uniformPerm N ∈ Hlevel N 0 := by
  rw [← completion_bot]
  exact Submodule.subset_span ⟨⊥, by rw [(size_eq_zero_iff _).mpr rfl], rfl⟩

lemma norm_uniformPerm : ‖uniformPerm N‖ = 1 := by
  apply sqrt_eq_of_sq (norm_nonneg _) zero_le_one
  unfold uniformPerm
  rw [norm_smul, mul_pow, norm_sq_eq_sum]
  have h1 : ∀ φ : Equiv.Perm (Fin N), ‖(∑ ψ : Equiv.Perm (Fin N), (ket ψ : Hil (Equiv.Perm (Fin N)))) φ‖ ^ 2 = 1 := by
    intro φ
    rw [sum_apply']
    simp only [ket_apply]
    rw [Finset.sum_ite_eq]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hf.le, one_pow, inv_mul_cancel₀ hf.ne']

lemma Lsub_zero_eq {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N 0) : a = a ⊥ • ket ⊥ := by
  conv_lhs => rw [expand a]
  rw [Finset.sum_eq_single ⊥]
  · intro g _ hg
    rw [Lsub_coord ha g (fun h => hg ((size_eq_zero_iff g).mp h)), zero_smul]
  · simp

lemma Vtmap_uniform (hN : 1 ≤ N) : Vtmap N (uniformPerm N) = ket ⊥ := by
  set S := uniformPerm N
  have hS : S ∈ Hlevel N 0 := uniformPerm_mem
  have hV : Vtmap N S = Vtr N 0 S := by
    rw [Vtmap_apply, Finset.sum_eq_single 0]
    · rw [ProjLevel_of_mem hS]
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hS, map_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hmem := Vtmap_level hN 0 S hS
  have heq := Lsub_zero_eq hmem
  set c := Vtmap N S ⊥ with hc
  -- the coefficient is a nonnegative real
  have hGam : Gam N 0 (ket ⊥) = S := by
    unfold Gam
    rw [ContinuousLinearMap.comp_apply, synth_ket, if_pos ((size_eq_zero_iff _).mpr rfl),
      completion_bot, ProjLevel_of_mem hS]
  have hcval : c = inner ℂ S (GramInvSqrt N 0 S) := by
    rw [hc, hV, ← inner_ket_left]
    unfold Vtr
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hGam]
  have hpos : (GramInvSqrt N 0).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    unfold GramInvSqrt
    exact cfc_nonneg (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg x))
  have hc0 : 0 ≤ c := by rw [hcval]; exact hpos.inner_nonneg_right S
  have hnorm : ‖c‖ = 1 := by
    have h1 : ‖Vtmap N S‖ = 1 := by rw [Vtmap_isometry hN, norm_uniformPerm]
    rw [heq, norm_smul, norm_ket, mul_one] at h1
    exact h1
  have hc1 : c = 1 := by
    rw [Complex.nonneg_iff] at hc0
    obtain ⟨hre, him⟩ := hc0
    have hcre : c = (c.re : ℂ) := Complex.ext rfl (by simp [← him])
    rw [hcre] at hnorm ⊢
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hnorm
    rw [hnorm, Complex.ofReal_one]
  rw [heq, hc1, one_smul]

end W31P

namespace W31P

section ColRow

variable {I X Z : Type} [Fintype I] [Fintype X] [Fintype Z]

lemma col_sq_eq (T : I → Hil X →L[ℂ] Hil Z) :
    Col T ^ 2 = ‖∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y)‖ := by
  unfold Col; rw [Real.sq_sqrt (norm_nonneg _)]

lemma row_sq_eq (T : I → Hil X →L[ℂ] Hil Z) :
    Row T ^ 2 = ‖∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y))‖ := by
  unfold Row; rw [Real.sq_sqrt (norm_nonneg _)]

lemma re_inner_self_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma sum_norm_sq_eq_col (T : I → Hil X →L[ℂ] Hil Z) (ψ : Hil X) :
    ∑ y, ‖T y ψ‖ ^ 2 =
      (inner ℂ ψ ((∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y)) ψ)).re := by
  rw [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, re_inner_self_eq]

lemma sum_norm_sq_eq_row (T : I → Hil X →L[ℂ] Hil Z) (w : Hil Z) :
    ∑ y, ‖ContinuousLinearMap.adjoint (T y) w‖ ^ 2 =
      (inner ℂ w ((∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y))) w)).re := by
  rw [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, re_inner_self_eq]

lemma re_inner_le_opNorm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (v : E) : (inner ℂ v (A v)).re ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc (inner ℂ v (A v)).re ≤ ‖inner ℂ v (A v)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

lemma col_apply_le (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc : Col T ^ 2 ≤ c) (ψ : Hil X) :
    ∑ y, ‖T y ψ‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := by
  rw [sum_norm_sq_eq_col]
  rw [col_sq_eq] at hc
  exact le_trans (re_inner_le_opNorm _ ψ) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- From `a ^ 2 ≤ c * b * a` with `a, b ≥ 0`, conclude `a ≤ c * b`. -/
lemma le_of_sq_le_mul {a b c : ℝ} (ha : 0 ≤ a) (hcb : 0 ≤ c * b) (h : a ^ 2 ≤ c * b * a) :
    a ≤ c * b := by
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0]; exact hcb
  · nlinarith

lemma sqrt_bound {s c v : ℝ} (hc : 0 ≤ c) (h : s ≤ c * v ^ 2) (hv : 0 ≤ v) :
    Real.sqrt s ≤ Real.sqrt c * v := by
  rw [← Real.sqrt_sq hv, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt h

lemma col_le_of (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ ψ, ∑ y, ‖T y ψ‖ ^ 2 ≤ c * ‖ψ‖ ^ 2) : Col T ^ 2 ≤ c := by
  rw [col_sq_eq]
  set A := ∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y) with hA
  apply ContinuousLinearMap.opNorm_le_bound _ hc0 (fun ψ => ?_)
  have e : A ψ = ∑ y, ContinuousLinearMap.adjoint (T y) (T y ψ) := by
    rw [hA, ContinuousLinearMap.sum_apply]; rfl
  have key : ‖A ψ‖ ^ 2 = ∑ y, (inner ℂ (T y ψ) (T y (A ψ))).re := by
    rw [← re_inner_self_eq, ← Complex.re_sum]
    congr 1
    calc inner ℂ (A ψ) (A ψ) = inner ℂ (∑ y, ContinuousLinearMap.adjoint (T y) (T y ψ)) (A ψ) := by
          rw [← e]
      _ = _ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ‖A ψ‖ ^ 2 ≤ ∑ y, ‖T y ψ‖ * ‖T y (A ψ)‖ := by
    rw [key]
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y => ‖T y ψ‖) (fun y => ‖T y (A ψ)‖)
  have h3 := sqrt_bound hc0 (h ψ) (norm_nonneg ψ)
  have h4 := sqrt_bound hc0 (h (A ψ)) (norm_nonneg (A ψ))
  have h5 : ‖A ψ‖ ^ 2 ≤ c * ‖ψ‖ * ‖A ψ‖ := by
    have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0
    calc ‖A ψ‖ ^ 2 ≤ Real.sqrt (∑ y, ‖T y ψ‖ ^ 2) * Real.sqrt (∑ y, ‖T y (A ψ)‖ ^ 2) :=
          le_trans h1 h2
      _ ≤ (Real.sqrt c * ‖ψ‖) * (Real.sqrt c * ‖A ψ‖) :=
          mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt c * Real.sqrt c) * ‖ψ‖ * ‖A ψ‖ := by ring
      _ = c * ‖ψ‖ * ‖A ψ‖ := by rw [hsc]
  exact le_of_sq_le_mul (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)) h5

lemma row_apply_le (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc0 : 0 ≤ c) (hc : Row T ^ 2 ≤ c)
    (ψ : I → Hil X) : ‖∑ y, T y (ψ y)‖ ^ 2 ≤ c * ∑ y, ‖ψ y‖ ^ 2 := by
  rw [row_sq_eq] at hc
  set u := ∑ y, T y (ψ y) with hu
  have key : ‖u‖ ^ 2 = ∑ y, (inner ℂ (ContinuousLinearMap.adjoint (T y) u) (ψ y)).re := by
    rw [← re_inner_self_eq, ← Complex.re_sum]
    congr 1
    calc inner ℂ u u = inner ℂ u (∑ y, T y (ψ y)) := by rw [← hu]
      _ = _ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ‖u‖ ^ 2 ≤ ∑ y, ‖ContinuousLinearMap.adjoint (T y) u‖ * ‖ψ y‖ := by
    rw [key]
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => ‖ContinuousLinearMap.adjoint (T y) u‖) (fun y => ‖ψ y‖)
  have h3 : ∑ y, ‖ContinuousLinearMap.adjoint (T y) u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
    rw [sum_norm_sq_eq_row]
    exact le_trans (re_inner_le_opNorm _ u) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have h4 := sqrt_bound hc0 h3 (norm_nonneg u)
  set S := ∑ y, ‖ψ y‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun y _ => sq_nonneg _)
  have h5 : ‖u‖ ^ 2 ≤ Real.sqrt c * Real.sqrt S * ‖u‖ := by
    calc ‖u‖ ^ 2 ≤ Real.sqrt (∑ y, ‖ContinuousLinearMap.adjoint (T y) u‖ ^ 2) * Real.sqrt S :=
          le_trans h1 h2
      _ ≤ (Real.sqrt c * ‖u‖) * Real.sqrt S :=
          mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = Real.sqrt c * Real.sqrt S * ‖u‖ := by ring
  have h6 := le_of_sq_le_mul (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h5
  have h7 : ‖u‖ ^ 2 ≤ (Real.sqrt c * Real.sqrt S) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h6 2
  rw [mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt hS] at h7
  exact h7

lemma row_le_of (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ ψ : I → Hil X, ‖∑ y, T y (ψ y)‖ ^ 2 ≤ c * ∑ y, ‖ψ y‖ ^ 2) : Row T ^ 2 ≤ c := by
  rw [row_sq_eq]
  set B := ∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y)) with hB
  apply ContinuousLinearMap.opNorm_le_bound _ hc0 (fun w => ?_)
  have e : B w = ∑ y, T y (ContinuousLinearMap.adjoint (T y) w) := by
    rw [hB, ContinuousLinearMap.sum_apply]; rfl
  have h1 := h (fun y => ContinuousLinearMap.adjoint (T y) w)
  rw [← e, sum_norm_sq_eq_row, ← hB] at h1
  have h2 : ‖B w‖ ^ 2 ≤ c * ‖w‖ * ‖B w‖ := by
    calc ‖B w‖ ^ 2 ≤ c * (inner ℂ w (B w)).re := h1
      _ ≤ c * (‖w‖ * ‖B w‖) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
      _ = c * ‖w‖ * ‖B w‖ := by ring
  exact le_of_sq_le_mul (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)) h2

end ColRow

end W31P

namespace W31P

variable {N : ℕ}

lemma Kr_le_Lsub (r : ℕ) : Kr N r ≤ Lsub N r := by
  rintro a ⟨w, rfl⟩
  exact adjGam_mem r w

lemma ProjK_mem_Lsub (r : ℕ) (v : Hil (PartialPerm N)) : ProjK N r v ∈ Lsub N r :=
  Kr_le_Lsub r (Submodule.starProjection_apply_mem _ _)

lemma ProjK_of_mem {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Kr N r) : ProjK N r a = a := by
  unfold ProjK; rw [Submodule.starProjection_eq_self_iff]; exact ha

lemma Lproj_mem (j : ℕ) (v : Hil (PartialPerm N)) : Lproj N j v ∈ Lsub N j := by
  unfold Lproj
  rw [ContinuousLinearMap.sum_apply]
  refine Submodule.sum_mem _ (fun f hf => ?_)
  rw [ketBra_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, ?_, rfl⟩)
  simpa [levelSet] using hf

lemma one_sub_ProjK_mem {j : ℕ} {b : Hil (PartialPerm N)} (hb : b ∈ Lsub N j) :
    (1 - ProjK N j) b ∈ Lsub N j := by
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  exact Submodule.sub_mem _ hb (ProjK_mem_Lsub j b)

lemma Vr_mem_Kr (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) : Vr N r ψ ∈ Kr N r := by
  unfold Vr
  exact ⟨GramInv N r ψ, rfl⟩

lemma norm_Vr_le (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) : ‖Vr N r ψ‖ ≤ ‖ψ‖ := by
  have h := (lemma_4_10 (N := N) (r := r)).2.2.1
  calc ‖Vr N r ψ‖ ≤ ‖Vr N r‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖ψ‖ := one_mul _

lemma adjGam0_uniform (hN : 1 ≤ N) : ContinuousLinearMap.adjoint (Gam N 0) (uniformPerm N) = ket ⊥ := by
  ext g
  rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, ket_apply]
  unfold Gam
  rw [ContinuousLinearMap.comp_apply, synth_ket]
  by_cases hg : g = ⊥
  · subst hg
    rw [if_pos ((size_eq_zero_iff _).mpr rfl), completion_bot, ProjLevel_of_mem uniformPerm_mem,
      inner_self_eq_norm_sq_to_K, norm_uniformPerm, if_pos rfl]
    simp
  · rw [if_neg (fun h => hg ((size_eq_zero_iff g).mp h)), map_zero, inner_zero_left, if_neg hg]

lemma Lsub0_le_K0 (hN : 1 ≤ N) {b : Hil (PartialPerm N)} (hb : b ∈ Lsub N 0) : b ∈ Kr N 0 := by
  rw [Lsub_zero_eq hb]
  refine Submodule.smul_mem _ _ ?_
  rw [← adjGam0_uniform hN]
  exact ⟨uniformPerm N, rfl⟩

lemma zSum_apply (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    zSum x y r ψ = (1 - ProjK N (r + 1)) (Lproj N (r + 1) (compM x y (Vr N r ψ))) +
      (1 - ProjK N r) (Lproj N r (compM x y (Vr N r ψ))) := by
  unfold zSum zPlus zZero
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]

end W31P

namespace W31P
variable {N : ℕ}
lemma mem_domF (f : PartialPerm N) (x : Fin N) :
    x ∈ Finset.univ.filter (fun x => ¬ NotInDom f x) ↔ f x ≠ none := by
  rw [Finset.mem_filter]; unfold NotInDom; simp

end W31P

namespace W31P

variable {N : ℕ}

lemma assertP_ket (x y : Fin N) (g f : Equiv.Perm (Fin N)) :
    assertP x y (ket g) f = if f = g ∧ g x = y then 1 else 0 := by
  unfold assertP
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases hg : g x = y
  · rw [Finset.sum_eq_single g]
    · by_cases hf : f = g <;> simp [hf, hg]
    · intro b _ hb; simp [Ne.symm hb, hb]
    · intro hg'; simp [hg] at hg'
  · rw [Finset.sum_eq_zero]
    · simp [hg]
    · intro b hb
      have hb' : b x = y := by simpa using hb
      have : g ≠ b := fun h => hg (h ▸ hb')
      simp [this, Ne.symm this]

lemma assertP_apply (x y : Fin N) (w : Hil (Equiv.Perm (Fin N))) (f : Equiv.Perm (Fin N)) :
    assertP x y w f = if f x = y then w f else 0 := by
  rw [clm_apply_eq_sum (assertP x y) w, sum_apply']
  simp only [PiLp.smul_apply, assertP_ket, smul_eq_mul]
  rw [Finset.sum_eq_single f]
  · by_cases h : f x = y <;> simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma sum_assertP (x : Fin N) : ∑ y, assertP x y = 1 := by
  ext1 w; ext f
  rw [ContinuousLinearMap.sum_apply, sum_apply', ContinuousLinearMap.one_apply]
  simp only [assertP_apply]
  rw [Finset.sum_ite_eq]; simp

lemma sum_assertL (x : Fin N) : ∑ y, assertL x y + assertLBot x = 1 := by
  ext1 w; ext f
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, PiLp.add_apply, sum_apply',
    ContinuousLinearMap.one_apply]
  simp only [assertL_apply, assertLBot_apply]
  rcases hf : f x with _ | z
  · simp [NotInDom, hf]
  · rw [Finset.sum_eq_single z]
    · simp [NotInDom, hf]
    · intro b _ hb; simp [Ne.symm hb]
    · simp

lemma compressU_compressU (x : Fin N) (v : Hil (PartialPerm N)) :
    compressU x (compressU x v) = v := by
  apply ext_inner_left ℂ
  intro u
  rw [← compressU_adjoint x, ContinuousLinearMap.adjoint_inner_right, compressU_adjoint x,
    inner_compressU]

lemma sum_compM (x : Fin N) : ∑ y, compM x y + compMBot x = 1 := by
  ext1 v
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply]
  unfold compM compMBot
  simp only [ContinuousLinearMap.comp_apply, compressU_adjoint]
  rw [← map_sum, ← map_add, ← ContinuousLinearMap.sum_apply, ← ContinuousLinearMap.add_apply,
    sum_assertL, ContinuousLinearMap.one_apply, compressU_compressU]

/-- the base level of `g` relative to the query point `x` -/
noncomputable def bl (x : Fin N) (g : PartialPerm N) : ℕ :=
  if g x = none then size g else size g - 1

lemma size_addPair {h : PartialPerm N} {x y : Fin N} (hx : NotInDom h x) (hy : NotInIm h y) :
    size (addPair h x y) = size h + 1 := by
  unfold size
  have : (Finset.univ.filter fun u => ¬ NotInDom (addPair h x y) u) =
      insert x (Finset.univ.filter fun u => ¬ NotInDom h u) := by
    ext u
    rw [Finset.mem_insert, mem_domF, mem_domF, addPair_apply hx hy]
    by_cases hu : u = x
    · simp [hu]
    · simp [hu]
  rw [this, Finset.card_insert_of_notMem]
  rw [mem_domF]; unfold NotInDom at hx; simp [hx]

lemma bl_self {h : PartialPerm N} {x : Fin N} (hx : NotInDom h x) : bl x h = size h := by
  unfold bl; unfold NotInDom at hx; rw [if_pos hx]

lemma bl_addPair {h : PartialPerm N} {x y : Fin N} (hx : NotInDom h x) (hy : NotInIm h y) :
    bl x (addPair h x y) = size h := by
  unfold bl
  rw [addPair_self hx hy, if_neg (by simp), size_addPair hx hy]; rfl

lemma vh_apply (x : Fin N) (h g : PartialPerm N) :
    vh x h g = (if g = h then 1 else 0) - ((Real.sqrt ((freeIm h).card : ℝ))⁻¹ : ℂ) *
      ∑ y ∈ freeIm h, (if g = addPair h x y then 1 else 0) := by
  unfold vh; rw [PiLp.sub_apply, ket_apply, plusState_apply]

lemma vh_bl {h g : PartialPerm N} {x : Fin N} (hh : NotInDom h x) (hg : vh x h g ≠ 0) :
    bl x g = size h := by
  rw [vh_apply] at hg
  by_cases hgh : g = h
  · rw [hgh, bl_self hh]
  · rw [if_neg hgh] at hg
    have : ∃ y ∈ freeIm h, g = addPair h x y := by
      by_contra hne
      push Not at hne
      apply hg
      rw [Finset.sum_eq_zero (fun y hy => if_neg (hne y hy))]
      simp
    obtain ⟨y, hy, rfl⟩ := this
    have hy' : NotInIm h y := by simpa [freeIm] using hy
    exact bl_addPair hh hy'

/-- support predicate: every nonzero coefficient has base level `r` or `r - 1` -/
def BlP (x : Fin N) (r : ℕ) (v : Hil (PartialPerm N)) : Prop :=
  ∀ g, v g ≠ 0 → bl x g = r ∨ bl x g + 1 = r

lemma blP_compressU {x : Fin N} {r : ℕ} {v : Hil (PartialPerm N)} (hv : BlP x r v) :
    BlP x r (compressU x v) := by
  intro g hg
  by_contra hcon
  apply hg
  have hvg : v g = 0 := by
    by_contra h0; exact hcon (hv g h0)
  rw [compressU_apply, PiLp.sub_apply, hvg, zero_sub, sum_apply', neg_eq_zero]
  refine Finset.sum_eq_zero (fun h hh => ?_)
  have hh' : NotInDom h x := by simpa using hh
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases hvh : vh x h g = 0
  · rw [hvh, mul_zero]
  · have hbl := vh_bl hh' hvh
    have : inner ℂ (vh x h) v = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero (fun g' _ => ?_)
      by_cases hvh' : vh x h g' = 0
      · simp [hvh']
      · have hbl' := vh_bl hh' hvh'
        have : v g' = 0 := by
          by_contra h0
          have := hv g' h0
          rw [hbl', ← hbl] at this
          exact hcon this
        simp [this]
    rw [this, zero_mul]

lemma blP_assertL {x y : Fin N} {r : ℕ} {v : Hil (PartialPerm N)} (hv : BlP x r v) :
    BlP x r (assertL x y v) := by
  intro g hg
  rw [assertL_apply] at hg
  split_ifs at hg
  · exact hv g hg
  · exact absurd rfl hg

lemma blP_of_Lsub {x : Fin N} {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N r) :
    BlP x r a := by
  intro g hg
  have hs : size g = r := by
    by_contra hne; exact hg (Lsub_coord ha g hne)
  unfold bl
  split_ifs
  · left; exact hs
  · right
    have : 1 ≤ size g := by
      unfold size
      apply Finset.card_pos.mpr
      refine ⟨x, ?_⟩
      rw [mem_domF]; assumption
    omega

lemma blP_compM {x y : Fin N} {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N r) :
    BlP x r (compM x y a) := by
  unfold compM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint]
  exact blP_compressU (blP_assertL (blP_compressU (blP_of_Lsub ha)))

lemma size_of_blP {x : Fin N} {r : ℕ} {w : Hil (PartialPerm N)} (hw : BlP x r w) (g : PartialPerm N)
    (hg : w g ≠ 0) : size g ∈ Finset.Icc (r - 1) (r + 1) := by
  have h := hw g hg
  rw [Finset.mem_Icc]
  unfold bl at h
  split_ifs at h with hx
  · omega
  · omega

lemma Lproj_apply (j : ℕ) (w : Hil (PartialPerm N)) (g : PartialPerm N) :
    Lproj N j w g = if size g = j then w g else 0 := by
  unfold Lproj
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hs : size g = j
  · rw [Finset.sum_eq_single g]
    · simp [hs]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hg; simp [levelSet, hs] at hg
  · rw [if_neg hs, Finset.sum_eq_zero]
    intro b hb
    have hb' : size b = j := by simpa [levelSet] using hb
    have : g ≠ b := by intro e; subst e; exact hs hb'
    simp [this]

lemma eq_sum_Lproj_of_blP {x : Fin N} {r : ℕ} {w : Hil (PartialPerm N)} (hw : BlP x r w) :
    w = ∑ j ∈ Finset.Icc (r - 1) (r + 1), Lproj N j w := by
  ext g
  rw [sum_apply']
  simp only [Lproj_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · by_contra hne
    exact hmem (size_of_blP hw g hne)

end W31P

namespace W31P

variable {N : ℕ}

lemma compressU_apply_notInDom (x : Fin N) (a : Hil (PartialPerm N)) {g : PartialPerm N}
    (hg : NotInDom g x) : compressU x a g = inner ℂ (plusState x g) a := by
  rw [compressU_apply, PiLp.sub_apply, sum_apply']
  have hv : ∀ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      (inner ℂ (vh x h) a • vh x h) g = if h = g then inner ℂ (vh x h) a else 0 := by
    intro h hh
    have hh' : NotInDom h x := by simpa using hh
    rw [PiLp.smul_apply, smul_eq_mul, vh_apply]
    have hz : ∑ y ∈ freeIm h, (if g = addPair h x y then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hy' : NotInIm h y := by simpa [freeIm] using hy
      rw [if_neg (Ne.symm (addPair_ne_of_notInDom hh' hy' hg))]
    rw [hz, mul_zero, sub_zero]
    by_cases e : h = g
    · subst e; simp
    · simp [e, Ne.symm e]
  rw [Finset.sum_congr rfl hv, Finset.sum_ite_eq']
  rw [if_pos (by simpa using hg)]
  unfold vh
  rw [inner_sub_left, inner_ket_left]
  ring

lemma compMBot_Kr {x : Fin N} {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Kr N r) :
    compMBot x a = 0 := by
  have hzs := ((lemma_4_10 (N := N) (r := r)).2.2.2.2.2.2.1 a ha).1
  have haL : a ∈ Lsub N r := Kr_le_Lsub r ha
  have hC : ∀ g, NotInDom g x → compressU x a g = 0 := by
    intro g hg
    rw [compressU_apply_notInDom x a hg]
    unfold plusState
    rw [inner_smul_left, sum_inner]
    simp only [inner_ket_left]
    by_cases hs : size g + 1 = r
    · rw [hzs g hs x hg, mul_zero]
    · rw [Finset.sum_eq_zero, mul_zero]
      intro y hy
      have hy' : NotInIm g y := by simpa [freeIm] using hy
      exact Lsub_coord haL _ (by rw [size_addPair hg hy']; exact hs)
  have hQ : assertLBot x (compressU x a) = 0 := by
    ext f
    rw [assertLBot_apply]
    split_ifs with hf
    · exact hC f hf
    · rfl
  unfold compMBot
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint, hQ,
    map_zero]

lemma compMBot_Vmap (x : Fin N) (ψ : Hil (Equiv.Perm (Fin N))) : compMBot x (Vmap N ψ) = 0 := by
  rw [Vmap_apply, map_sum]
  exact Finset.sum_eq_zero (fun r _ => compMBot_Kr (Vr_mem_Kr r _))

/-- `∑_y (M_y V − V Q_y) = 0` (eq. (28) of the source). -/
lemma sum_D_zero (x : Fin N) (w : Hil (Equiv.Perm (Fin N))) :
    ∑ y, (compM x y (Vmap N w) - Vmap N (assertP x y w)) = 0 := by
  have e1 : ∑ y, compM x y (Vmap N w) = Vmap N w := by
    have h := congrArg (fun L => L (Vmap N w)) (sum_compM x)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.sum_apply, compMBot_Vmap, add_zero] at h
    exact h
  have e2 : ∑ y, Vmap N (assertP x y w) = Vmap N w := by
    rw [← map_sum, ← ContinuousLinearMap.sum_apply, sum_assertP, ContinuousLinearMap.one_apply]
  rw [Finset.sum_sub_distrib, e1, e2, sub_self]

lemma Vmap_level_eq (hN : 1 ≤ N) {r : ℕ} {φ : Hil (Equiv.Perm (Fin N))} (hφ : φ ∈ Hlevel N r) :
    Vmap N φ = Vr N r φ := by
  by_cases hr : r < N
  · rw [Vmap_apply, Finset.sum_eq_single r]
    · rw [ProjLevel_of_mem hφ]
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hφ, map_zero]
    · intro hr'; exact absurd (Finset.mem_range.mpr hr) hr'
  · rw [Hlevel_bot (by omega) hN] at hφ
    rw [(Submodule.mem_bot ℂ).mp hφ, map_zero, map_zero]

lemma ProjLevel_Hle_succ {r : ℕ} {u : Hil (Equiv.Perm (Fin N))} (hu : u ∈ Hle N r) :
    ProjLevel N (r + 1) u = 0 := by
  unfold ProjLevel
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro w hw
  rw [sub_zero]
  have := (Submodule.mem_orthogonal' _ _).mp hw.2 u hu
  rw [inner_eq_zero_symm]; exact this

lemma synth_mem_Hle (j : ℕ) (u : Hil (PartialPerm N)) : synth N j u ∈ Hle N j := by
  unfold synth
  rw [ContinuousLinearMap.sum_apply]
  refine Submodule.sum_mem _ (fun f hf => ?_)
  rw [ketBra_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, ?_, rfl⟩)
  have : size f = j := by simpa [levelSet] using hf
  omega

lemma Icc_three (s : ℕ) (F : ℕ → Hil (PartialPerm N)) :
    ∑ j ∈ Finset.Icc s (s + 2), F j = F s + F (s + 1) + F (s + 2) := by
  rw [show Finset.Icc s (s + 2) = {s, s + 1, s + 2} by ext j; simp; omega]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  abel

lemma Icc_two (F : ℕ → Hil (PartialPerm N)) :
    ∑ j ∈ Finset.Icc (0 - 1) (0 + 1), F j = F 0 + F 1 := by
  rw [show Finset.Icc (0 - 1) (0 + 1) = {0, 1} by ext j; simp; omega]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]

end W31P

namespace W31P

variable {N : ℕ}

lemma ProjLevel_assertP_zero {x y : Fin N} {r s : ℕ} {φ : Hil (Equiv.Perm (Fin N))}
    (hφ : φ ∈ Hlevel N r) (hs : s ∉ Finset.Icc (r - 1) (r + 1)) :
    ProjLevel N s (assertP x y φ) = 0 := by
  have h := (lemma_4_5 (N := N)).1 x y r φ hφ
  obtain ⟨uv, huv, w, hw, hsum⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp huv
  rw [← hsum, map_add, map_add]
  rw [Finset.mem_Icc] at hs
  have h2 : ProjLevel N s v = 0 := ProjLevel_of_mem_ne (by omega) hv
  have h3 : ProjLevel N s w = 0 := ProjLevel_of_mem_ne (by omega) hw
  have h1 : ProjLevel N s u = 0 := by
    cases r with
    | zero =>
      have : u = 0 := (Submodule.mem_bot ℂ).mp hu
      rw [this, map_zero]
    | succ r' => exact ProjLevel_of_mem_ne (by omega) hu
  rw [h1, h2, h3, add_zero, add_zero]

lemma Vmap_assertP_eq (hN : 1 ≤ N) (x y : Fin N) {r : ℕ} {φ : Hil (Equiv.Perm (Fin N))}
    (hφ : φ ∈ Hlevel N r) :
    Vmap N (assertP x y φ) =
      ∑ s ∈ Finset.Icc (r - 1) (r + 1), Vr N s (ProjLevel N s (assertP x y φ)) := by
  rw [Vmap_apply]
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.Icc (r - 1) (r + 1)))]
  · symm
    apply Finset.sum_subset Finset.subset_union_right
    intro s _ hs
    rw [ProjLevel_assertP_zero hφ hs, map_zero]
  · intro s hs hsN
    have hsN' : N ≤ s := by
      by_contra hlt; exact hsN (Finset.mem_range.mpr (by omega))
    have : ProjLevel N s (assertP x y φ) = 0 := by
      have hb := Hlevel_bot (N := N) hsN' hN
      have hmem : ProjLevel N s (assertP x y φ) ∈ Hlevel N s := ProjLevel_mem s _
      rw [hb] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    rw [this, map_zero]

lemma top_identity (x y : Fin N) {r : ℕ} {φ : Hil (Equiv.Perm (Fin N))} (hφ : φ ∈ Hlevel N r) :
    Vr N (r + 1) (ProjLevel N (r + 1) (assertP x y φ)) =
      ProjK N (r + 1) (Lproj N (r + 1) (compM x y (Vr N r φ))) := by
  set a := Vr N r φ with ha
  have haK : a ∈ Kr N r := Vr_mem_Kr r φ
  have h8 := (lemma_4_10 (N := N) (r := r)).2.2.2.2.2.2.2.1 φ hφ
  have h9 := (lemma_4_10 (N := N) (r := r + 1)).2.2.2.2.2.2.2.2.1
  have h6 := lemma_4_6 (N := N) (r := r) x y haK
  have hQ : assertP x y φ = ∑ j ∈ Finset.Icc (r - 1) (r + 1), synth N j (Lproj N j (compM x y a)) := by
    rw [h6]; congr 1; exact h8.symm
  rw [hQ, map_sum, Finset.sum_eq_single (r + 1)]
  · rw [h9]
    unfold Gam
    rfl
  · intro j hj hjr
    have hj' : j ≤ r := by rw [Finset.mem_Icc] at hj; omega
    rw [ProjLevel_Hle_succ (Hle_mono' hj' (synth_mem_Hle j _))]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h

lemma D_decomp_zero (hN : 1 ≤ N) (x y : Fin N) (ψ : Hil (Equiv.Perm (Fin N))) :
    compM x y (Vmap N (ProjLevel N 0 ψ)) - Vmap N (assertP x y (ProjLevel N 0 ψ)) =
      zSum x y 0 (ProjLevel N 0 ψ) + hZero x y 0 ψ + hMinus x y 0 ψ := by
  have hφ : ProjLevel N 0 ψ ∈ Hlevel N 0 := ProjLevel_mem 0 ψ
  set φ := ProjLevel N 0 ψ with hφdef
  have haL : Vr N 0 φ ∈ Lsub N 0 := Kr_le_Lsub 0 (Vr_mem_Kr 0 _)
  set a := Vr N 0 φ with hadef
  set Ma := compM x y a with hMadef
  set Qφ := assertP x y φ with hQdef
  have hM : Ma = Lproj N 0 Ma + Lproj N 1 Ma := by
    have := eq_sum_Lproj_of_blP (blP_compM (x := x) (y := y) haL)
    rw [Icc_two] at this; exact this
  have hQ : Vmap N Qφ = Vr N 0 (ProjLevel N 0 Qφ) + Vr N 1 (ProjLevel N 1 Qφ) := by
    have := Vmap_assertP_eq hN x y hφ
    rw [Icc_two] at this; exact this
  have hT : Vr N 1 (ProjLevel N 1 Qφ) = ProjK N 1 (Lproj N 1 Ma) := top_identity x y hφ
  have hZ : zSum x y 0 φ = (Lproj N 1 Ma - ProjK N 1 (Lproj N 1 Ma)) +
      (Lproj N 0 Ma - ProjK N 0 (Lproj N 0 Ma)) := by
    rw [zSum_apply]; rfl
  have h0 : hZero x y 0 ψ = ProjK N 0 (Lproj N 0 Ma) - Vr N 0 (ProjLevel N 0 Qφ) := by
    unfold hZero
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hm : hMinus x y 0 ψ = 0 := rfl
  have hMa : compM x y (Vmap N φ) = Ma := by rw [Vmap_level_eq hN hφ]
  rw [hMa, hZ, h0, hm, hQ, hT]
  nth_rewrite 1 [hM]
  abel

lemma D_decomp_succ (hN : 1 ≤ N) (x y : Fin N) (s : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    compM x y (Vmap N (ProjLevel N (s + 1) ψ)) - Vmap N (assertP x y (ProjLevel N (s + 1) ψ)) =
      zSum x y (s + 1) (ProjLevel N (s + 1) ψ) + hZero x y (s + 1) ψ + hMinus x y (s + 1) ψ := by
  have hφ : ProjLevel N (s + 1) ψ ∈ Hlevel N (s + 1) := ProjLevel_mem (s + 1) ψ
  set φ := ProjLevel N (s + 1) ψ with hφdef
  have haL : Vr N (s + 1) φ ∈ Lsub N (s + 1) := Kr_le_Lsub (s + 1) (Vr_mem_Kr (s + 1) _)
  set a := Vr N (s + 1) φ with hadef
  set Ma := compM x y a with hMadef
  set Qφ := assertP x y φ with hQdef
  have e : Finset.Icc (s + 1 - 1) (s + 1 + 1) = Finset.Icc s (s + 2) := by congr 1
  have hM : Ma = Lproj N s Ma + Lproj N (s + 1) Ma + Lproj N (s + 2) Ma := by
    have := eq_sum_Lproj_of_blP (blP_compM (x := x) (y := y) haL)
    rw [e, Icc_three] at this; exact this
  have hQ : Vmap N Qφ = Vr N s (ProjLevel N s Qφ) + Vr N (s + 1) (ProjLevel N (s + 1) Qφ) +
      Vr N (s + 2) (ProjLevel N (s + 2) Qφ) := by
    have := Vmap_assertP_eq hN x y hφ
    rw [e, Icc_three] at this; exact this
  have hT : Vr N (s + 2) (ProjLevel N (s + 2) Qφ) = ProjK N (s + 2) (Lproj N (s + 2) Ma) :=
    top_identity x y hφ
  have hZ : zSum x y (s + 1) φ = (Lproj N (s + 2) Ma - ProjK N (s + 2) (Lproj N (s + 2) Ma)) +
      (Lproj N (s + 1) Ma - ProjK N (s + 1) (Lproj N (s + 1) Ma)) := by
    rw [zSum_apply]; rfl
  have h0 : hZero x y (s + 1) ψ =
      ProjK N (s + 1) (Lproj N (s + 1) Ma) - Vr N (s + 1) (ProjLevel N (s + 1) Qφ) := by
    unfold hZero
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    rfl
  have hm : hMinus x y (s + 1) ψ = Lproj N s Ma - Vr N s (ProjLevel N s Qφ) := by
    show ((Lproj N s).comp ((compM x y).comp (Vr N (s + 1)))).comp (ProjLevel N (s + 1)) ψ -
      (Vr N s).comp ((ProjLevel N s).comp ((assertP x y).comp (ProjLevel N (s + 1)))) ψ = _
    rfl
  have hMa : compM x y (Vmap N φ) = Ma := by rw [Vmap_level_eq hN hφ]
  rw [hMa, hZ, h0, hm, hQ, hT]
  nth_rewrite 1 [hM]
  abel

/-- The output of `D_{y,r} = (M_y V − V Q_y) Π_r` splits as `z⁺ + z⁰ + h⁰ + h⁻`. -/
lemma D_decomp (hN : 1 ≤ N) (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    compM x y (Vmap N (ProjLevel N r ψ)) - Vmap N (assertP x y (ProjLevel N r ψ)) =
      zSum x y r (ProjLevel N r ψ) + hZero x y r ψ + hMinus x y r ψ := by
  cases r with
  | zero => exact D_decomp_zero hN x y ψ
  | succ s => exact D_decomp_succ hN x y s ψ

end W31P

namespace W31P

variable {N : ℕ}

/-- `D_{y,r} = (M_y V − V Q_y) Π_r`. -/
noncomputable def Dl (x y : Fin N) (r : ℕ) : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (PartialPerm N) :=
  ((compM x y).comp (Vmap N) - (Vmap N).comp (assertP x y)).comp (ProjLevel N r)

lemma Dl_apply (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    Dl x y r ψ = compM x y (Vmap N (ProjLevel N r ψ)) - Vmap N (assertP x y (ProjLevel N r ψ)) := by
  unfold Dl; rfl

lemma Dl_proj (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    Dl x y r (ProjLevel N r ψ) = Dl x y r ψ := by
  rw [Dl_apply, Dl_apply, ProjLevel_idem]

lemma norm_add3_sq {E : Type} [NormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h := norm_add₃_le (a := u) (b := v) (c := w)
  have h0 : 0 ≤ ‖u + v + w‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖), norm_nonneg u,
    norm_nonneg v, norm_nonneg w]

lemma Dl_col (hN : 1 ≤ N) {r : ℕ} (h : 3 * r + 2 ≤ N) (x : Fin N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ y, ‖Dl x y r ψ‖ ^ 2 ≤ 360 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 := by
  have P := proposition_4_7 (N := N) (r := r) h x
  have hR : (3 * r + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hm : (0 : ℝ) < (N : ℝ) - r := by linarith
  have hz := col_apply_le (fun y => zSum x y r) P.1 (ProjLevel N r ψ)
  have h0 := col_apply_le (fun y => hZero x y r) P.2.2.1 ψ
  have hm' := col_apply_le (fun y => hMinus x y r) P.2.2.2.2.1 ψ
  have hP : ‖ProjLevel N r ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ ψ) 2
  have hpt : ∀ y, ‖Dl x y r ψ‖ ^ 2 ≤ 3 * (‖zSum x y r (ProjLevel N r ψ)‖ ^ 2 +
      ‖hZero x y r ψ‖ ^ 2 + ‖hMinus x y r ψ‖ ^ 2) := by
    intro y; rw [Dl_apply, D_decomp hN]; exact norm_add3_sq _ _ _
  calc ∑ y, ‖Dl x y r ψ‖ ^ 2
      ≤ ∑ y, 3 * (‖zSum x y r (ProjLevel N r ψ)‖ ^ 2 + ‖hZero x y r ψ‖ ^ 2 +
          ‖hMinus x y r ψ‖ ^ 2) := Finset.sum_le_sum (fun y _ => hpt y)
    _ = 3 * (∑ y, ‖zSum x y r (ProjLevel N r ψ)‖ ^ 2 + ∑ y, ‖hZero x y r ψ‖ ^ 2 +
          ∑ y, ‖hMinus x y r ψ‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 3 * (64 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 + 32 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 +
          24 / ((N : ℝ) - r) * ‖ψ‖ ^ 2) := by
        have : 64 / ((N : ℝ) - r) * ‖ProjLevel N r ψ‖ ^ 2 ≤ 64 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hP (by positivity)
        have hz' : ∑ y, ‖zSum x y r (ProjLevel N r ψ)‖ ^ 2 ≤ 64 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 :=
          le_trans hz this
        have h0' : ∑ y, ‖hZero x y r ψ‖ ^ 2 ≤ 32 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 := h0
        have hm'' : ∑ y, ‖hMinus x y r ψ‖ ^ 2 ≤ 24 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 := hm'
        linarith
    _ = 360 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 := by field_simp; ring

lemma Dl_row (hN : 1 ≤ N) {r : ℕ} (h : 3 * r + 2 ≤ N) (x : Fin N)
    (ψ : Fin N → Hil (Equiv.Perm (Fin N))) :
    ‖∑ y, Dl x y r (ψ y)‖ ^ 2 ≤ 360 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2 := by
  have P := proposition_4_7 (N := N) (r := r) h x
  have hR : (3 * r + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hm : (0 : ℝ) < (N : ℝ) - r := by linarith
  have hz := row_apply_le (fun y => zSum x y r) (by positivity) P.2.1 (fun y => ProjLevel N r (ψ y))
  have h0 := row_apply_le (fun y => hZero x y r) (by positivity) P.2.2.2.1 ψ
  have hm' := row_apply_le (fun y => hMinus x y r) (by positivity) P.2.2.2.2.2 ψ
  have hP : ∑ y, ‖ProjLevel N r (ψ y)‖ ^ 2 ≤ ∑ y, ‖ψ y‖ ^ 2 :=
    Finset.sum_le_sum (fun y _ =>
      pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2)
  have hsplit : ∑ y, Dl x y r (ψ y) = ∑ y, zSum x y r (ProjLevel N r (ψ y)) +
      ∑ y, hZero x y r (ψ y) + ∑ y, hMinus x y r (ψ y) := by
    simp only [Dl_apply, D_decomp hN, Finset.sum_add_distrib]
  rw [hsplit]
  have hS : 0 ≤ ∑ y, ‖ψ y‖ ^ 2 := Finset.sum_nonneg (fun y _ => sq_nonneg _)
  calc _ ≤ 3 * (‖∑ y, zSum x y r (ProjLevel N r (ψ y))‖ ^ 2 + ‖∑ y, hZero x y r (ψ y)‖ ^ 2 +
          ‖∑ y, hMinus x y r (ψ y)‖ ^ 2) := norm_add3_sq _ _ _
    _ ≤ 3 * (64 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2 + 32 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2 +
          24 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2) := by
        have : 64 / ((N : ℝ) - r) * ∑ y, ‖ProjLevel N r (ψ y)‖ ^ 2 ≤
            64 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2 := mul_le_mul_of_nonneg_left hP (by positivity)
        have hz' := le_trans hz this
        linarith
    _ = 360 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2 := by field_simp; ring

/-- `D_{y,r} ψ` lives on the levels `r − 1, r, r + 1`. -/
lemma Dl_support (hN : 1 ≤ N) (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N)))
    (g : PartialPerm N) (hg : size g ∉ Finset.Icc (r - 1) (r + 1)) : Dl x y r ψ g = 0 := by
  have hφ : ProjLevel N r ψ ∈ Hlevel N r := ProjLevel_mem r ψ
  have haL : Vr N r (ProjLevel N r ψ) ∈ Lsub N r := Kr_le_Lsub r (Vr_mem_Kr r _)
  have hM := eq_sum_Lproj_of_blP (blP_compM (x := x) (y := y) haL)
  rw [Dl_apply, Vmap_level_eq hN hφ, Vmap_assertP_eq hN x y hφ, PiLp.sub_apply, sum_apply']
  rw [hM, sum_apply']
  simp only [Lproj_apply]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro s hs
    apply Lsub_coord (Vr_mem s _)
    intro e; rw [e] at hg; exact hg hs
  · intro j hj
    rw [if_neg]
    intro e; rw [e] at hg; exact hg hj

end W31P

namespace W31P

variable {N : ℕ}

lemma factor3 (t : ℕ) (w : ℕ → Hil (PartialPerm N))
    (hw : ∀ r, ∀ g, size g ∉ Finset.Icc (r - 1) (r + 1) → w r g = 0) :
    ‖∑ r ∈ Finset.range (t + 1), w r‖ ^ 2 ≤ 3 * ∑ r ∈ Finset.range (t + 1), ‖w r‖ ^ 2 := by
  have hpt : ∀ g : PartialPerm N, ‖(∑ r ∈ Finset.range (t + 1), w r) g‖ ^ 2 ≤
      3 * ∑ r ∈ Finset.range (t + 1), ‖w r g‖ ^ 2 := by
    intro g
    set k := size g
    set S := (Finset.range (t + 1)).filter (fun r => k ∈ Finset.Icc (r - 1) (r + 1)) with hSdef
    have hsum : (∑ r ∈ Finset.range (t + 1), w r) g = ∑ r ∈ S, w r g := by
      rw [sum_apply', hSdef, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      split_ifs with hk
      · rfl
      · exact hw r g hk
    have hcard : S.card ≤ 3 := by
      have hsub : S ⊆ Finset.Icc (k - 1) (k + 1) := by
        intro r hr
        rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hr
        rw [Finset.mem_Icc]; omega
      calc S.card ≤ (Finset.Icc (k - 1) (k + 1)).card := Finset.card_le_card hsub
        _ ≤ 3 := by rw [Nat.card_Icc]; omega
    have hS : S ⊆ Finset.range (t + 1) := Finset.filter_subset _ _
    rw [hsum]
    calc ‖∑ r ∈ S, w r g‖ ^ 2 ≤ (∑ r ∈ S, ‖w r g‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ S.card * ∑ r ∈ S, ‖w r g‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 3 * ∑ r ∈ S, ‖w r g‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun r _ => sq_nonneg _))
          exact_mod_cast hcard
      _ ≤ 3 * ∑ r ∈ Finset.range (t + 1), ‖w r g‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun r _ _ => sq_nonneg _)
  rw [norm_sq_eq_sum]
  calc ∑ g, ‖(∑ r ∈ Finset.range (t + 1), w r) g‖ ^ 2
      ≤ ∑ g, 3 * ∑ r ∈ Finset.range (t + 1), ‖w r g‖ ^ 2 := Finset.sum_le_sum (fun g _ => hpt g)
    _ = 3 * ∑ r ∈ Finset.range (t + 1), ‖w r‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [norm_sq_eq_sum]

lemma sum_levels_le (t : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ r ∈ Finset.range (t + 1), ‖ProjLevel N r ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have hlev : ∑ r ∈ Finset.range (t + 1), ‖ProjLevel N r ψ‖ ^ 2 = ‖ProjLe N t ψ‖ ^ 2 := by
    rw [ProjLe_eq_sum, ContinuousLinearMap.sum_apply, norm_sq_sum_orth]
    intro i _ j _ hij
    exact level_orth' hij (ProjLevel_mem i ψ) (ProjLevel_mem j ψ)
  rw [hlev]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ ψ) 2

lemma coef_mono {N t r : ℕ} (h : 3 * t + 2 ≤ N) (hr : r ≤ t) :
    360 / ((N : ℝ) - r) ≤ 360 / ((N : ℝ) - t) := by
  have hR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

lemma Dsum_col (hN : 1 ≤ N) {t : ℕ} (h : 3 * t + 2 ≤ N) (x : Fin N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ y, ‖∑ r ∈ Finset.range (t + 1), Dl x y r ψ‖ ^ 2 ≤ 1080 / ((N : ℝ) - t) * ‖ψ‖ ^ 2 := by
  have hR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hm : (0 : ℝ) < (N : ℝ) - t := by linarith
  calc ∑ y, ‖∑ r ∈ Finset.range (t + 1), Dl x y r ψ‖ ^ 2
      ≤ ∑ y, 3 * ∑ r ∈ Finset.range (t + 1), ‖Dl x y r ψ‖ ^ 2 :=
        Finset.sum_le_sum (fun y _ => factor3 t (fun r => Dl x y r ψ)
          (fun r g hg => Dl_support hN x y r ψ g hg))
    _ = 3 * ∑ r ∈ Finset.range (t + 1), ∑ y, ‖Dl x y r (ProjLevel N r ψ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Dl_proj]
    _ ≤ 3 * ∑ r ∈ Finset.range (t + 1), 360 / ((N : ℝ) - t) * ‖ProjLevel N r ψ‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum (fun r hr => ?_)
        have hrt : r ≤ t := by have := Finset.mem_range.mp hr; omega
        exact le_trans (Dl_col hN (by omega) x _)
          (mul_le_mul_of_nonneg_right (coef_mono h hrt) (sq_nonneg _))
    _ = 1080 / ((N : ℝ) - t) * ∑ r ∈ Finset.range (t + 1), ‖ProjLevel N r ψ‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 1080 / ((N : ℝ) - t) * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_levels_le t ψ) (by positivity)

lemma Dsum_row (hN : 1 ≤ N) {t : ℕ} (h : 3 * t + 2 ≤ N) (x : Fin N)
    (ψ : Fin N → Hil (Equiv.Perm (Fin N))) :
    ‖∑ y, ∑ r ∈ Finset.range (t + 1), Dl x y r (ψ y)‖ ^ 2 ≤
      1080 / ((N : ℝ) - t) * ∑ y, ‖ψ y‖ ^ 2 := by
  have hR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hm : (0 : ℝ) < (N : ℝ) - t := by linarith
  rw [Finset.sum_comm]
  have hsupp : ∀ r, ∀ g, size g ∉ Finset.Icc (r - 1) (r + 1) →
      (∑ y, Dl x y r (ψ y)) g = 0 := by
    intro r g hg
    rw [sum_apply']
    exact Finset.sum_eq_zero (fun y _ => Dl_support hN x y r (ψ y) g hg)
  calc ‖∑ r ∈ Finset.range (t + 1), ∑ y, Dl x y r (ψ y)‖ ^ 2
      ≤ 3 * ∑ r ∈ Finset.range (t + 1), ‖∑ y, Dl x y r (ψ y)‖ ^ 2 :=
        factor3 t (fun r => ∑ y, Dl x y r (ψ y)) hsupp
    _ = 3 * ∑ r ∈ Finset.range (t + 1), ‖∑ y, Dl x y r (ProjLevel N r (ψ y))‖ ^ 2 := by
        simp only [Dl_proj]
    _ ≤ 3 * ∑ r ∈ Finset.range (t + 1),
          360 / ((N : ℝ) - t) * ∑ y, ‖ProjLevel N r (ψ y)‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum (fun r hr => ?_)
        have hrt : r ≤ t := by have := Finset.mem_range.mp hr; omega
        exact le_trans (Dl_row hN (by omega) x _)
          (mul_le_mul_of_nonneg_right (coef_mono h hrt)
            (Finset.sum_nonneg (fun y _ => sq_nonneg _)))
    _ = 1080 / ((N : ℝ) - t) * ∑ y, ∑ r ∈ Finset.range (t + 1), ‖ProjLevel N r (ψ y)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; ring
    _ ≤ 1080 / ((N : ℝ) - t) * ∑ y, ‖ψ y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun y _ => sum_levels_le t (ψ y))

end W31P

namespace W31P

variable {N : ℕ}

noncomputable def slc {C R : Type} (Φ : Hil (C × R)) (c : C) : Hil R :=
  WithLp.toLp 2 (fun r => Φ (c, r))

lemma slc_apply {C R : Type} (Φ : Hil (C × R)) (c : C) (r : R) : slc Φ c r = Φ (c, r) := rfl

lemma opTensor_one_left_apply' {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T : Hil X →L[ℂ] Hil Y) (Φ : Hil (A × X)) (a : A) (y : Y) :
    opTensor (1 : Hil A →L[ℂ] Hil A) T Φ (a, y) = T (slc Φ a) y := by
  rw [opTensor_apply, clm_apply_eq_sum T (slc Φ a), sum_apply', Fintype.sum_prod_type]
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [slc]
  · intro b _ hb
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hb, Ne.symm hb]
  · simp

lemma norm_sq_slc {C R : Type} [Fintype C] [Fintype R] (Φ : Hil (C × R)) :
    ‖Φ‖ ^ 2 = ∑ c, ‖slc Φ c‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [norm_sq_eq_sum]; rfl

lemma slc_opTensor_one {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (T : Hil X →L[ℂ] Hil Y) (Φ : Hil (A × X)) (a : A) :
    slc (opTensor (1 : Hil A →L[ℂ] Hil A) T Φ) a = T (slc Φ a) := by
  ext y; rw [slc_apply, opTensor_one_left_apply']

lemma slc_opTensor_swap (y : Fin N) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (D : Hil X →L[ℂ] Hil Y) (Φ : Hil (Ans N × X)) (b : Ans N) :
    slc (opTensor (swapOp y) D Φ) b = D (slc Φ (Equiv.swap none (some y) b)) := by
  have hfac : opTensor (swapOp y) D =
      (opTensor (swapOp y) (1 : Hil Y →L[ℂ] Hil Y)).comp
        (opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) D) := by
    rw [opTensor_comp]; rfl
  ext g
  rw [slc_apply, hfac, ContinuousLinearMap.comp_apply, opTensor_one_right_apply, swapOp_apply]
  show opTensor (1 : Hil (Ans N) →L[ℂ] Hil (Ans N)) D Φ (Equiv.swap none (some y) b, g) = _
  rw [opTensor_one_left_apply']

lemma slc_add {C R : Type} (u v : Hil (C × R)) (c : C) : slc (u + v) c = slc u c + slc v c := rfl

lemma slc_sub {C R : Type} (u v : Hil (C × R)) (c : C) : slc (u - v) c = slc u c - slc v c := rfl

lemma slc_sum {C R I : Type} (s : Finset I) (f : I → Hil (C × R)) (c : C) :
    slc (∑ i ∈ s, f i) c = ∑ i ∈ s, slc (f i) c := by
  ext r; rw [slc_apply, sum_apply', sum_apply']; rfl

/-- `D_y = (M_y V − V Q_y) Π_{≤t}`. -/
noncomputable def Dt (x y : Fin N) (t : ℕ) : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (PartialPerm N) :=
  ((compM x y).comp (Vmap N) - (Vmap N).comp (assertP x y)).comp (ProjLe N t)

lemma Dt_eq_sum (x y : Fin N) (t : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    Dt x y t w = ∑ r ∈ Finset.range (t + 1), Dl x y r w := by
  unfold Dt
  rw [ProjLe_eq_sum, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.sum_apply]
  rfl

lemma sum_Dt_zero (x : Fin N) (t : ℕ) (w : Hil (Equiv.Perm (Fin N))) : ∑ y, Dt x y t w = 0 := by
  unfold Dt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
  exact sum_D_zero x _

lemma slc_queryErr (x : Fin N) (t : ℕ) (Φ : Hil (Ans N × Equiv.Perm (Fin N))) (b : Ans N) :
    slc (queryErr (Vmap N) (cpOAt x) (purP x) t Φ) b =
      ∑ y, Dt x y t (slc Φ (Equiv.swap none (some y) b)) := by
  unfold queryErr cpOAt purP
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, slc_sub, slc_add, slc_sum,
    slc_opTensor_one, slc_opTensor_swap, compMBot_Vmap, zero_add, map_sum]
  rw [← Finset.sum_sub_distrib]
  rfl

lemma Dt_col (hN : 1 ≤ N) {t : ℕ} (h : 3 * t + 2 ≤ N) (x : Fin N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ y, ‖Dt x y t ψ‖ ^ 2 ≤ 1080 / ((N : ℝ) - t) * ‖ψ‖ ^ 2 := by
  simp only [Dt_eq_sum]; exact Dsum_col hN h x ψ

lemma Dt_row (hN : 1 ≤ N) {t : ℕ} (h : 3 * t + 2 ≤ N) (x : Fin N)
    (ψ : Fin N → Hil (Equiv.Perm (Fin N))) :
    ‖∑ y, Dt x y t (ψ y)‖ ^ 2 ≤ 1080 / ((N : ℝ) - t) * ∑ y, ‖ψ y‖ ^ 2 := by
  simp only [Dt_eq_sum]; exact Dsum_row hN h x ψ

end W31P

namespace W31P

variable {N : ℕ}

lemma swap_none_some (y : Fin N) : Equiv.swap (none : Option (Fin N)) (some y) none = some y :=
  Equiv.swap_apply_left _ _

lemma swap_some_some (y z : Fin N) :
    Equiv.swap (none : Option (Fin N)) (some y) (some z) = if y = z then none else some z := by
  split_ifs with hyz
  · subst hyz; exact Equiv.swap_apply_right _ _
  · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa [eq_comm] using hyz)

lemma queryErr_sq (hN : 1 ≤ N) {t : ℕ} (h : 3 * t + 2 ≤ N) (x : Fin N)
    (Φ : Hil (Ans N × Equiv.Perm (Fin N))) :
    ‖queryErr (Vmap N) (cpOAt x) (purP x) t Φ‖ ^ 2 ≤ 3 * (1080 / ((N : ℝ) - t)) * ‖Φ‖ ^ 2 := by
  set κ := 1080 / ((N : ℝ) - t) with hκ
  have hR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hκ0 : 0 ≤ κ := by rw [hκ]; apply div_nonneg (by norm_num); linarith
  set Φ0 := slc Φ none with hΦ0
  set Φs : Fin N → Hil (Equiv.Perm (Fin N)) := fun z => slc Φ (some z) with hΦs
  rw [norm_sq_slc, norm_sq_slc Φ, Fintype.sum_option, Fintype.sum_option]
  simp only [slc_queryErr, swap_none_some, swap_some_some]
  -- the `⊥` answer component
  have hA : ‖∑ y, Dt x y t (slc Φ (some y))‖ ^ 2 ≤ κ * ∑ y, ‖slc Φ (some y)‖ ^ 2 :=
    Dt_row hN h x (fun y => slc Φ (some y))
  -- the `z` answer components
  have hB : ∀ z : Fin N, ∑ y, Dt x y t (slc Φ (if y = z then none else some z)) =
      Dt x z t Φ0 - Dt x z t (Φs z) := by
    intro z
    have e : ∀ y, Dt x y t (slc Φ (if y = z then none else some z)) =
        Dt x y t (Φs z) + (if y = z then Dt x y t Φ0 - Dt x y t (Φs z) else 0) := by
      intro y
      split_ifs with hyz
      · subst hyz; simp [hΦ0]
      · simp [hΦs]
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, sum_Dt_zero,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), zero_add]
  simp only [hB]
  have hC : ∀ z : Fin N, ‖Dt x z t Φ0 - Dt x z t (Φs z)‖ ^ 2 ≤
      2 * ‖Dt x z t Φ0‖ ^ 2 + 2 * ‖Dt x z t (Φs z)‖ ^ 2 := by
    intro z
    have h1 := norm_sub_le (Dt x z t Φ0) (Dt x z t (Φs z))
    nlinarith [norm_nonneg (Dt x z t Φ0 - Dt x z t (Φs z)), norm_nonneg (Dt x z t Φ0),
      norm_nonneg (Dt x z t (Φs z)), sq_nonneg (‖Dt x z t Φ0‖ - ‖Dt x z t (Φs z)‖)]
  have hD : ∑ z, ‖Dt x z t Φ0‖ ^ 2 ≤ κ * ‖Φ0‖ ^ 2 := Dt_col hN h x Φ0
  have hE : ∀ z, ‖Dt x z t (Φs z)‖ ^ 2 ≤ κ * ‖Φs z‖ ^ 2 := by
    intro z
    calc ‖Dt x z t (Φs z)‖ ^ 2 ≤ ∑ y, ‖Dt x y t (Φs z)‖ ^ 2 :=
          Finset.single_le_sum (f := fun y => ‖Dt x y t (Φs z)‖ ^ 2)
            (fun y _ => sq_nonneg _) (Finset.mem_univ z)
      _ ≤ κ * ‖Φs z‖ ^ 2 := Dt_col hN h x (Φs z)
  have hF : ∑ z, ‖Dt x z t Φ0 - Dt x z t (Φs z)‖ ^ 2 ≤
      2 * (κ * ‖Φ0‖ ^ 2) + 2 * (κ * ∑ z, ‖Φs z‖ ^ 2) := by
    calc ∑ z, ‖Dt x z t Φ0 - Dt x z t (Φs z)‖ ^ 2
        ≤ ∑ z, (2 * ‖Dt x z t Φ0‖ ^ 2 + 2 * ‖Dt x z t (Φs z)‖ ^ 2) :=
          Finset.sum_le_sum (fun z _ => hC z)
      _ = 2 * ∑ z, ‖Dt x z t Φ0‖ ^ 2 + 2 * ∑ z, ‖Dt x z t (Φs z)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (κ * ‖Φ0‖ ^ 2) + 2 * (κ * ∑ z, ‖Φs z‖ ^ 2) := by
          have : ∑ z, ‖Dt x z t (Φs z)‖ ^ 2 ≤ κ * ∑ z, ‖Φs z‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun z _ => hE z)
          linarith
  have hS : 0 ≤ ∑ z, ‖Φs z‖ ^ 2 := Finset.sum_nonneg (fun z _ => sq_nonneg _)
  have hA' : ‖∑ y, Dt x y t (slc Φ (some y))‖ ^ 2 ≤ κ * ∑ z, ‖Φs z‖ ^ 2 := hA
  have h0 : 0 ≤ κ * ‖Φ0‖ ^ 2 := mul_nonneg hκ0 (sq_nonneg _)
  have hgoal : ‖∑ y, Dt x y t (slc Φ (some y))‖ ^ 2 +
      ∑ z, ‖Dt x z t Φ0 - Dt x z t (Φs z)‖ ^ 2 ≤ 3 * κ * (‖Φ0‖ ^ 2 + ∑ z, ‖Φs z‖ ^ 2) := by
    nlinarith
  exact hgoal

end W31P

theorem solution {N t : ℕ} (h : 3 * t + 2 ≤ N) (x : Fin N) :
    ‖queryErr (Vmap N) (cpOAt x) (purP x) t‖ ≤ 60 / Real.sqrt ((N : ℝ) - t) := by
  have hN : 1 ≤ N := by omega
  have hR : (3 * t + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hm : (0 : ℝ) < (N : ℝ) - t := by linarith
  have hs : 0 < Real.sqrt ((N : ℝ) - t) := Real.sqrt_pos.mpr hm
  have hc : 0 ≤ 60 / Real.sqrt ((N : ℝ) - t) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hc (fun Φ => ?_)
  have h1 := W31P.queryErr_sq hN h x Φ
  have h2 : 3 * (1080 / ((N : ℝ) - t)) * ‖Φ‖ ^ 2 ≤ (60 / Real.sqrt ((N : ℝ) - t) * ‖Φ‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hm.le]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm.le
    norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (le_trans h1 h2)
