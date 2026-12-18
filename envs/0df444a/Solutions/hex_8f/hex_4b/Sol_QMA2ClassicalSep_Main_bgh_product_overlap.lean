-- Prove2me | solution 1 for QMA2ClassicalSep.Main.bgh_product_overlap
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:16:39.305482+00:00
-- url     : https://prove2.me/submissions/f7829014-e7b4-4ece-88ba-fc39e6adfc0c

import Definitions.hex_65.hex_ce.Def_QMA2ClassicalSep_Main_HardDist

open scoped BigOperators ComplexConjugate
open Matrix

open QMA2ClassicalSep.Main
open Finset Equiv

namespace BGH

/-- the sign of the pair `(i, j)` under `g` -/
def sgnf (g : Fin 4 → ℕ) (i j : Fin 4) : ℤ :=
  if g i < g j then 1 else if g j < g i then -1 else 0

theorem sgnf_antisymm (g : Fin 4 → ℕ) (i j : Fin 4) : sgnf g i j = -sgnf g j i := by
  unfold sgnf
  by_cases h1 : g i < g j
  · have h2 : ¬ g j < g i := by omega
    simp [h1, h2]
  · by_cases h2 : g j < g i
    · simp [h1, h2]
    · simp [h1, h2]

theorem sgnf_eq_pow (g : Fin 4 → ℕ) (i j : Fin 4) (h : g i ≠ g j) :
    sgnf g i j = (-1) ^ (if g j < g i then 1 else 0) := by
  unfold sgnf
  by_cases h1 : g i < g j
  · have h2 : ¬ g j < g i := by omega
    simp [h1, h2]
  · have h2 : g j < g i := by omega
    simp [h1, h2]

theorem inversions_eq (g : Fin 4 → ℕ) : inversions g =
    (if g 1 < g 0 then 1 else 0) + (if g 2 < g 0 then 1 else 0) + (if g 3 < g 0 then 1 else 0) +
    (if g 2 < g 1 then 1 else 0) + (if g 3 < g 1 then 1 else 0) + (if g 3 < g 2 then 1 else 0) := by
  unfold inversions
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.reduceLT, false_and, true_and, if_false]
  ring

theorem sortSign_eq_prod (g : Fin 4 → ℕ) (hg : Function.Injective g) :
    sortSign g = ∏ j : Fin 4, ∏ i ∈ Finset.Iio j, sgnf g i j := by
  have hne : ∀ i j : Fin 4, i ≠ j → g i ≠ g j := fun i j h h' => h (hg h')
  have e1 : Finset.Iio (0 : Fin 4) = ∅ := by decide
  have e2 : Finset.Iio (1 : Fin 4) = {0} := by decide
  have e3 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
  have e4 : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by decide
  rw [Fin.prod_univ_four, e1, e2, e3, e4]
  simp only [Finset.prod_empty, Finset.prod_singleton, one_mul]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [sgnf_eq_pow g 0 1 (hne 0 1 (by decide)), sgnf_eq_pow g 0 2 (hne 0 2 (by decide)),
    sgnf_eq_pow g 1 2 (hne 1 2 (by decide)), sgnf_eq_pow g 0 3 (hne 0 3 (by decide)),
    sgnf_eq_pow g 1 3 (hne 1 3 (by decide)), sgnf_eq_pow g 2 3 (hne 2 3 (by decide))]
  unfold sortSign
  rw [inversions_eq]
  simp only [pow_add]
  ring

theorem sortSign_comp (g : Fin 4 → ℕ) (hg : Function.Injective g) (σ : Perm (Fin 4)) :
    sortSign (g ∘ σ) = (Perm.sign σ : ℤ) * sortSign g := by
  rw [sortSign_eq_prod g hg, sortSign_eq_prod (g ∘ σ) (hg.comp σ.injective)]
  exact σ.prod_Iio_comp_eq_sign_mul_prod (sgnf_antisymm g)

variable {N : ℕ}

/-- composition with a permutation as an equivalence of tuple spaces -/
def permArrow (σ : Perm (Fin 4)) : (Fin 4 → Fin N) ≃ (Fin 4 → Fin N) :=
  Equiv.arrowCongr σ.symm (Equiv.refl _)

theorem permArrow_apply (σ : Perm (Fin 4)) (x : Fin 4 → Fin N) : permArrow σ x = x ∘ σ := by
  funext k; simp [permArrow, Equiv.arrowCongr_apply]

theorem sum_comp_perm {M : Type*} [AddCommMonoid M] (σ : Perm (Fin 4)) (f : (Fin 4 → Fin N) → M) :
    ∑ x, f (x ∘ σ) = ∑ x, f x := by
  rw [← Equiv.sum_comp (permArrow σ) f]
  simp only [permArrow_apply]

/-- antisymmetrization of an amplitude on 4-tuples -/
noncomputable def G (u : (Fin 4 → Fin N) → ℂ) (x : Fin 4 → Fin N) : ℂ :=
  ∑ σ : Perm (Fin 4), ((Perm.sign σ : ℤ) : ℂ) * u (x ∘ σ)

theorem G_comp (u : (Fin 4 → Fin N) → ℂ) (x : Fin 4 → Fin N) (τ : Perm (Fin 4)) :
    G u (x ∘ τ) = ((Perm.sign τ : ℤ) : ℂ) * G u x := by
  unfold G
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul]
  have h1 : (x ∘ ⇑τ) ∘ ⇑(τ⁻¹ * σ) = x ∘ ⇑σ := by
    funext k; simp
  rw [h1]
  ring

theorem G_noninj (u : (Fin 4 → Fin N) → ℂ) (x : Fin 4 → Fin N) (hx : ¬ Function.Injective x) :
    G u x = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
    by_contra h
    push Not at h
    exact hx (fun i j hij => h i j hij)
  have hfix : x ∘ ⇑(Equiv.swap i j) = x := by
    funext k
    simp only [Function.comp_apply]
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left]; exact hij.symm
    · rcases eq_or_ne k j with rfl | hkj
      · rw [Equiv.swap_apply_right]; exact hij
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := G_comp u x (Equiv.swap i j)
  rw [hfix, Perm.sign_swap hne] at h
  simp at h
  linear_combination h / 2

theorem expect_sum_proj {ι κ : Type*} [Fintype ι] (S : Finset κ) (a : κ → ι → ℂ) (v : ι → ℂ) :
    QMA2ClassicalSep.Main.expect (∑ Q ∈ S, Matrix.vecMulVec (a Q) (star (a Q))) v =
      ∑ Q ∈ S, Complex.normSq (∑ j, star (a Q j) * v j) := by
  unfold QMA2ClassicalSep.Main.expect
  have h1 : star v ⬝ᵥ ((∑ Q ∈ S, Matrix.vecMulVec (a Q) (star (a Q))).mulVec v) =
      ∑ Q ∈ S, ((Complex.normSq (∑ j, star (a Q j) * v j) : ℝ) : ℂ) := by
    have hM : ∀ i j, (∑ Q ∈ S, Matrix.vecMulVec (a Q) (star (a Q))) i j =
        ∑ Q ∈ S, a Q i * star (a Q j) := by
      intro i j
      rw [Matrix.sum_apply]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    simp only [Matrix.mulVec, dotProduct, hM, Pi.star_apply]
    have key : ∀ i j, star (v i) * ((∑ Q ∈ S, a Q i * star (a Q j)) * v j) =
        ∑ Q ∈ S, star (v i) * a Q i * (star (a Q j) * v j) := by
      intro i j
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun Q _ => by ring)
    calc ∑ i, star (v i) * ∑ j, (∑ Q ∈ S, a Q i * star (a Q j)) * v j
        = ∑ i, ∑ j, ∑ Q ∈ S, star (v i) * a Q i * (star (a Q j) * v j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => key i j)
      _ = ∑ i, ∑ Q ∈ S, ∑ j, star (v i) * a Q i * (star (a Q j) * v j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ Q ∈ S, ∑ i, ∑ j, star (v i) * a Q i * (star (a Q j) * v j) := Finset.sum_comm
      _ = ∑ Q ∈ S, ((Complex.normSq (∑ j, star (a Q j) * v j) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl (fun Q _ => ?_)
          rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          simp only [map_mul, Complex.star_def, Complex.conj_conj]
          ring
  rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- 4-tuples as functions -/
def tup : (Fin 4 → Fin N) ≃ (Fin N × Fin N) × (Fin N × Fin N) where
  toFun x := ((x 0, x 1), (x 2, x 3))
  invFun i := ![i.1.1, i.1.2, i.2.1, i.2.2]
  left_inv x := by funext k; fin_cases k <;> rfl
  right_inv i := rfl

theorem tup_apply (x : Fin 4 → Fin N) : tup x = ((x 0, x 1), (x 2, x 3)) := rfl

/-- the sorting sign of a tuple -/
noncomputable def sx (x : Fin 4 → Fin N) : ℤ := sortSign (fun k => ((x k : Fin N) : ℕ))

/-- the injective tuples with image `Q` -/
noncomputable def FQ (Q : Finset (Fin N)) : Finset (Fin 4 → Fin N) :=
  univ.filter (fun x => Function.Injective x ∧ univ.image x = Q)

theorem altQ_tup (Q : Finset (Fin N)) (x : Fin 4 → Fin N) :
    altQ N Q (tup x) = if Function.Injective x ∧ univ.image x = Q then
      ((sx x : ℤ) : ℂ) / (Real.sqrt 24 : ℂ) else 0 := by
  have hf : (![(tup x).1.1.val, (tup x).1.2.val, (tup x).2.1.val, (tup x).2.2.val] : Fin 4 → ℕ) =
      fun k => ((x k : Fin N) : ℕ) := by
    funext k; fin_cases k <;> rfl
  have hs : ({(tup x).1.1, (tup x).1.2, (tup x).2.1, (tup x).2.2} : Finset (Fin N)) = univ.image x := by
    ext a
    simp only [tup_apply, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  have hinj : Function.Injective (fun k => ((x k : Fin N) : ℕ)) ↔ Function.Injective x :=
    Fin.val_injective.of_comp_iff x
  unfold altQ
  simp only []
  rw [hf, hs]
  simp only [hinj]
  rfl

theorem sx_comp (x : Fin 4 → Fin N) (hx : Function.Injective x) (σ : Perm (Fin 4)) :
    sx (x ∘ σ) = (Perm.sign σ : ℤ) * sx x := by
  unfold sx
  exact sortSign_comp (fun k => ((x k : Fin N) : ℕ)) ((Fin.val_injective.of_comp_iff x).mpr hx) σ

theorem sx_sq (x : Fin 4 → Fin N) : ((sx x : ℤ) : ℂ) * ((sx x : ℤ) : ℂ) = 1 := by
  unfold sx sortSign
  rw [← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem sum_FQ (u : (Fin 4 → Fin N) → ℂ) (x : Fin 4 → Fin N) (hx : Function.Injective x) :
    ∑ y ∈ FQ (univ.image x), ((sx y : ℤ) : ℂ) * u y = ((sx x : ℤ) : ℂ) * G u x := by
  unfold G
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun σ _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [FQ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hx.comp σ.injective, ?_⟩
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨σ k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨σ.symm k, by simp⟩
  · intro σ₁ _ σ₂ _ h
    ext k
    exact congrArg Fin.val (hx (congrFun h k))
  · intro y hy
    simp only [FQ, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hyinj, hyim⟩ := hy
    have hex : ∀ k, ∃ j, x j = y k := by
      intro k
      have : y k ∈ univ.image x := by rw [← hyim]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      simpa using this
    let f : Fin 4 → Fin 4 := fun k => Classical.choose (hex k)
    have hf : ∀ k, x (f k) = y k := fun k => Classical.choose_spec (hex k)
    have hfinj : Function.Injective f := by
      intro k₁ k₂ h
      apply hyinj
      rw [← hf k₁, ← hf k₂, h]
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), Finset.mem_univ _, ?_⟩
    funext k
    simp [hf]
  · intro σ _
    rw [sx_comp x hx σ]
    push_cast
    ring

theorem sum_powerset_FQ (φ : (Fin 4 → Fin N) → ℂ) :
    ∑ Q ∈ (univ : Finset (Fin N)).powersetCard 4, ∑ x ∈ FQ Q, φ x =
      ∑ x ∈ univ.filter (fun x : Fin 4 → Fin N => Function.Injective x), φ x := by
  have hmaps : ∀ x ∈ univ.filter (fun x : Fin 4 → Fin N => Function.Injective x),
      univ.image x ∈ (univ : Finset (Fin N)).powersetCard 4 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hx]
    simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  unfold FQ
  rw [Finset.filter_filter]

/-- the product amplitude on 4-tuples -/
def w (α β : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) : ℂ := α (x 0, x 1) * β (x 2, x 3)

theorem coef_eq (α β : Fin N × Fin N → ℂ) (Q : Finset (Fin N)) :
    ∑ i, star (altQ N Q i) * (α i.1 * β i.2) =
      (1 / (Real.sqrt 24 : ℂ)) * ∑ x ∈ FQ Q, ((sx x : ℤ) : ℂ) * w α β x := by
  rw [← Equiv.sum_comp tup]
  simp only [altQ_tup]
  rw [Finset.mul_sum, FQ, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · have hs : star (((sx x : ℤ) : ℂ) / (Real.sqrt 24 : ℂ)) = ((sx x : ℤ) : ℂ) / (Real.sqrt 24 : ℂ) := by
      rw [star_div₀]
      simp only [Complex.star_def, map_intCast, Complex.conj_ofReal]
    rw [hs, w, tup_apply]
    ring
  · simp

theorem expect_eq_K (α β : Fin N × Fin N → ℂ) :
    QMA2ClassicalSep.Main.expect (projAlt N) (fun i => α i.1 * β i.2) =
      (1 / 24) * (∑ x, star (w α β x) * G (w α β) x).re := by
  unfold projAlt
  rw [expect_sum_proj]
  simp only [coef_eq]
  have h24 : Complex.normSq (1 / (Real.sqrt 24 : ℂ)) = 1 / 24 := by
    rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num)]
  have h1 : ∀ z : ℂ, Complex.normSq ((1 / (Real.sqrt 24 : ℂ)) * z) =
      (1 / 24) * (z * starRingEnd ℂ z).re := by
    intro z
    rw [Complex.normSq_mul, h24, Complex.mul_conj, Complex.ofReal_re]
  simp only [h1]
  rw [← Finset.mul_sum, ← Complex.re_sum]
  congr 1
  -- the sum over subsets
  have h2 : ∑ Q ∈ (univ : Finset (Fin N)).powersetCard 4,
      (∑ x ∈ FQ Q, ((sx x : ℤ) : ℂ) * w α β x) * starRingEnd ℂ (∑ x ∈ FQ Q, ((sx x : ℤ) : ℂ) * w α β x) =
      ∑ x ∈ univ.filter (fun x : Fin 4 → Fin N => Function.Injective x),
        w α β x * starRingEnd ℂ (G (w α β) x) := by
    rw [← sum_powerset_FQ]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' := hx
    simp only [FQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    obtain ⟨hxinj, hxim⟩ := hx'
    have hdQ : ∑ y ∈ FQ Q, ((sx y : ℤ) : ℂ) * w α β y = ((sx x : ℤ) : ℂ) * G (w α β) x := by
      rw [← hxim]
      exact sum_FQ (w α β) x hxinj
    rw [hdQ, map_mul, map_intCast]
    have := sx_sq x
    linear_combination (w α β x * starRingEnd ℂ (G (w α β) x)) * this
  rw [h2]
  have h3 : ∑ x ∈ univ.filter (fun x : Fin 4 → Fin N => Function.Injective x),
        w α β x * starRingEnd ℂ (G (w α β) x) = ∑ x, w α β x * starRingEnd ℂ (G (w α β) x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with h
    · rfl
    · rw [G_noninj _ x h, map_zero, mul_zero]
  rw [h3]
  have h4 : ∀ x, (w α β x * starRingEnd ℂ (G (w α β) x)) =
      starRingEnd ℂ (star (w α β x) * G (w α β) x) := by
    intro x
    rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
  simp only [h4]
  rw [← map_sum, Complex.conj_re]

/-- the subgroup `S₂ × S₂` -/
def Hs : Finset (Perm (Fin 4)) := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

/-- left coset representatives of `Hs` -/
def Rs : Finset (Perm (Fin 4)) := {1, swap 0 2 * swap 1 3, swap 0 2, swap 0 3, swap 1 2, swap 1 3}

theorem coset_inj : ∀ r1 ∈ Rs, ∀ h1 ∈ Hs, ∀ r2 ∈ Rs, ∀ h2 ∈ Hs, r1 * h1 = r2 * h2 →
    r1 = r2 ∧ h1 = h2 := by decide

theorem sum_cosets {M : Type*} [AddCommMonoid M] (f : Perm (Fin 4) → M) :
    ∑ σ, f σ = ∑ r ∈ Rs, ∑ h ∈ Hs, f (r * h) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro p hp q hq h
    rw [Finset.mem_product] at hp hq
    obtain ⟨h1, h2⟩ := coset_inj p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2 h
    exact Prod.ext h1 h2
  · -- surjectivity by counting
    have hinj : Set.InjOn (fun p : Perm (Fin 4) × Perm (Fin 4) => p.1 * p.2) (Rs ×ˢ Hs : Finset _) := by
      intro p hp q hq h
      rw [Finset.mem_coe, Finset.mem_product] at hp hq
      obtain ⟨h1, h2⟩ := coset_inj p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2 h
      exact Prod.ext h1 h2
    have hcard : ((Rs ×ˢ Hs).image (fun p : Perm (Fin 4) × Perm (Fin 4) => p.1 * p.2)).card =
        (Finset.univ : Finset (Perm (Fin 4))).card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
        Fintype.card_perm]
      decide
    have heq : (Rs ×ˢ Hs).image (fun p : Perm (Fin 4) × Perm (Fin 4) => p.1 * p.2) = univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Finset.card_univ])
    intro σ _
    have : σ ∈ (Rs ×ˢ Hs).image (fun p : Perm (Fin 4) × Perm (Fin 4) => p.1 * p.2) := by
      rw [heq]; exact Finset.mem_univ _
    obtain ⟨p, hp, hpσ⟩ := Finset.mem_image.mp this
    exact ⟨p, hp, hpσ⟩

theorem sum_Hs {M : Type*} [AddCommMonoid M] (f : Perm (Fin 4) → M) :
    ∑ h ∈ Hs, f h = f 1 + f (swap 0 1) + f (swap 2 3) + f (swap 0 1 * swap 2 3) := by
  rw [Hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

theorem sum_Rs {M : Type*} [AddCommMonoid M] (f : Perm (Fin 4) → M) :
    ∑ r ∈ Rs, f r = f 1 + f (swap 0 2 * swap 1 3) + f (swap 0 2) + f (swap 0 3) + f (swap 1 2) +
      f (swap 1 3) := by
  rw [Rs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

theorem sign_sq (τ : Perm (Fin 4)) : ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem G_precomp (u : (Fin 4 → Fin N) → ℂ) (τ : Perm (Fin 4)) (x : Fin 4 → Fin N) :
    G (fun y => u (y ∘ τ)) x = ((Perm.sign τ : ℤ) : ℂ) * G u x := by
  unfold G
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul]
  have h1 : (x ∘ ⇑(σ * τ⁻¹)) ∘ ⇑τ = x ∘ ⇑σ := by
    funext k; simp
  rw [h1]
  ring

theorem pair_precomp (u v : (Fin 4 → Fin N) → ℂ) (τ : Perm (Fin 4)) :
    ∑ x, star (u (x ∘ τ)) * G v x = ((Perm.sign τ : ℤ) : ℂ) * ∑ x, star (u x) * G v x := by
  have h : ∀ x, G v x = ((Perm.sign τ : ℤ) : ℂ) * G v (x ∘ τ) := by
    intro x
    rw [G_comp, ← mul_assoc, sign_sq, one_mul]
  calc ∑ x, star (u (x ∘ τ)) * G v x
      = ∑ x, ((Perm.sign τ : ℤ) : ℂ) * (star (u (x ∘ τ)) * G v (x ∘ τ)) :=
        Finset.sum_congr rfl (fun x _ => by rw [h x]; ring)
    _ = ∑ x, ((Perm.sign τ : ℤ) : ℂ) * (star (u x) * G v x) :=
        sum_comp_perm τ (fun y => ((Perm.sign τ : ℤ) : ℂ) * (star (u y) * G v y))
    _ = ((Perm.sign τ : ℤ) : ℂ) * ∑ x, star (u x) * G v x := by rw [Finset.mul_sum]

/-- antisymmetric part of a two-register amplitude -/
noncomputable def asym (α : Fin N × Fin N → ℂ) : Fin N × Fin N → ℂ := fun p => (α p - α (p.2, p.1)) / 2

theorem sign_s01 : ((Perm.sign (swap (0 : Fin 4) 1) : ℤ) : ℂ) = -1 := by
  rw [Perm.sign_swap (by decide)]; simp
theorem sign_s23 : ((Perm.sign (swap (2 : Fin 4) 3) : ℤ) : ℂ) = -1 := by
  rw [Perm.sign_swap (by decide)]; simp
theorem sign_s0123 : ((Perm.sign (swap (0 : Fin 4) 1 * swap 2 3) : ℤ) : ℂ) = 1 := by
  rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; simp

theorem w_asym (α β : Fin N × Fin N → ℂ) (y : Fin 4 → Fin N) :
    w (asym α) (asym β) y = (1 / 4) * ∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * w α β (y ∘ h) := by
  rw [sum_Hs, sign_s01, sign_s23, sign_s0123]
  simp only [w, asym, Function.comp_apply, Perm.coe_one, id_eq, Perm.coe_mul, Perm.sign_one,
    Units.val_one, Int.cast_one]
  simp only [Equiv.swap_apply_def]
  simp only [Fin.reduceEq, if_false, if_true]
  ring

theorem G_asym (α β : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) :
    G (w (asym α) (asym β)) x = G (w α β) x := by
  have hfun : w (asym α) (asym β) = fun y => (1 / 4) * ∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * w α β (y ∘ h) := by
    funext y; exact w_asym α β y
  rw [hfun]
  have hlin : G (fun y => (1 / 4) * ∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * w α β (y ∘ h)) x =
      (1 / 4) * ∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * G (fun y => w α β (y ∘ h)) x := by
    unfold G
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    ring
  rw [hlin]
  simp only [G_precomp]
  have : ∀ h : Perm (Fin 4), ((Perm.sign h : ℤ) : ℂ) * (((Perm.sign h : ℤ) : ℂ) * G (w α β) x) =
      G (w α β) x := by
    intro h; rw [← mul_assoc, sign_sq, one_mul]
  simp only [this]
  rw [sum_Hs]
  ring

theorem pair_asym (α β : Fin N × Fin N → ℂ) (v : (Fin 4 → Fin N) → ℂ) :
    ∑ x, star (w α β x) * G v x = ∑ x, star (w (asym α) (asym β) x) * G v x := by
  have hst : ∀ x, star (w (asym α) (asym β) x) =
      (1 / 4) * ∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * star (w α β (x ∘ h)) := by
    intro x
    rw [w_asym, sum_Hs, sum_Hs, sign_s01, sign_s23, sign_s0123]
    simp only [Perm.sign_one, Units.val_one, Int.cast_one, star_mul, star_add, star_neg, star_one]
    have h1 : star ((1 / 4 : ℂ)) = 1 / 4 := by
      have e : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.star_def, Complex.conj_ofReal]
    rw [h1]
    ring
  simp only [hst]
  have e1 : ∀ x, (1 / 4 : ℂ) * (∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * star (w α β (x ∘ h))) * G v x =
      (1 / 4) * ∑ h ∈ Hs, ((Perm.sign h : ℤ) : ℂ) * (star (w α β (x ∘ h)) * G v x) := by
    intro x
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun h _ => by ring)
  simp only [e1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [pair_precomp]
  have e2 : ∀ h : Perm (Fin 4), ((Perm.sign h : ℤ) : ℂ) * (((Perm.sign h : ℤ) : ℂ) *
      ∑ x, star (w α β x) * G v x) = ∑ x, star (w α β x) * G v x := by
    intro h; rw [← mul_assoc, sign_sq, one_mul]
  simp only [e2]
  rw [sum_Hs]
  ring

theorem sum4 {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Fin N) → M) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [← Equiv.sum_comp tup.symm f, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Fintype.sum_prod_type]
  rfl

theorem sum4_perm {M : Type*} [AddCommMonoid M] (π : Perm (Fin 4)) (f : (Fin 4 → Fin N) → M) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, f (![a, b, c, d] ∘ π) := by
  rw [← sum_comp_perm π f, sum4]

theorem re_sum_sq_nonneg (X : Fin N → Fin N → Fin N → ℂ) :
    0 ≤ (∑ p, ∑ q, ∑ r, ∑ t, X p q r * star (X p q t)).re := by
  have h : ∀ p q, ∑ r, ∑ t, X p q r * star (X p q t) =
      ((Complex.normSq (∑ r, X p q r) : ℝ) : ℂ) := by
    intro p q
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Finset.sum_mul_sum, map_sum]
    rfl
  simp only [h, Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg _))

/-- the correlation `K(σ) = ⟨u, u ∘ σ⟩` -/
noncomputable def K (u : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) : ℂ := ∑ x, star (u x) * u (x ∘ σ)

noncomputable def p2031 : Perm (Fin 4) := Equiv.ofBijective (![2, 0, 3, 1] : Fin 4 → Fin 4) (by decide)
noncomputable def p0213 : Perm (Fin 4) := Equiv.ofBijective (![0, 2, 1, 3] : Fin 4 → Fin 4) (by decide)
noncomputable def p2013 : Perm (Fin 4) := Equiv.ofBijective (![2, 0, 1, 3] : Fin 4 → Fin 4) (by decide)
noncomputable def p0231 : Perm (Fin 4) := Equiv.ofBijective (![0, 2, 3, 1] : Fin 4 → Fin 4) (by decide)

theorem K_s02_nonneg (a b : Fin N × Fin N → ℂ) : 0 ≤ (K (w a b) (swap 0 2)).re := by
  unfold K
  rw [sum4_perm p2031]
  have : ∀ p q r t : Fin N, star (w a b (![p, q, r, t] ∘ p2031)) * w a b ((![p, q, r, t] ∘ p2031) ∘ swap 0 2) =
      (star (a (r, p)) * b (r, q)) * star (star (a (t, p)) * b (t, q)) := by
    intro p q r t
    simp only [w, Function.comp_apply, p2031, Equiv.ofBijective_apply, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true, Matrix.cons_val, star_mul, star_star]
    ring
  simp only [this]
  exact re_sum_sq_nonneg (fun p q r => star (a (r, p)) * b (r, q))

theorem K_s13_nonneg (a b : Fin N × Fin N → ℂ) : 0 ≤ (K (w a b) (swap 1 3)).re := by
  unfold K
  rw [sum4_perm p0213]
  have : ∀ p q r t : Fin N, star (w a b (![p, q, r, t] ∘ p0213)) * w a b ((![p, q, r, t] ∘ p0213) ∘ swap 1 3) =
      (star (a (p, r)) * b (q, r)) * star (star (a (p, t)) * b (q, t)) := by
    intro p q r t
    simp only [w, Function.comp_apply, p0213, Equiv.ofBijective_apply, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true, Matrix.cons_val, star_mul, star_star]
    ring
  simp only [this]
  exact re_sum_sq_nonneg (fun p q r => star (a (p, r)) * b (q, r))

theorem K_s03_nonneg (a b : Fin N × Fin N → ℂ) : 0 ≤ (K (w a b) (swap 0 3)).re := by
  unfold K
  rw [sum4_perm p2013]
  have : ∀ p q r t : Fin N, star (w a b (![p, q, r, t] ∘ p2013)) * w a b ((![p, q, r, t] ∘ p2013) ∘ swap 0 3) =
      (star (a (r, p)) * b (q, r)) * star (star (a (t, p)) * b (q, t)) := by
    intro p q r t
    simp only [w, Function.comp_apply, p2013, Equiv.ofBijective_apply, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true, Matrix.cons_val, star_mul, star_star]
    ring
  simp only [this]
  exact re_sum_sq_nonneg (fun p q r => star (a (r, p)) * b (q, r))

theorem K_s12_nonneg (a b : Fin N × Fin N → ℂ) : 0 ≤ (K (w a b) (swap 1 2)).re := by
  unfold K
  rw [sum4_perm p0231]
  have : ∀ p q r t : Fin N, star (w a b (![p, q, r, t] ∘ p0231)) * w a b ((![p, q, r, t] ∘ p0231) ∘ swap 1 2) =
      (star (a (p, r)) * b (r, q)) * star (star (a (p, t)) * b (t, q)) := by
    intro p q r t
    simp only [w, Function.comp_apply, p0231, Equiv.ofBijective_apply, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true, Matrix.cons_val, star_mul, star_star]
    ring
  simp only [this]
  exact re_sum_sq_nonneg (fun p q r => star (a (p, r)) * b (r, q))

/-- squared norm of a two-register amplitude -/
noncomputable def nrm (a : Fin N × Fin N → ℂ) : ℝ := ∑ p, Complex.normSq (a p)

theorem K_one (a b : Fin N × Fin N → ℂ) : (K (w a b) 1).re = nrm a * nrm b := by
  unfold K nrm
  rw [sum4]
  have : ∀ p q r t : Fin N, star (w a b ![p, q, r, t]) * w a b (![p, q, r, t] ∘ ⇑(1 : Perm (Fin 4))) =
      ((Complex.normSq (a (p, q)) * Complex.normSq (b (r, t)) : ℝ) : ℂ) := by
    intro p q r t
    simp only [w, Perm.coe_one, Function.comp_id, Matrix.cons_val, star_mul]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  simp only [this, Complex.re_sum, Complex.ofReal_re]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]

theorem K_swapPairs (a b : Fin N × Fin N → ℂ) :
    (K (w a b) (swap 0 2 * swap 1 3 : Perm (Fin 4))).re ≤ nrm a * nrm b := by
  unfold K
  rw [sum4]
  set z : ℂ := ∑ p, ∑ q, star (a (p, q)) * b (p, q) with hz
  have : ∀ p q r t : Fin N, star (w a b ![p, q, r, t]) *
      w a b (![p, q, r, t] ∘ ⇑((swap 0 2 * swap 1 3 : Perm (Fin 4)))) =
      (star (a (p, q)) * b (p, q)) * (star (b (r, t)) * a (r, t)) := by
    intro p q r t
    simp only [w, Function.comp_apply, Perm.coe_mul, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true, Matrix.cons_val, star_mul]
    ring
  simp only [this]
  have hsum : ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ t : Fin N,
      (star (a (p, q)) * b (p, q)) * (star (b (r, t)) * a (r, t)) =
      ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, hz]
    simp only [map_sum]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  rw [hsum, Complex.ofReal_re]
  -- Cauchy–Schwarz
  have hz' : z = ∑ p : Fin N × Fin N, star (a p) * b p := by
    rw [hz, Fintype.sum_prod_type]
  have h1 : ‖z‖ ≤ ∑ p : Fin N × Fin N, ‖a p‖ * ‖b p‖ := by
    rw [hz']
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun p => ‖a p‖) (fun p => ‖b p‖)
  have h3 : ∀ c : Fin N × Fin N → ℂ, nrm c = ∑ p, ‖c p‖ ^ 2 := by
    intro c; unfold nrm
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Complex.normSq_eq_norm_sq]
  rw [h3, h3, Complex.normSq_eq_norm_sq]
  have h0 : 0 ≤ ‖z‖ := norm_nonneg _
  calc ‖z‖ ^ 2 ≤ (∑ p : Fin N × Fin N, ‖a p‖ * ‖b p‖) ^ 2 := by gcongr
    _ ≤ _ := h2

theorem asym_swap (α : Fin N × Fin N → ℂ) (i j : Fin N) : asym α (j, i) = -asym α (i, j) := by
  unfold asym; ring

theorem w_asym_H (α β : Fin N × Fin N → ℂ) (h : Perm (Fin 4)) (hh : h ∈ Hs) (y : Fin 4 → Fin N) :
    w (asym α) (asym β) (y ∘ h) = ((Perm.sign h : ℤ) : ℂ) * w (asym α) (asym β) y := by
  simp only [Hs, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · simp [w]
  · rw [sign_s01]
    simp only [w, Function.comp_apply, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true]
    rw [asym_swap]; ring
  · rw [sign_s23]
    simp only [w, Function.comp_apply, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true]
    rw [asym_swap β]; ring
  · rw [sign_s0123]
    simp only [w, Function.comp_apply, Perm.coe_mul, Equiv.swap_apply_def]
    simp only [Fin.reduceEq, if_false, if_true]
    rw [asym_swap α, asym_swap β]; ring

theorem K_mul_H (α β : Fin N × Fin N → ℂ) (r h : Perm (Fin 4)) (hh : h ∈ Hs) :
    K (w (asym α) (asym β)) (r * h) = ((Perm.sign h : ℤ) : ℂ) * K (w (asym α) (asym β)) r := by
  unfold K
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have : x ∘ ⇑(r * h) = (x ∘ ⇑r) ∘ ⇑h := by funext k; simp
  rw [this, w_asym_H α β h hh]
  ring

theorem pair_to_K (u : (Fin 4 → Fin N) → ℂ) :
    ∑ x, star (u x) * G u x = ∑ σ : Perm (Fin 4), ((Perm.sign σ : ℤ) : ℂ) * K u σ := by
  unfold G K
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

theorem sumK_eq (α β : Fin N × Fin N → ℂ) :
    ∑ σ : Perm (Fin 4), ((Perm.sign σ : ℤ) : ℂ) * K (w (asym α) (asym β)) σ =
      4 * (K (w (asym α) (asym β)) 1 + K (w (asym α) (asym β)) (swap 0 2 * swap 1 3) -
        K (w (asym α) (asym β)) (swap 0 2) - K (w (asym α) (asym β)) (swap 0 3) -
        K (w (asym α) (asym β)) (swap 1 2) - K (w (asym α) (asym β)) (swap 1 3)) := by
  rw [sum_cosets]
  have hinner : ∀ r : Perm (Fin 4), ∑ h ∈ Hs, ((Perm.sign (r * h) : ℤ) : ℂ) *
      K (w (asym α) (asym β)) (r * h) = 4 * (((Perm.sign r : ℤ) : ℂ) * K (w (asym α) (asym β)) r) := by
    intro r
    have : ∀ h ∈ Hs, ((Perm.sign (r * h) : ℤ) : ℂ) * K (w (asym α) (asym β)) (r * h) =
        ((Perm.sign r : ℤ) : ℂ) * K (w (asym α) (asym β)) r := by
      intro h hh
      rw [K_mul_H α β r h hh, Perm.sign_mul, Units.val_mul, Int.cast_mul]
      have := sign_sq h
      linear_combination (((Perm.sign r : ℤ) : ℂ) * K (w (asym α) (asym β)) r) * this
    rw [Finset.sum_congr rfl this, Finset.sum_const]
    have hc : Hs.card = 4 := by decide
    rw [hc]
    simp
  simp only [hinner]
  rw [sum_Rs]
  have e1 : ((Perm.sign (swap (0 : Fin 4) 2 * swap 1 3) : ℤ) : ℂ) = 1 := by
    rw [Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; simp
  have e2 : ∀ i j : Fin 4, i ≠ j → ((Perm.sign (swap i j) : ℤ) : ℂ) = -1 := by
    intro i j hij; rw [Perm.sign_swap hij]; simp
  rw [e1, e2 0 2 (by decide), e2 0 3 (by decide), e2 1 2 (by decide), e2 1 3 (by decide)]
  simp only [Perm.sign_one, Units.val_one, Int.cast_one]
  ring

theorem nrm_asym_le (α : Fin N × Fin N → ℂ) (hα : nrm α = 1) : nrm (asym α) ≤ 1 := by
  unfold nrm at *
  have h1 : ∀ p : Fin N × Fin N, Complex.normSq (asym α p) ≤
      (Complex.normSq (α p) + Complex.normSq (α (p.2, p.1))) / 2 := by
    intro p
    unfold asym
    rw [Complex.normSq_div]
    have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    rw [h4]
    have := Complex.normSq_add (α p) (-α (p.2, p.1))
    have h5 := Complex.normSq_add (α p) (α (p.2, p.1))
    rw [Complex.normSq_neg] at this
    have h6 : 0 ≤ Complex.normSq (α p + α (p.2, p.1)) := Complex.normSq_nonneg _
    rw [sub_eq_add_neg]
    have h7 : (α p * (starRingEnd ℂ) (-α (p.2, p.1))).re = -(α p * (starRingEnd ℂ) (α (p.2, p.1))).re := by
      simp [map_neg]
    rw [h7] at this
    linarith
  have h2 : ∑ p : Fin N × Fin N, Complex.normSq (α (p.2, p.1)) = ∑ p, Complex.normSq (α p) := by
    exact Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) (fun p => Complex.normSq (α p))
  calc ∑ p, Complex.normSq (asym α p) ≤
      ∑ p : Fin N × Fin N, (Complex.normSq (α p) + Complex.normSq (α (p.2, p.1))) / 2 :=
        Finset.sum_le_sum (fun p _ => h1 p)
    _ = ((∑ p, Complex.normSq (α p)) + ∑ p : Fin N × Fin N, Complex.normSq (α (p.2, p.1))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = 1 := by rw [h2, hα]; norm_num

theorem nrm_nonneg (α : Fin N × Fin N → ℂ) : 0 ≤ nrm α :=
  Finset.sum_nonneg (fun p _ => Complex.normSq_nonneg _)

end BGH

theorem solution (N : ℕ) (α β : Fin N × Fin N → ℂ) :
    QMA2ClassicalSep.Main.IsUnit' α → QMA2ClassicalSep.Main.IsUnit' β →
      QMA2ClassicalSep.Main.expect (QMA2ClassicalSep.Main.projAlt N)
        (fun i => α i.1 * β i.2) ≤ 1 / 3 := by
  intro hα hβ
  rw [BGH.expect_eq_K]
  have hG : BGH.G (BGH.w α β) = BGH.G (BGH.w (BGH.asym α) (BGH.asym β)) := by
    funext x; exact (BGH.G_asym α β x).symm
  rw [BGH.pair_asym α β, hG, BGH.pair_to_K, BGH.sumK_eq]
  have hK1 := BGH.K_one (BGH.asym α) (BGH.asym β)
  have hK2 := BGH.K_swapPairs (BGH.asym α) (BGH.asym β)
  have hK3 := BGH.K_s02_nonneg (BGH.asym α) (BGH.asym β)
  have hK4 := BGH.K_s03_nonneg (BGH.asym α) (BGH.asym β)
  have hK5 := BGH.K_s12_nonneg (BGH.asym α) (BGH.asym β)
  have hK6 := BGH.K_s13_nonneg (BGH.asym α) (BGH.asym β)
  have ha := BGH.nrm_asym_le α hα
  have hb := BGH.nrm_asym_le β hβ
  have ha0 := BGH.nrm_nonneg (BGH.asym α)
  have hb0 := BGH.nrm_nonneg (BGH.asym β)
  have hre : ∀ z : ℂ, ((4 : ℂ) * z).re = 4 * z.re := by
    intro z; simp [Complex.mul_re]
  rw [hre]
  simp only [Complex.sub_re, Complex.add_re]
  have hab : BGH.nrm (BGH.asym α) * BGH.nrm (BGH.asym β) ≤ 1 := by
    calc BGH.nrm (BGH.asym α) * BGH.nrm (BGH.asym β) ≤ 1 * 1 :=
          mul_le_mul ha hb hb0 (by norm_num)
      _ = 1 := by norm_num
  nlinarith
