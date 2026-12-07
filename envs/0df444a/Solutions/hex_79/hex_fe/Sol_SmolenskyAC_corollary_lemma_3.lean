-- Prove2me | solution 1 for SmolenskyAC.corollary_lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:43:33.48157+00:00
-- url     : https://prove2.me/submissions/2b3a1716-c901-4b65-9bb7-032013f25818

import Mathlib
import Definitions.hex_28.hex_c1.Def_SmolenskyAC_UComplete

set_option autoImplicit false

namespace SmolenskyAC

open MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The multilinear indicator polynomial of a point of the cube. -/
noncomputable def cubeInd (x : Cube n) : MvPolynomial (Fin n) F :=
  ∏ i, (if x i then X i else 1 - X i)

lemma eval_cubeInd (x y : Cube n) :
    evalAt (cubeInd (F := F) x) y = if x = y then 1 else 0 := by
  unfold cubeInd evalAt
  rw [map_prod]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hx : x i <;> simp [toF, hx]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; exact hxy (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [toF]

/-- Functions that agree outside `E` with a polynomial of total degree at most `D`. -/
def Good (E : Finset (Cube n)) (D : ℕ) : Submodule F (Cube n → F) where
  carrier := {f | ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ D ∧ ∀ x, x ∉ E → evalAt P x = f x}
  add_mem' := by
    rintro f g ⟨P, hP, hPf⟩ ⟨Q, hQ, hQg⟩
    refine ⟨P + Q, (totalDegree_add P Q).trans (max_le hP hQ), fun x hx => ?_⟩
    have h1 := hPf x hx
    have h2 := hQg x hx
    simp only [evalAt, map_add, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
  zero_mem' := ⟨0, by simp, fun x _ => by simp [evalAt]⟩
  smul_mem' := by
    rintro c f ⟨P, hP, hPf⟩
    refine ⟨C c * P, (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP),
      fun x hx => ?_⟩
    have h1 := hPf x hx
    simp only [evalAt, map_mul, eval_C, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]

lemma mem_Good (E : Finset (Cube n)) (D : ℕ) (f : Cube n → F) :
    f ∈ Good E D ↔ ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ D ∧
      ∀ x, x ∉ E → evalAt P x = f x := Iff.rfl

lemma Good_mono (E : Finset (Cube n)) {D D' : ℕ} (h : D ≤ D') :
    (Good E D : Submodule F (Cube n → F)) ≤ Good E D' := by
  intro f hf
  obtain ⟨P, hP, hPf⟩ := (mem_Good E D f).1 hf
  exact (mem_Good E D' f).2 ⟨P, hP.trans h, hPf⟩

lemma degOff_le_of_good {E : Finset (Cube n)} {D : ℕ} {f : Cube n → F} (h : f ∈ Good E D) :
    degOff E f ≤ D :=
  Nat.sInf_le ((mem_Good E D f).1 h)

lemma good_degOff (E : Finset (Cube n)) (f : Cube n → F) : f ∈ Good E (degOff E f) := by
  classical
  have hne : ∃ D, f ∈ Good E D := by
    refine ⟨(∑ z, C (f z) * cubeInd (F := F) z).totalDegree, (mem_Good _ _ _).2
      ⟨_, le_rfl, fun x _ => ?_⟩⟩
    have : ∀ z, evalAt (C (f z) * cubeInd (F := F) z) x = f z * (if z = x then 1 else 0) := by
      intro z
      rw [← eval_cubeInd]
      simp [evalAt]
    simp only [evalAt, map_sum] at this ⊢
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨D, hD⟩ := hne
  exact (mem_Good _ _ _).2 (Nat.sInf_mem (s := {d | ∃ P : MvPolynomial (Fin n) F,
    P.totalDegree ≤ d ∧ ∀ x, x ∉ E → evalAt P x = f x}) ⟨D, (mem_Good _ _ _).1 hD⟩)

lemma totalDegree_affProd (c : F) (T : Finset (Fin n)) :
    (∏ i ∈ T, (C c * X i + 1 : MvPolynomial (Fin n) F)).totalDegree ≤ T.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have : ∀ i ∈ T, (C c * X i + 1 : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    intro i _
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  simpa using Finset.sum_le_card_nsmul T _ 1 this

/-- If every partial product `∏_{i ∈ T} Y_i` is good, every function is good. -/
lemma all_good_of_prods (E : Finset (Cube n)) (D : ℕ) (h : F) (h1 : h ≠ 1)
    (hT : ∀ T : Finset (Fin n),
      (fun x : Cube n => ∏ i ∈ T, ((h - 1) * toF (x i) + 1)) ∈ Good E D)
    (f : Cube n → F) : f ∈ Good E D := by
  classical
  have hα : h - 1 ≠ 0 := sub_ne_zero.2 h1
  let y : Finset (Fin n) → Cube n → F := fun T x => ∏ i ∈ T, ((h - 1) * toF (x i) + 1)
  let a : Cube n → Fin n → F := fun z i => if z i then -(h - 1)⁻¹ else 1 + (h - 1)⁻¹
  let b : Cube n → Fin n → F := fun z i => if z i then (h - 1)⁻¹ else -(h - 1)⁻¹
  have hind : ∀ z : Cube n, (fun x : Cube n => if z = x then (1 : F) else 0) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((∏ i ∈ t, b z i) * ∏ i ∈ Finset.univ \ t, a z i) • y t := by
    intro z
    funext x
    have hfac : ∀ i, (if z i = x i then (1 : F) else 0) =
        b z i * ((h - 1) * toF (x i) + 1) + a z i := by
      intro i
      cases hz : z i <;> cases hx : x i <;> simp [a, b, toF, hz] <;> field_simp <;> ring
    have hprod : (if z = x then (1 : F) else 0) = ∏ i, (if z i = x i then (1 : F) else 0) := by
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [if_neg hzx]
        obtain ⟨i, hi⟩ : ∃ i, z i ≠ x i := by
          by_contra hc; exact hzx (funext fun i => not_not.1 fun hi => hc ⟨i, hi⟩)
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    rw [hprod, Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_add]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hf : f = ∑ z, f z • (fun x : Cube n => if z = x then (1 : F) else 0) := by
    funext x
    simp [Finset.sum_apply]
  rw [hf]
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
  rw [hind z]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hT t)

/-- Lemma 3. -/
theorem lemma3 (h : F) (h0 : h ≠ 0) (h1 : h ≠ 1) :
    IsUComplete (fun _ : Unit => fun x : Cube n => ∏ i, ((h - 1) * toF (x i) + 1)) := by
  classical
  intro E u
  simp only [Finset.univ_unique, Finset.sup_singleton]
  set v : Cube n → F := fun x => ∏ i, ((h - 1) * toF (x i) + 1) with hv
  set d := degOff E v
  obtain ⟨V, hVd, hV⟩ := (mem_Good _ _ _).1 (good_degOff E v)
  suffices hu : u ∈ Good E (n / 2 + d) by
    have := degOff_le_of_good hu
    omega
  refine all_good_of_prods E _ h h1 (fun T => ?_) u
  rw [mem_Good]
  by_cases hT : T.card ≤ n / 2
  · refine ⟨∏ i ∈ T, (C (h - 1) * X i + 1), ?_, fun x _ => ?_⟩
    · exact (totalDegree_affProd _ T).trans (by omega)
    · simp [evalAt]
  · refine ⟨V * ∏ i ∈ Tᶜ, (C (h⁻¹ - 1) * X i + 1), ?_, fun x hx => ?_⟩
    · have hc : Tᶜ.card = n - T.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hTn : T.card ≤ n := by
        have := Finset.card_le_univ T
        rwa [Fintype.card_fin] at this
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_affProd (h⁻¹ - 1) Tᶜ
      omega
    · have hVx := hV x hx
      simp only [evalAt] at hVx ⊢
      simp only [map_mul, map_prod, map_add, eval_C, eval_X, map_one, hVx, hv]
      rw [← Finset.prod_mul_prod_compl T, mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one (s := Tᶜ), mul_one]
      intro i _
      cases x i <;> simp [toF, h0]

end SmolenskyAC

namespace SmolenskyAC

lemma prod_eq_sum_MODs {F : Type*} [Field F] {n : ℕ} (q : ℕ) (hq : 0 < q) (a : F)
    (haq : a ^ q = 1) :
    (fun x : Cube n => ∏ i, ((a - 1) * toF (x i) + 1)) =
      ∑ s : Fin q, a ^ s.val • (fun x : Cube n => (toF (MODs s.val q n x) : F)) := by
  classical
  funext x
  rw [Finset.sum_apply]
  have hprod : ∏ i, ((a - 1) * toF (x i) + 1) = a ^ countOnes x := by
    rw [countOnes, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp [toF]
  rw [hprod]
  set c := countOnes x with hc
  have hpow : a ^ c = a ^ (c % q) := by
    conv_lhs => rw [← Nat.div_add_mod c q, pow_add, pow_mul, haq, one_pow, one_mul]
  rw [Finset.sum_eq_single (⟨c % q, Nat.mod_lt _ hq⟩ : Fin q)]
  · have hm : MODs (c % q) q n x = true := by
      show decide (countOnes x ≡ c % q [MOD q]) = true
      rw [← hc, decide_eq_true_iff]
      exact (Nat.mod_modEq c q).symm
    change a ^ c = a ^ (c % q) * toF (MODs (c % q) q n x)
    rw [hm]
    simp only [toF, if_true, mul_one]
    exact hpow
  · intro s _ hs
    have hm : MODs s.val q n x = false := by
      show decide (countOnes x ≡ s.val [MOD q]) = false
      rw [← hc, decide_eq_false_iff_not]
      intro h'
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt s.isLt] at h'
      exact hs (Fin.ext h'.symm)
    change a ^ s.val * toF (MODs s.val q n x) = 0
    rw [hm]
    simp [toF]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem corollary3 {F : Type*} [Field F] {n : ℕ} (q : ℕ) (hq : 0 < q) (a : F) (ha : a ≠ 1)
    (haq : a ^ q = 1) :
    IsUComplete (fun s : Fin q => fun x : Cube n => (toF (MODs s.val q n x) : F)) := by
  classical
  intro E u
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at haq
    exact zero_ne_one haq
  set M := Finset.univ.sup
    (fun s : Fin q => degOff E (fun x : Cube n => (toF (MODs s.val q n x) : F))) with hM
  have hνM : degOff E (fun x : Cube n => ∏ i, ((a - 1) * toF (x i) + 1)) ≤ M := by
    apply degOff_le_of_good
    rw [prod_eq_sum_MODs q hq a haq]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    exact Good_mono E (Finset.le_sup (f := fun s : Fin q =>
      degOff E (fun x : Cube n => (toF (MODs s.val q n x) : F))) (Finset.mem_univ s))
      (good_degOff E _)
  have h3 := lemma3 (n := n) a ha0 ha E u
  simp only [Finset.univ_unique, Finset.sup_singleton] at h3
  show 2 * degOff E u ≤ n + 2 * M
  omega

end SmolenskyAC

open SmolenskyAC in
theorem solution (F : Type*) [Field F] (q : ℕ) (hq : 0 < q) (a : F) (ha : a ≠ 1)
    (haq : a ^ q = 1) (n : ℕ) :
    IsUComplete (fun s : Fin q => fun x : Cube n => (toF (MODs s.val q n x) : F)) :=
  corollary3 q hq a ha haq

#print axioms solution
