-- Prove2me | solution 1 for DRSub4633.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:31:15.061469+00:00
-- url     : https://prove2.me/submissions/9ecef7f3-5099-405a-8b6a-7ee01d2ea575

import Mathlib
import Definitions.hex_ef.hex_4f.Def_GeomDRSub_IsDRSubmodular
import Definitions.hex_b2.hex_f6.Def_DRSub4633_resid
import Definitions.hex_56.hex_dc.Def_DRSub4633_affNorm
import Definitions.hex_a2.hex_69.Def_DRSub4633_mergePt
import Definitions.hex_4d.hex_15.Def_DRSub4633_hRec
import Definitions.hex_86.hex_1f.Def_DRSub4633_alpha0

open DRSub4633

namespace P2M_57758890

open GeomDRSub

noncomputable def gam (r : ℝ) : ℝ := hScalar r - alpha0 * r

lemma alpha0_eq : alpha0 = 54440750000 / 117486474169 := by
  unfold alpha0 Gam bPar; norm_num

lemma sPar_eq : sPar = 32237 / 250000 := by
  unfold sPar bPar; norm_num

lemma bPar_eq : bPar = 217763 / 250000 := rfl

lemma alpha0_le_one : alpha0 ≤ 1 := by rw [alpha0_eq]; norm_num

lemma gam_small {r : ℝ} (h0 : 0 ≤ r) (hs : r ≤ sPar) :
    0 ≤ gam r ∧ gam r ≤ sPar * (1 - alpha0) := by
  have hh : hScalar r = 1 - Real.exp (-r) := by simp [hScalar, hs]
  unfold gam; rw [hh]
  have e1 := Real.add_one_le_exp (-r)
  have e2 := Real.add_one_le_exp r
  have e3 : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  have e4 := Real.exp_pos (-r)
  rw [sPar_eq] at hs ⊢
  rw [alpha0_eq]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e2 e4.le]
  · nlinarith

lemma gam_large {r : ℝ} (hs : sPar < r) (h1 : r ≤ 1) :
    sPar * (1 - alpha0) < gam r ∧ gam r ≤ 1 - alpha0 := by
  have hh : hScalar r = r / (bPar + r) := by simp [hScalar, not_le.mpr hs]
  unfold gam; rw [hh]
  rw [sPar_eq] at hs ⊢
  rw [alpha0_eq, bPar_eq]
  have hpos : (0:ℝ) < 217763 / 250000 + r := by linarith
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs.le)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith

lemma gam_bounds {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ gam r ∧ gam r ≤ 1 - alpha0 := by
  by_cases hs : r ≤ sPar
  · have := gam_small h0 hs
    have h2 : sPar * (1 - alpha0) ≤ 1 - alpha0 := by
      rw [sPar_eq, alpha0_eq]; norm_num
    exact ⟨this.1, this.2.trans h2⟩
  · have := gam_large (not_le.mp hs) h1
    have h2 : 0 ≤ sPar * (1 - alpha0) := by
      rw [sPar_eq, alpha0_eq]; norm_num
    exact ⟨h2.trans this.1.le, this.2⟩

lemma gam_lt {r r' : ℝ} (h0 : 0 ≤ r) (hs : r ≤ sPar) (hs' : sPar < r') (h1 : r' ≤ 1) :
    gam r < gam r' :=
  (gam_small h0 hs).2.trans_lt (gam_large hs' h1).1


noncomputable def ind {n : ℕ} (A : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => if k ∈ A then (1:ℝ) else 0)

lemma ind_apply {n : ℕ} (A : Finset (Fin n)) (k : Fin n) : ind A k = if k ∈ A then 1 else 0 := rfl

lemma ind_mem_cube {n : ℕ} (A : Finset (Fin n)) : ind A ∈ cube n := by
  intro i; simp only [ind_apply]; split_ifs <;> norm_num

lemma ind_empty {n : ℕ} : ind (∅ : Finset (Fin n)) = 0 := by
  ext k; simp [ind_apply]

noncomputable def line {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update p.ofLp i t)

lemma line_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) (k : Fin n) :
    line p i t k = if k = i then t else p k := by
  simp [line, Function.update_apply]

lemma line_eq {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    line p i t = line p i 0 + t • EuclideanSpace.single i (1:ℝ) := by
  ext k; simp only [line_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

lemma line_fun_eq {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    line p i = fun t => line p i 0 + t • EuclideanSpace.single i (1:ℝ) := by
  funext t; exact line_eq p i t

lemma line_mem_cube {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hp : ∀ k, k ≠ i → 0 ≤ p k ∧ p k ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    line p i t ∈ cube n := by
  intro k; rw [line_apply]; split_ifs with h
  · exact ht
  · exact hp k h

lemma hasDerivAt_line {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiffOn ℝ 1 f (cube n))
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hp : ∀ k, k ≠ i → 0 ≤ p k ∧ p k ≤ 1) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => f (line p i t)) (pd f i (line p i t)) t := by
  have hd : DifferentiableOn ℝ f (cube n) := hf.differentiableOn (by norm_num)
  have hmem : line p i t ∈ cube n := line_mem_cube p i hp (Set.Ioo_subset_Icc_self ht)
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (cube n) (line p i t)) (cube n) (line p i t) :=
    (hd _ hmem).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (line p i) (EuclideanSpace.single i (1:ℝ)) (Set.Icc 0 1) t := by
    rw [line_fun_eq]
    have := ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add (line p i 0)
    simpa using this.hasDerivWithinAt
  have h3 := h1.comp_hasDerivWithinAt t h2 (fun s hs => line_mem_cube p i hp hs)
  exact h3.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma continuousOn_line {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiffOn ℝ 1 f (cube n))
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hp : ∀ k, k ≠ i → 0 ≤ p k ∧ p k ≤ 1) :
    ContinuousOn (fun t => f (line p i t)) (Set.Icc 0 1) := by
  have hc : Continuous (line p i) := by
    rw [line_fun_eq]; fun_prop
  exact hf.continuousOn.comp hc.continuousOn (fun s hs => line_mem_cube p i hp hs)

lemma dr_ineq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsDRSubmodular f)
    (B C : Finset (Fin n)) (hBC : B ⊆ C) (a : Fin n) (ha : a ∉ C) :
    f (ind (insert a C)) - f (ind C) ≤ f (ind (insert a B)) - f (ind B) := by
  have haB : a ∉ B := fun h => ha (hBC h)
  have hpC : ∀ k, k ≠ a → 0 ≤ ind C k ∧ ind C k ≤ 1 := fun k _ => ind_mem_cube C k
  have hpB : ∀ k, k ≠ a → 0 ≤ ind B k ∧ ind B k ≤ 1 := fun k _ => ind_mem_cube B k
  have hanti : AntitoneOn (fun t => f (line (ind C) a t) - f (line (ind B) a t)) (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (continuousOn_line f hf.1 _ a hpC).sub (continuousOn_line f hf.1 _ a hpB)
    · rw [interior_Icc]
      intro t ht
      exact ((hasDerivAt_line f hf.1 _ a hpC ht).sub
        (hasDerivAt_line f hf.1 _ a hpB ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hd : HasDerivAt (fun t => f (line (ind C) a t) - f (line (ind B) a t))
          (pd f a (line (ind C) a t) - pd f a (line (ind B) a t)) t :=
        (hasDerivAt_line f hf.1 _ a hpC ht).sub (hasDerivAt_line f hf.1 _ a hpB ht)
      rw [hd.deriv]
      have := hf.2 (line (ind B) a t) (line_mem_cube _ a hpB (Set.Ioo_subset_Icc_self ht))
        (line (ind C) a t) (line_mem_cube _ a hpC (Set.Ioo_subset_Icc_self ht)) ?_ a
      · linarith
      · intro k
        rw [line_apply, line_apply]
        split_ifs
        · exact le_rfl
        · simp only [ind_apply]
          split_ifs with h1 h2 <;> first | exact absurd (hBC h1) h2 | norm_num
  have h01 := hanti (by norm_num : (0:ℝ) ∈ Set.Icc (0:ℝ) 1)
    (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) (by norm_num)
  have e1 : ∀ S : Finset (Fin n), line (ind S) a 1 = ind (insert a S) := by
    intro S; ext k; rw [line_apply, ind_apply, ind_apply]
    by_cases hk : k = a
    · simp [hk]
    · simp [hk]
  have e0 : ∀ S : Finset (Fin n), a ∉ S → line (ind S) a 0 = ind S := by
    intro S hS; ext k; rw [line_apply, ind_apply]
    by_cases hk : k = a
    · subst hk; simp [hS]
    · simp [hk]
  simp only [e1, e0 C ha, e0 B haB] at h01
  linarith

lemma concave_line {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsDRSubmodular f)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (hp : ∀ k, k ≠ i → 0 ≤ p k ∧ p k ≤ 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun t => f (line p i t)) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) (continuousOn_line f hf.1 p i hp)
  · rw [interior_Icc]; intro t ht
    exact (hasDerivAt_line f hf.1 p i hp ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs t ht hst
    rw [(hasDerivAt_line f hf.1 p i hp hs).deriv, (hasDerivAt_line f hf.1 p i hp ht).deriv]
    apply hf.2 _ (line_mem_cube p i hp (Set.Ioo_subset_Icc_self hs)) _
      (line_mem_cube p i hp (Set.Ioo_subset_Icc_self ht))
    intro k; rw [line_apply, line_apply]; split_ifs
    · exact hst
    · exact le_rfl

lemma cube_convex (n : ℕ) : Convex ℝ (cube n) := by
  intro y hy z hz a b ha hb hab k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := hy k
  have h2 := hz k
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

lemma cube_interior_nonempty (n : ℕ) : (interior (cube n)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ => (1/2:ℝ)), ?_⟩
  rw [mem_interior]
  refine ⟨{y | ∀ i, 0 < y i ∧ y i < 1}, ?_, ?_, ?_⟩
  · intro y hy i; exact ⟨(hy i).1.le, (hy i).2.le⟩
  · have : {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i ∧ y i < 1} =
        ⋂ i, (fun y : EuclideanSpace ℝ (Fin n) => y i) ⁻¹' Set.Ioo 0 1 := by
      ext y; simp
    rw [this]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (by fun_prop)
  · intro i; norm_num


noncomputable def key {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : Lex (ℝ × Fin n) :=
  toLex (-gam (x j), j)

lemma key_le_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    key x k ≤ key x j ↔ (gam (x j) < gam (x k) ∨ (gam (x k) = gam (x j) ∧ k ≤ j)) := by
  simp only [key, Prod.Lex.le_iff, ofLex_toLex, neg_lt_neg_iff, neg_inj]

lemma key_lt_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    key x k < key x j ↔ (gam (x j) < gam (x k) ∨ (gam (x k) = gam (x j) ∧ k < j)) := by
  simp only [key, Prod.Lex.lt_iff, ofLex_toLex, neg_lt_neg_iff, neg_inj]

lemma key_inj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {j k : Fin n} (h : key x j = key x k) :
    j = k := by
  have := congrArg (fun p => (ofLex p).2) h
  simpa [key] using this

lemma gam_le_of_key_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {j k : Fin n}
    (h : key x k ≤ key x j) : gam (x j) ≤ gam (x k) := by
  rcases (key_le_iff x j k).1 h with h | h
  · exact h.le
  · exact h.1.ge

noncomputable def Pre {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => key x k ≤ key x j)

noncomputable def Pre' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => key x k < key x j)

lemma chainD_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : chainD f x j = f (ind (Pre x j)) - f (ind (Pre' x j)) := by
  unfold chainD
  have h1 : (WithLp.toLp 2 (fun k => if hScalar (x j) - alpha0 * x j < hScalar (x k) - alpha0 * x k ∨
      (hScalar (x k) - alpha0 * x k = hScalar (x j) - alpha0 * x j ∧ k ≤ j) then (1:ℝ) else 0) :
        EuclideanSpace ℝ (Fin n)) = ind (Pre x j) := by
    ext k
    simp only [ind_apply, Pre, Finset.mem_filter, Finset.mem_univ, true_and, key_le_iff, gam]
  have h2 : (WithLp.toLp 2 (fun k => if hScalar (x j) - alpha0 * x j < hScalar (x k) - alpha0 * x k ∨
      (hScalar (x k) - alpha0 * x k = hScalar (x j) - alpha0 * x j ∧ k < j) then (1:ℝ) else 0) :
        EuclideanSpace ℝ (Fin n)) = ind (Pre' x j) := by
    ext k
    simp only [ind_apply, Pre', Finset.mem_filter, Finset.mem_univ, true_and, key_lt_iff, gam]
  simp only [h1, h2]

def DC {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ j ∈ A, ∀ k, key x k ≤ key x j → k ∈ A

lemma not_mem_Pre' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) : a ∉ Pre' x a := by
  simp [Pre']

lemma Pre_eq_insert {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    Pre x a = insert a (Pre' x a) := by
  ext k
  simp only [Pre, Pre', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · exact Or.inl (key_inj x h)
    · exact Or.inr h
  · rintro (h | h)
    · rw [h]
    · exact h.le

lemma step_facts {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) (s : Finset (Fin n))
    (ha : a ∉ s) (hmax : ∀ y ∈ s, key x y ≤ key x a) (hA : DC x (insert a s)) :
    DC x s ∧ Pre x a = insert a s ∧ Pre' x a = s := by
  have hP' : Pre' x a = s := by
    ext k
    simp only [Pre', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hk := hA a (Finset.mem_insert_self a s) k h.le
      rcases Finset.mem_insert.1 hk with hk | hk
      · subst hk; exact absurd h (lt_irrefl _)
      · exact hk
    · intro hk
      rcases eq_or_lt_of_le (hmax k hk) with h | h
      · exact absurd (key_inj x h ▸ hk) ha
      · exact h
  refine ⟨?_, ?_, hP'⟩
  · intro j hj k hkj
    have hk := hA j (Finset.mem_insert_of_mem hj) k hkj
    rcases Finset.mem_insert.1 hk with hk | hk
    · subst hk
      have h2 := le_antisymm hkj (hmax j hj)
      exact absurd (key_inj x h2 ▸ hj) ha
    · exact hk
  · rw [Pre_eq_insert, hP']

lemma telescope {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (A : Finset (Fin n)) (hA : DC x A) :
    ∑ j ∈ A, chainD f x j = f (ind A) - f (ind ∅) := by
  refine Finset.induction_on_max_value (key x)
    (motive := fun A => DC x A → ∑ j ∈ A, chainD f x j = f (ind A) - f (ind ∅)) A ?_ ?_ hA
  · intro _; simp
  · intro a s ha hmax ih hA
    obtain ⟨hs, hP, hP'⟩ := step_facts x a s ha hmax hA
    rw [Finset.sum_insert ha, chainD_eq, hP, hP', ih hs]
    ring

lemma greedy {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsDRSubmodular f)
    (x : EuclideanSpace ℝ (Fin n)) (A : Finset (Fin n)) :
    ∑ j ∈ A, chainD f x j ≤ f (ind A) - f (ind ∅) := by
  refine Finset.induction_on_max_value (key x)
    (motive := fun A => ∑ j ∈ A, chainD f x j ≤ f (ind A) - f (ind ∅)) A ?_ ?_
  · simp
  · intro a s ha hmax ih
    rw [Finset.sum_insert ha, chainD_eq]
    have hsub : s ⊆ Pre' x a := by
      intro y hy
      simp only [Pre', Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eq_or_lt_of_le (hmax y hy) with h | h
      · exact absurd (key_inj x h ▸ hy) ha
      · exact h
    have := dr_ineq f hf s (Pre' x a) hsub a (not_mem_Pre' x a)
    rw [Pre_eq_insert]
    linarith

lemma abel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ∀ y ∈ cube n, 0 ≤ f y)
    (x : EuclideanSpace ℝ (Fin n)) (G : ℝ) (hG : ∀ j, gam (x j) ≤ G) (A : Finset (Fin n)) :
    DC x A → ∀ t, 0 ≤ t → t ≤ G → (∀ j ∈ A, t ≤ gam (x j)) →
      t * f (ind A) - G * f (ind ∅) ≤ ∑ j ∈ A, chainD f x j * gam (x j) := by
  refine Finset.induction_on_max_value (key x)
    (motive := fun A => DC x A → ∀ t, 0 ≤ t → t ≤ G → (∀ j ∈ A, t ≤ gam (x j)) →
      t * f (ind A) - G * f (ind ∅) ≤ ∑ j ∈ A, chainD f x j * gam (x j)) A ?_ ?_
  · intro _ t _ htG _
    have := hf0 _ (ind_mem_cube (∅ : Finset (Fin n)))
    simp only [Finset.sum_empty]
    nlinarith
  · intro a s ha hmax ih hA t ht0 htG ht
    obtain ⟨hs, hP, hP'⟩ := step_facts x a s ha hmax hA
    have hta : t ≤ gam (x a) := ht a (Finset.mem_insert_self a s)
    have ih' := ih hs (gam (x a)) (ht0.trans hta) (hG a)
      (fun j hj => gam_le_of_key_le x (hmax j hj))
    rw [Finset.sum_insert ha, chainD_eq, hP, hP']
    have hfA := hf0 _ (ind_mem_cube (insert a s))
    nlinarith [mul_le_mul_of_nonneg_right hta hfA]

lemma resid_DR {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsDRSubmodular f)
    (x : EuclideanSpace ℝ (Fin n)) : IsDRSubmodular (resid f x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ∑ j, chainD f x j • EuclideanSpace.proj j
  have hL : ∀ z, L z = ∑ j, chainD f x j * z j := by intro z; simp [L]
  have hres : resid f x = fun z => f z - (f 0 + L z) := by
    funext z; simp [resid, affNorm, hL]
  constructor
  · rw [hres]; exact hf.1.sub (contDiffOn_const.add L.contDiff.contDiffOn)
  · intro u hu w hw huw i
    have hU := uniqueDiffOn_convex (cube_convex n) (cube_interior_nonempty n)
    have hkey : ∀ y ∈ cube n, pd (resid f x) i y = pd f i y - chainD f x i := by
      intro y hy
      have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (cube n) y) (cube n) y :=
        ((hf.1.differentiableOn (by norm_num)) y hy).hasFDerivWithinAt
      have h2 : HasFDerivWithinAt (fun z => f 0 + L z) L (cube n) y :=
        (L.hasFDerivAt.const_add (f 0)).hasFDerivWithinAt
      have h3 : fderivWithin ℝ (fun z => f z - (f 0 + L z)) (cube n) y =
          fderivWithin ℝ f (cube n) y - L := (h1.sub h2).fderivWithin (hU y hy)
      unfold pd
      rw [hres, h3]
      simp [hL, PiLp.single_apply]
    rw [hkey w hw, hkey u hu]
    have := hf.2 u hu w hw huw i
    linarith

lemma resid_ind {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (A : Finset (Fin n)) :
    resid f x (ind A) = f (ind A) - f (ind ∅) - ∑ j ∈ A, chainD f x j := by
  simp only [resid, affNorm, ind_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter, ind_empty]
  ring

lemma resid_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsDRSubmodular f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ m : ℕ, ∀ z ∈ cube n, (∀ i : Fin n, m ≤ i.val → z i = 0 ∨ z i = 1) → 0 ≤ resid f x z := by
  intro m
  induction m with
  | zero =>
    intro z _ hz
    have hzA : z = ind (Finset.univ.filter (fun i => z i = 1)) := by
      ext k
      simp only [ind_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz k (Nat.zero_le _) with h | h
      · simp [h]
      · simp [h]
    rw [hzA, resid_ind]
    have := greedy f hf x (Finset.univ.filter (fun i => z i = 1))
    linarith
  | succ m ih =>
    intro z hzc hz
    by_cases hm : m < n
    · set i₀ : Fin n := ⟨m, hm⟩ with hi₀
      have hp : ∀ k, k ≠ i₀ → 0 ≤ z k ∧ z k ≤ 1 := fun k _ => hzc k
      have hend : ∀ t : ℝ, (t = 0 ∨ t = 1) → 0 ≤ resid f x (line z i₀ t) := by
        intro t ht
        apply ih
        · exact line_mem_cube z i₀ hp (by rcases ht with h | h <;> simp [h])
        · intro i hi
          rw [line_apply]
          split_ifs with h
          · exact ht
          · apply hz
            have : i.val ≠ m := fun h' => h (Fin.ext h')
            omega
      have hc := (concave_line f hf z i₀ hp).2
        (by norm_num : (0:ℝ) ∈ Set.Icc (0:ℝ) 1) (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)
        (sub_nonneg.mpr (hzc i₀).2) (hzc i₀).1 (by ring : (1 - z i₀) + z i₀ = 1)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
      have hzz : line z i₀ (z i₀) = z := by
        ext k; rw [line_apply]; split_ifs with h
        · rw [h]
        · rfl
      have haff : ∀ t, affNorm f x (line z i₀ t) = affNorm f x (line z i₀ 0) + t * chainD f x i₀ := by
        intro t
        rw [line_eq z i₀ t]
        simp only [affNorm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
      have e0 := hend 0 (Or.inl rfl)
      have e1 := hend 1 (Or.inr rfl)
      simp only [resid] at e0 e1 ⊢
      rw [← hzz]
      rw [haff (z i₀)] 
      rw [haff 1] at e1
      rw [hzz]
      rw [hzz] at hc
      have hz1 := (hzc i₀).1
      have hz2 := (hzc i₀).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hz2) e0, mul_nonneg hz1 e1]
    · apply ih z hzc
      intro i hi
      apply hz
      have := i.isLt
      omega

end P2M_57758890

open P2M_57758890 in
theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : ∀ y ∈ GeomDRSub.cube n, 0 ≤ f y) (hf : GeomDRSub.IsDRSubmodular f)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ GeomDRSub.cube n) :
    (∀ z ∈ GeomDRSub.cube n, 0 ≤ resid f x z) ∧ GeomDRSub.IsDRSubmodular (resid f x) ∧
    resid f x 0 = 0 ∧ resid f x (mergePt x (fun _ => 0) (fun _ => 1)) = 0 ∧
    resid f x (WithLp.toLp 2 (fun _ => (1 : ℝ))) = 0 ∧
    alpha0 * affNorm f x x ≤ affNorm f x (hRec x) := by
  refine ⟨?_, resid_DR f hf x, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact resid_nonneg f hf x n z hz (fun i hi => absurd hi (not_le.mpr i.isLt))
  · simp [resid, affNorm]
  · have hL : mergePt x (fun _ => 0) (fun _ => 1) =
        ind (Finset.univ.filter (fun j => ¬ x j ≤ sPar)) := by
      ext k
      simp only [mergePt, ind_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all
    have hDC : DC x (Finset.univ.filter (fun j => ¬ x j ≤ sPar)) := by
      intro j hj k hkj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro hk
      have h1 := gam_lt (hx k).1 hk (not_le.mp hj) (hx j).2
      have h2 := gam_le_of_key_le x hkj
      linarith
    rw [hL, resid_ind, telescope f x _ hDC]; ring
  · have h1 : (WithLp.toLp 2 (fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin n)) = ind Finset.univ := by
      ext k; simp [ind_apply]
    have hDC : DC x (Finset.univ : Finset (Fin n)) := fun _ _ k _ => Finset.mem_univ k
    rw [h1, resid_ind, telescope f x _ hDC]; ring
  · have hG : ∀ j, gam (x j) ≤ 1 - alpha0 := fun j => (gam_bounds (hx j).1 (hx j).2).2
    have hDC : DC x (Finset.univ : Finset (Fin n)) := fun _ _ k _ => Finset.mem_univ k
    have hab := abel f hf0 x (1 - alpha0) hG Finset.univ hDC 0 le_rfl
      (by linarith [alpha0_le_one]) (fun j _ => (gam_bounds (hx j).1 (hx j).2).1)
    simp only [zero_mul, zero_sub, ind_empty] at hab
    have hrec : ∀ j, hRec x j = hScalar (x j) := fun j => rfl
    simp only [affNorm, hrec]
    have hsum : ∑ j, chainD f x j * gam (x j) =
        ∑ j, chainD f x j * hScalar (x j) - alpha0 * ∑ j, chainD f x j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [gam]; ring
    nlinarith

