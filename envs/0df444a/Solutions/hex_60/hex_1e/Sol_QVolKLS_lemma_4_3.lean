-- Prove2me | solution 1 for QVolKLS.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:17:28.535311+00:00
-- url     : https://prove2.me/submissions/9311de51-0bfc-4b55-87cc-7f5b95f67754

import Mathlib

set_option autoImplicit false

noncomputable section

namespace Q43Aux

variable {Ω : Type} [Fintype Ω]

/-- Expectation of a function of `n` i.i.d. samples. -/
def E (π : Ω → ℝ) {n : ℕ} (f : (Fin n → Ω) → ℝ) : ℝ := ∑ v : Fin n → Ω, (∏ b, π (v b)) * f v

lemma E_prod (π : Ω → ℝ) {n : ℕ} (F : Fin n → Ω → ℝ) :
    E π (fun v => ∏ b, F b (v b)) = ∏ b, ∑ x, π x * F b x := by
  unfold E
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma E_one (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} : E π (fun _ : Fin n → Ω => (1 : ℝ)) = 1 := by
  have := E_prod π (n := n) (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, hπ] at this
  exact this

lemma E_add (π : Ω → ℝ) {n : ℕ} (f g : (Fin n → Ω) → ℝ) :
    E π (fun v => f v + g v) = E π f + E π g := by
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma E_smul (π : Ω → ℝ) {n : ℕ} (c : ℝ) (f : (Fin n → Ω) → ℝ) :
    E π (fun v => c * f v) = c * E π f := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma E_sum (π : Ω → ℝ) {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → (Fin n → Ω) → ℝ) :
    E π (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, E π (f i) := by
  unfold E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma E_mono (π : Ω → ℝ) (hπ0 : ∀ x, 0 ≤ π x) {n : ℕ} (f g : (Fin n → Ω) → ℝ)
    (h : ∀ v, f v ≤ g v) : E π f ≤ E π g := by
  unfold E
  refine Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left (h v) (Finset.prod_nonneg fun b _ => hπ0 _)

/-- One coordinate. -/
lemma E_coord (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} (b0 : Fin n) (g : Ω → ℝ) :
    E π (fun v => g (v b0)) = ∑ x, π x * g x := by
  have := E_prod π (fun b x => if b = b0 then g x else 1)
  have e1 : (fun v : Fin n → Ω => ∏ b, (if b = b0 then g (v b) else 1)) = fun v => g (v b0) := by
    funext v
    rw [Finset.prod_ite_eq' Finset.univ b0 (fun b => g (v b))]
    simp
  rw [e1] at this
  rw [this]
  rw [Finset.prod_eq_single b0 (fun b _ hb => by simp [hb, hπ]) (by simp)]
  simp

/-- Two distinct coordinates. -/
lemma E_coord2 (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} (b0 b1 : Fin n) (hb : b0 ≠ b1)
    (g h : Ω → ℝ) :
    E π (fun v => g (v b0) * h (v b1)) = (∑ x, π x * g x) * ∑ x, π x * h x := by
  have := E_prod π (fun b x => (if b = b0 then g x else 1) * (if b = b1 then h x else 1))
  have e1 : (fun v : Fin n → Ω => ∏ b, ((if b = b0 then g (v b) else 1) *
      (if b = b1 then h (v b) else 1))) = fun v => g (v b0) * h (v b1) := by
    funext v
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ b0 (fun b => g (v b)),
      Finset.prod_ite_eq' Finset.univ b1 (fun b => h (v b))]
    simp
  rw [e1] at this
  rw [this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b0)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ b1⟩)]
  rw [Finset.prod_eq_one (fun b hb' => by
    have h1 : b ≠ b1 := (Finset.mem_erase.mp hb').1
    have h0 : b ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).1
    simp [h0, h1, hπ])]
  simp [hb, Ne.symm hb]

/-- Variance of the sample mean. -/
lemma E_var (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} (hn : 0 < n) (X : Ω → ℝ) :
    E π (fun v : Fin n → Ω => ((∑ b, X (v b)) / n - ∑ x, π x * X x) ^ 2) =
      (∑ x, π x * (X x - ∑ y, π y * X y) ^ 2) / n := by
  set μ := ∑ x, π x * X x with hμ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (fun v : Fin n → Ω => ((∑ b, X (v b)) / n - μ) ^ 2) =
      fun v => (1 / (n : ℝ) ^ 2) * ∑ b, ∑ b', (X (v b) - μ) * (X (v b') - μ) := by
    funext v
    rw [← Finset.sum_mul_sum]
    have : (∑ b, X (v b)) / n - μ = (∑ b, (X (v b) - μ)) / n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]
    field_simp
  rw [e1, E_smul, E_sum]
  simp only [E_sum]
  have hd : ∑ x, π x * (X x - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul, hμ]
    ring
  have hterm : ∀ b b' : Fin n, E π (fun v => (X (v b) - μ) * (X (v b') - μ)) =
      if b = b' then ∑ x, π x * (X x - μ) ^ 2 else 0 := by
    intro b b'
    by_cases hbb : b = b'
    · subst hbb
      rw [if_pos rfl]
      have := E_coord π hπ b (fun x => (X x - μ) ^ 2)
      rw [← this]
      congr 1
      funext v
      ring
    · rw [if_neg hbb, E_coord2 π hπ b b' hbb (fun x => X x - μ) (fun x => X x - μ), hd, zero_mul]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Q43Aux

namespace Q43Aux

variable {Ω : Type} [Fintype Ω]

/-- One group of `B` samples is bad with probability at most `48 / B`. -/
lemma group_bad (π : Ω → ℝ) (hπ0 : ∀ x, 0 ≤ π x) (hπ : ∑ x, π x = 1) (X Xt : Ω → ℝ)
    (hX : ∀ x, 0 < X x) (hmom : ∑ x, π x * (X x / ∑ y, π y * X y) ^ 2 ≤ 4)
    (hXt : ∀ x, |Xt x - X x| ≤ |X x| / 16) {B : ℕ} (hB : 0 < B) :
    E π (fun v : Fin B → Ω => if (∑ b, Xt (v b)) / B ∈ Set.Icc ((∑ y, π y * X y) / 2)
      (2 * ∑ y, π y * X y) then 0 else 1) ≤ 48 / B := by
  set μ := ∑ y, π y * X y with hμ
  have hμpos : 0 < μ := by
    obtain ⟨x0, hx0⟩ : ∃ x0, 0 < π x0 := by
      by_contra h
      push Not at h
      have : ∑ x, π x ≤ 0 := Finset.sum_nonpos fun x _ => h x
      linarith
    calc 0 < π x0 * X x0 := mul_pos hx0 (hX x0)
      _ ≤ μ := Finset.single_le_sum (f := fun y => π y * X y)
            (fun y _ => mul_nonneg (hπ0 y) (hX y).le) (Finset.mem_univ x0)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  -- pointwise Chebyshev bound
  have hpt : ∀ v : Fin B → Ω, (if (∑ b, Xt (v b)) / B ∈ Set.Icc (μ / 2) (2 * μ) then (0 : ℝ) else 1) ≤
      16 / μ ^ 2 * ((∑ b, X (v b)) / B - μ) ^ 2 := by
    intro v
    split_ifs with hin
    · positivity
    · set mX := (∑ b, X (v b)) / B with hmX
      set mt := (∑ b, Xt (v b)) / B with hmt
      have hmXpos : 0 ≤ mX := by
        rw [hmX]; exact div_nonneg (Finset.sum_nonneg fun b _ => (hX _).le) hBr.le
      have hdiff : |mt - mX| ≤ mX / 16 := by
        rw [hmt, hmX, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hBr]
        rw [div_le_iff₀ hBr]
        calc |∑ b, (Xt (v b) - X (v b))| ≤ ∑ b, |Xt (v b) - X (v b)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, X (v b) / 16 := Finset.sum_le_sum fun b _ => by
              have := hXt (v b); rwa [abs_of_pos (hX _)] at this
          _ = (∑ b, X (v b)) / B / 16 * B := by
              rw [← Finset.sum_div]; field_simp
      have hfar : μ / 4 < |mX - μ| := by
        by_contra hcon
        push Not at hcon
        apply hin
        rw [abs_le] at hcon hdiff
        constructor <;> nlinarith
      have h1 : 1 < 16 / μ ^ 2 * (mX - μ) ^ 2 := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        have : (μ / 4) ^ 2 < (mX - μ) ^ 2 := by
          rw [← sq_abs (mX - μ)]
          exact pow_lt_pow_left₀ hfar (by positivity) two_ne_zero
        nlinarith
      linarith
  calc E π (fun v : Fin B → Ω => if (∑ b, Xt (v b)) / B ∈ Set.Icc (μ / 2) (2 * μ) then 0 else 1)
      ≤ E π (fun v : Fin B → Ω => 16 / μ ^ 2 * ((∑ b, X (v b)) / B - μ) ^ 2) :=
        E_mono π hπ0 _ _ hpt
    _ = 16 / μ ^ 2 * ((∑ x, π x * (X x - μ) ^ 2) / B) := by
        rw [E_smul, E_var π hπ hB X]
    _ ≤ 48 / B := by
        have hvar : ∑ x, π x * (X x - μ) ^ 2 ≤ 3 * μ ^ 2 := by
          have h2 : ∑ x, π x * X x ^ 2 ≤ 4 * μ ^ 2 := by
            have : ∑ x, π x * (X x / μ) ^ 2 = (∑ x, π x * X x ^ 2) / μ ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp
            rw [this, div_le_iff₀ (by positivity)] at hmom
            linarith
          have e : ∑ x, π x * (X x - μ) ^ 2 = ∑ x, π x * X x ^ 2 - μ ^ 2 := by
            have : ∀ x, π x * (X x - μ) ^ 2 = π x * X x ^ 2 - 2 * μ * (π x * X x) + μ ^ 2 * π x := by
              intro x; ring
            simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ,
              ← hμ]
            ring
          rw [e]; linarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hBr]
        have : 16 * ((∑ x, π x * (X x - μ) ^ 2) / B) * B = 16 * ∑ x, π x * (X x - μ) ^ 2 := by
          field_simp
        nlinarith [sq_nonneg μ]

end Q43Aux

namespace Q43Aux

/-- Group means. -/
def gmean (G B : ℕ) (w : Fin (G * B) → ℝ) (g : Fin G) : ℝ :=
  (∑ b : Fin B, w (finProdFinEquiv (g, b))) / B

/-- Candidate medians. -/
def medS (G B : ℕ) (w : Fin (G * B) → ℝ) : Finset ℝ :=
  (Finset.univ.image (gmean G B w)).filter
    (fun v => 2 * (Finset.univ.filter (fun g => gmean G B w g < v)).card < G)

/-- The median-of-means estimator. -/
def est (G B : ℕ) (w : Fin (G * B) → ℝ) : ℝ :=
  if h : (medS G B w).Nonempty then (medS G B w).max' h else 0

lemma est_mem (G B : ℕ) (w : Fin (G * B) → ℝ) (a b : ℝ)
    (h : G < 2 * (Finset.univ.filter (fun g => gmean G B w g ∈ Set.Icc a b)).card) :
    est G B w ∈ Set.Icc a b := by
  classical
  set good := Finset.univ.filter (fun g => gmean G B w g ∈ Set.Icc a b) with hgood
  have hne : good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty] at h
    omega
  obtain ⟨g0, hg0, hmin⟩ := good.exists_min_image (gmean G B w) hne
  have hg0' := (Finset.mem_filter.mp hg0).2
  -- `gmean g0 ∈ medS`
  have hlt : ∀ v, (∀ g ∈ good, v ≤ gmean G B w g) →
      (Finset.univ.filter (fun g => gmean G B w g < v)).card ≤ G - good.card := by
    intro v hv
    have hsub : Finset.univ.filter (fun g => gmean G B w g < v) ⊆ goodᶜ := by
      intro g hg
      rw [Finset.mem_compl]
      intro hgg
      have := hv g hgg
      have := (Finset.mem_filter.mp hg).2
      linarith
    calc (Finset.univ.filter (fun g => gmean G B w g < v)).card ≤ goodᶜ.card := Finset.card_le_card hsub
      _ = G - good.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hgc : good.card ≤ G := by
    calc good.card ≤ (Finset.univ : Finset (Fin G)).card := Finset.card_le_univ _
      _ = G := by simp
  have hmem0 : gmean G B w g0 ∈ medS G B w := by
    unfold medS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have := hlt (gmean G B w g0) hmin
    omega
  have hSne : (medS G B w).Nonempty := ⟨_, hmem0⟩
  unfold est
  rw [dif_pos hSne]
  constructor
  · exact hg0'.1.trans (Finset.le_max' _ _ hmem0)
  · by_contra hcon
    push Not at hcon
    have hmx := Finset.max'_mem (medS G B w) hSne
    unfold medS at hmx
    rw [Finset.mem_filter] at hmx
    have hsub : good ⊆ Finset.univ.filter (fun g => gmean G B w g < (medS G B w).max' hSne) := by
      intro g hg
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hg).2.2
      unfold medS at hcon ⊢
      linarith
    have := Finset.card_le_card hsub
    unfold medS at this
    omega

end Q43Aux

namespace Q43Aux

variable {Ω : Type} [Fintype Ω]

/-- Splitting `G * B` samples into `G` groups of `B`. -/
def splitEquiv (G B : ℕ) : (Fin (G * B) → Ω) ≃ (Fin G → Fin B → Ω) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Ω)).trans (Equiv.curry _ _ _)

lemma splitEquiv_symm_apply (G B : ℕ) (W : Fin G → Fin B → Ω) (g : Fin G) (b : Fin B) :
    (splitEquiv G B).symm W (finProdFinEquiv (g, b)) = W g b := by
  simp [splitEquiv, Equiv.arrowCongr, Equiv.curry]

/-- The probability that the median-of-means estimate of one problem is bad. -/
lemma one_bad (π : Ω → ℝ) (hπ0 : ∀ x, 0 ≤ π x) (hπ : ∑ x, π x = 1) (X Xt : Ω → ℝ)
    (hX : ∀ x, 0 < X x) (hmom : ∑ x, π x * (X x / ∑ y, π y * X y) ^ 2 ≤ 4)
    (hXt : ∀ x, |Xt x - X x| ≤ |X x| / 16) (G B : ℕ) (hB : 768 ≤ B) :
    E π (fun w : Fin (G * B) → Ω => if est G B (fun j => Xt (w j)) ∈
      Set.Icc ((∑ y, π y * X y) / 2) (2 * ∑ y, π y * X y) then 0 else 1) ≤ (1 / 2) ^ G := by
  classical
  set μ := ∑ y, π y * X y with hμ
  have hB0 : 0 < B := by omega
  set badg : (Fin B → Ω) → ℝ := fun v => if (∑ b, Xt (v b)) / B ∈ Set.Icc (μ / 2) (2 * μ) then 0 else 1
    with hbadg
  set q := E π badg with hq
  have hq1 : q ≤ 1 / 16 := by
    have := group_bad π hπ0 hπ X Xt hX hmom hXt hB0
    have hBr : (768 : ℝ) ≤ B := by exact_mod_cast hB
    calc q ≤ 48 / B := this
      _ ≤ 48 / 768 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hBr
      _ = 1 / 16 := by norm_num
  have hq0 : 0 ≤ q := by
    unfold q E
    refine Finset.sum_nonneg fun v _ => mul_nonneg (Finset.prod_nonneg fun b _ => hπ0 _) ?_
    simp only [hbadg]; split_ifs <;> norm_num
  -- the family of bad sets
  set 𝒮 := (Finset.univ : Finset (Finset (Fin G))).filter (fun S => G ≤ 2 * S.card) with h𝒮
  have hpt : ∀ W : Fin G → Fin B → Ω,
      (if est G B (fun j => Xt ((splitEquiv G B).symm W j)) ∈ Set.Icc (μ / 2) (2 * μ) then (0 : ℝ) else 1)
        ≤ ∑ S ∈ 𝒮, ∏ g ∈ S, badg (W g) := by
    intro W
    have hnn : 0 ≤ ∑ S ∈ 𝒮, ∏ g ∈ S, badg (W g) := Finset.sum_nonneg fun S _ =>
      Finset.prod_nonneg fun g _ => by simp only [hbadg]; split_ifs <;> norm_num
    split_ifs with hin
    · exact hnn
    · have hgm : ∀ g, gmean G B (fun j => Xt ((splitEquiv G B).symm W j)) g =
          (∑ b, Xt (W g b)) / B := by
        intro g
        unfold gmean
        simp only [splitEquiv_symm_apply]
      have hnot : ¬ G < 2 * (Finset.univ.filter (fun g =>
          gmean G B (fun j => Xt ((splitEquiv G B).symm W j)) g ∈ Set.Icc (μ / 2) (2 * μ))).card :=
        fun h => hin (est_mem G B _ _ _ h)
      simp only [hgm] at hnot
      set badS := Finset.univ.filter (fun g => (∑ b, Xt (W g b)) / B ∉ Set.Icc (μ / 2) (2 * μ))
        with hbadS
      have hcard : (Finset.univ.filter (fun g : Fin G => (∑ b, Xt (W g b)) / B ∈
          Set.Icc (μ / 2) (2 * μ))).card + badS.card = G := by
        rw [hbadS, Finset.card_filter_add_card_filter_not]
        simp
      have hmemS : badS ∈ 𝒮 := by
        rw [h𝒮, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by omega⟩
      have hone : ∏ g ∈ badS, badg (W g) = 1 := by
        refine Finset.prod_eq_one fun g hg => ?_
        simp only [hbadg]
        rw [if_neg (Finset.mem_filter.mp hg).2]
      calc (1 : ℝ) = ∏ g ∈ badS, badg (W g) := hone.symm
        _ ≤ ∑ S ∈ 𝒮, ∏ g ∈ S, badg (W g) :=
          Finset.single_le_sum (f := fun S => ∏ g ∈ S, badg (W g))
            (fun S _ => Finset.prod_nonneg fun g _ => by simp only [hbadg]; split_ifs <;> norm_num)
            hmemS
  -- factorization over groups
  have hfac : ∀ S : Finset (Fin G), ∑ W : Fin G → Fin B → Ω,
      (∏ g, ∏ b, π (W g b)) * ∏ g ∈ S, badg (W g) = q ^ S.card := by
    intro S
    have e1 : ∀ W : Fin G → Fin B → Ω, (∏ g, ∏ b, π (W g b)) * ∏ g ∈ S, badg (W g) =
        ∏ g, ((∏ b, π (W g b)) * (if g ∈ S then badg (W g) else 1)) := by
      intro W
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [e1]
    rw [← Fintype.prod_sum (fun g (v : Fin B → Ω) => (∏ b, π (v b)) * (if g ∈ S then badg v else 1))]
    have e2 : ∀ g, ∑ v : Fin B → Ω, (∏ b, π (v b)) * (if g ∈ S then badg v else 1) =
        if g ∈ S then q else 1 := by
      intro g
      split_ifs
      · rfl
      · exact E_one π hπ
    simp only [e2]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  -- assemble
  unfold E
  rw [← (splitEquiv G B).symm.sum_comp]
  have hw : ∀ W : Fin G → Fin B → Ω, ∏ j, π ((splitEquiv G B).symm W j) = ∏ g, ∏ b, π (W g b) := by
    intro W
    rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [splitEquiv_symm_apply]
  simp only [hw]
  calc ∑ W : Fin G → Fin B → Ω, (∏ g, ∏ b, π (W g b)) *
        (if est G B (fun j => Xt ((splitEquiv G B).symm W j)) ∈ Set.Icc (μ / 2) (2 * μ) then 0 else 1)
      ≤ ∑ W : Fin G → Fin B → Ω, (∏ g, ∏ b, π (W g b)) * ∑ S ∈ 𝒮, ∏ g ∈ S, badg (W g) :=
        Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hpt W)
          (Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun b _ => hπ0 _)
    _ = ∑ S ∈ 𝒮, q ^ S.card := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => hfac S
    _ ≤ ∑ S ∈ 𝒮, (1 / 4 : ℝ) ^ G := by
        refine Finset.sum_le_sum fun S hS => ?_
        have h2 := (Finset.mem_filter.mp hS).2
        calc q ^ S.card ≤ (1 / 16 : ℝ) ^ S.card := pow_le_pow_left₀ hq0 hq1 _
          _ = (1 / 4 : ℝ) ^ (2 * S.card) := by rw [pow_mul]; norm_num
          _ ≤ (1 / 4 : ℝ) ^ G := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    _ ≤ ∑ S : Finset (Fin G), (1 / 4 : ℝ) ^ G :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 / 2) ^ G := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← mul_pow]
        norm_num

end Q43Aux

namespace Q43Aux

lemma G_bound (m : ℕ) (hm : 1 ≤ m) :
    ((Nat.log 2 (100 * m) + 1 : ℕ) : ℝ) * 768 ≤
      (768 * ((Real.log 100 / Real.log 2 + 1) / Real.log 2 + 1 / Real.log 2)) *
        Real.log ((m : ℝ) + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := Real.log ((m : ℝ) + 1) with hL
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hpow : 2 ^ (Nat.log 2 (100 * m)) ≤ 100 * m := Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 (100 * m) : ℝ) * Real.log 2 ≤ Real.log 100 + L := by
    have h1 : ((2 : ℝ) ^ (Nat.log 2 (100 * m))) ≤ 100 * (m : ℝ) := by exact_mod_cast hpow
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h2
    have h3 : Real.log m ≤ L := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hG : (Nat.log 2 (100 * m) : ℝ) ≤ (Real.log 100 + L) / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact hlog
  have hone : (1 : ℝ) ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have h100 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  push_cast
  have key : (Nat.log 2 (100 * m) : ℝ) + 1 ≤
      ((Real.log 100 / Real.log 2 + 1) / Real.log 2 + 1 / Real.log 2) * L := by
    have e : ((Real.log 100 / Real.log 2 + 1) / Real.log 2 + 1 / Real.log 2) * L =
        (Real.log 100 / Real.log 2 + 1) * (L / Real.log 2) + L / Real.log 2 := by
      field_simp
    rw [e]
    have : (Real.log 100 + L) / Real.log 2 = Real.log 100 / Real.log 2 + L / Real.log 2 := by
      rw [add_div]
    have h4 : 0 ≤ Real.log 100 / Real.log 2 := div_nonneg h100 hl2.le
    nlinarith
  nlinarith

end Q43Aux

open Q43Aux in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ (P : ℕ) (est : (Fin P → ℝ) → ℝ), (P : ℝ) ≤ C * Real.log ((m : ℝ) + 1) ∧
        ∀ (Ω : Type) [Fintype Ω] (π X Xt : Fin m → Ω → ℝ),
          (∀ i x, 0 ≤ π i x) → (∀ i, ∑ x, π i x = 1) → (∀ i x, 0 < X i x) →
          (∀ i, ∑ x, π i x * (X i x / ∑ y, π i y * X i y) ^ 2 ≤ 4) →
          (∀ i x, |Xt i x - X i x| ≤ |X i x| / 16) →
          99 / 100 ≤ ∑ z : Fin m → Fin P → Ω, (∏ i, ∏ j, π i (z i j)) *
            Set.indicator {z : Fin m → Fin P → Ω | ∀ i, est (fun j => Xt i (z i j)) ∈
              Set.Icc ((∑ y, π i y * X i y) / 2) (2 * ∑ y, π i y * X i y)} (fun _ => (1 : ℝ)) z := by
  refine ⟨768 * ((Real.log 100 / Real.log 2 + 1) / Real.log 2 + 1 / Real.log 2), by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h100 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
    positivity, fun m hm => ?_⟩
  set G := Nat.log 2 (100 * m) + 1 with hG
  refine ⟨G * 768, est G 768, ?_, ?_⟩
  · have := G_bound m hm
    rw [hG]
    push_cast at this ⊢
    linarith
  · intro Ω _ π X Xt hπ0 hπ hX hmom hXt
    classical
    set W : (Fin m → Fin (G * 768) → Ω) → ℝ := fun z => ∏ i, ∏ j, π i (z i j) with hW
    set bad : Fin m → (Fin (G * 768) → Ω) → ℝ := fun i w =>
      if est G 768 (fun j => Xt i (w j)) ∈ Set.Icc ((∑ y, π i y * X i y) / 2)
        (2 * ∑ y, π i y * X i y) then 0 else 1 with hbad
    have hW0 : ∀ z, 0 ≤ W z := fun z => Finset.prod_nonneg fun i _ =>
      Finset.prod_nonneg fun j _ => hπ0 _ _
    have hmass : ∑ z, W z = 1 := by
      simp only [hW]
      rw [← Fintype.prod_sum (fun i (w : Fin (G * 768) → Ω) => ∏ j, π i (w j))]
      refine Finset.prod_eq_one fun i _ => ?_
      have := E_one (π i) (hπ i) (n := G * 768)
      unfold E at this
      simpa using this
    have hbadi : ∀ i, ∑ z, W z * bad i (z i) ≤ (1 / 2) ^ G := by
      intro i
      have e1 : ∀ z : Fin m → Fin (G * 768) → Ω, W z * bad i (z i) =
          ∏ i', ((∏ j, π i' (z i' j)) * (if i' = i then bad i (z i') else 1)) := by
        intro z
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp [hW]
      simp only [e1]
      rw [← Fintype.prod_sum (fun i' (w : Fin (G * 768) → Ω) =>
        (∏ j, π i' (w j)) * (if i' = i then bad i w else 1))]
      rw [Finset.prod_eq_single i (fun i' _ hi' => by
        simp only [if_neg hi', mul_one]
        have := E_one (π i') (hπ i') (n := G * 768)
        unfold E at this
        simpa using this) (by simp)]
      simp only [if_true]
      exact one_bad (π i) (hπ0 i) (hπ i) (X i) (Xt i) (hX i) (hmom i) (hXt i) G 768 le_rfl
    have hpt : ∀ z : Fin m → Fin (G * 768) → Ω,
        1 - ∑ i, bad i (z i) ≤ Set.indicator {z : Fin m → Fin (G * 768) → Ω | ∀ i,
          est G 768 (fun j => Xt i (z i j)) ∈ Set.Icc ((∑ y, π i y * X i y) / 2)
            (2 * ∑ y, π i y * X i y)} (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases hall : ∀ i, est G 768 (fun j => Xt i (z i j)) ∈ Set.Icc ((∑ y, π i y * X i y) / 2)
          (2 * ∑ y, π i y * X i y)
      · simp only [Set.indicator_apply, Set.mem_setOf_eq]
        rw [if_pos hall]
        have : ∀ i, bad i (z i) = 0 := fun i => by simp only [hbad]; rw [if_pos (hall i)]
        simp [this]
      · simp only [Set.indicator_apply, Set.mem_setOf_eq]
        rw [if_neg hall]
        push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have h1 : bad i0 (z i0) = 1 := by simp only [hbad]; rw [if_neg hi0]
        have h2 : ∀ i, 0 ≤ bad i (z i) := fun i => by simp only [hbad]; split_ifs <;> norm_num
        have : 1 ≤ ∑ i, bad i (z i) := by
          rw [← h1]
          exact Finset.single_le_sum (f := fun i => bad i (z i)) (fun i _ => h2 i) (Finset.mem_univ i0)
        linarith
    have hm2 : (m : ℝ) * (1 / 2) ^ G ≤ 1 / 100 := by
      have hlt : 100 * m < 2 ^ G := Nat.lt_pow_succ_log_self (by norm_num) _
      have hlt' : (100 : ℝ) * m < 2 ^ G := by exact_mod_cast hlt
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc (99 / 100 : ℝ) ≤ 1 - ∑ i : Fin m, (1 / 2 : ℝ) ^ G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
      _ ≤ 1 - ∑ i, ∑ z, W z * bad i (z i) := by
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbadi i
          linarith
      _ = ∑ z, W z * (1 - ∑ i, bad i (z i)) := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hmass, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ z, W z * Set.indicator {z : Fin m → Fin (G * 768) → Ω | ∀ i,
            est G 768 (fun j => Xt i (z i j)) ∈ Set.Icc ((∑ y, π i y * X i y) / 2)
              (2 * ∑ y, π i y * X i y)} (fun _ => (1 : ℝ)) z :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 z)
