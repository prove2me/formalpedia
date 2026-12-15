-- Prove2me | solution 1 for SqrtAgreement.SRA.expE_concentration
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:27:29.516993+00:00
-- url     : https://prove2.me/submissions/04129716-f9a6-4728-8ebb-d54e04e89232

import Mathlib
import Definitions.hex_b2.hex_dc.Def_SqrtAgreement_SRA_Model

open SqrtAgreement.SRA Finset

lemma p2m_sum_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (F : ∀ i, β i → ℝ) :
    ∑ y : (∀ i, β i), ∏ i, F i (y i) = ∏ i, ∑ a, F i a := by
  rw [Finset.prod_univ_sum]; simp

noncomputable def p2mMu {m k M : ℕ} (G : GenModel m k) (v : Fin M → Fin k) : ℝ :=
  ∑ x, G.PX x * ∏ j, G.p x (v j)

lemma p2mMu_nonneg {m k M : ℕ} (G : GenModel m k) (hG : G.Valid) (v : Fin M → Fin k) :
    0 ≤ p2mMu G v := by
  obtain ⟨h1, -, h3, -⟩ := hG
  exact Finset.sum_nonneg fun x _ => mul_nonneg (h1 x) (Finset.prod_nonneg fun j _ => h3 _ _)

lemma p2mMu_sum {m k M : ℕ} (G : GenModel m k) (hG : G.Valid) :
    ∑ v : Fin M → Fin k, p2mMu G v = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  unfold p2mMu
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have : ∀ x, ∑ v : Fin M → Fin k, ∏ j, G.p x (v j) = 1 := by
    intro x
    rw [p2m_sum_prod (fun (j : Fin M) (a : Fin k) => G.p x a)]
    simp [h4]
  simp [this, h2]

lemma p2m_collapse {m k N M : ℕ} (G : GenModel m k) (K : ℝ) (S : Setting N M) (j : Fin M)
    (yy : Fin k) :
    expE G K S (SqrtAgreement.SRA.symm (truthful k)) j yy =
      ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * e K S y j yy := by
  unfold expE
  have h1 : ∀ (x : Fin N → Fin m) (y : Fin N → Fin M → Fin k),
      ∑ r : Reports N M k, weight G (SqrtAgreement.SRA.symm (truthful k)) x y r * e K S r j yy =
        ((∏ i, G.PX (x i)) * (∏ i, ∏ j, G.p (x i) (y i j))) * e K S y j yy := by
    intro x y
    rw [Finset.sum_eq_single y]
    · simp [weight, SqrtAgreement.SRA.symm, truthful]
    · intro r _ hr
      have : ∏ i, ∏ j, (SqrtAgreement.SRA.symm (truthful k) : Profile N M k) i j (y i j) (r i j) = 0 := by
        obtain ⟨i, j, h⟩ : ∃ i j, r i j ≠ y i j := by
          by_contra hc; push Not at hc; exact hr (funext fun i => funext fun j => hc i j)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp [SqrtAgreement.SRA.symm, truthful, h]))
      simp [weight, this]
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold p2mMu
  have h2 : ∀ x : Fin N → Fin m, (∏ i, G.PX (x i)) * (∏ i, ∏ j, G.p (x i) (y i j)) =
      ∏ i, (G.PX (x i) * ∏ j, G.p (x i) (y i j)) := fun x => by rw [Finset.prod_mul_distrib]
  simp_rw [h2]
  exact p2m_sum_prod (fun (i : Fin N) (a : Fin m) => G.PX a * ∏ j, G.p a (y i j))

def p2mB {M k : ℕ} (j1 j2 : Fin M) (yy : Fin k) (v : Fin M → Fin k) : ℝ :=
  if v j1 = yy ∧ v j2 = yy then 1 else 0

lemma p2m_prod_ind {M k : ℕ} (j1 j2 : Fin M) (hj : j1 ≠ j2) (yy : Fin k)
    (v : Fin M → Fin k) :
    p2mB j1 j2 yy v = ∏ j : Fin M, ((if j = j1 then (if v j = yy then (1:ℝ) else 0) else 1) *
      (if j = j2 then (if v j = yy then (1:ℝ) else 0) else 1)) := by
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true, p2mB]
  split_ifs <;> simp_all

lemma p2m_mu_b {m k M : ℕ} (G : GenModel m k) (hG : G.Valid) (j1 j2 : Fin M) (hj : j1 ≠ j2)
    (yy : Fin k) :
    ∑ v : Fin M → Fin k, p2mMu G v * p2mB j1 j2 yy v = G.agree yy := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  unfold p2mMu GenModel.agree
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ v : Fin M → Fin k, G.PX x * (∏ j, G.p x (v j)) * p2mB j1 j2 yy v =
      G.PX x * ∏ j : Fin M, (G.p x (v j) * ((if j = j1 then (if v j = yy then (1:ℝ) else 0) else 1) *
      (if j = j2 then (if v j = yy then (1:ℝ) else 0) else 1))) := by
    intro v
    rw [Finset.prod_mul_distrib, ← p2m_prod_ind j1 j2 hj]; ring
  simp_rw [this]
  rw [← Finset.mul_sum, p2m_sum_prod (fun (j : Fin M) (a : Fin k) => G.p x a *
    ((if j = j1 then (if a = yy then (1:ℝ) else 0) else 1) *
      (if j = j2 then (if a = yy then (1:ℝ) else 0) else 1)))]
  have key := Finset.prod_eq_mul (s := (Finset.univ : Finset (Fin M)))
    (f := fun j : Fin M => ∑ a : Fin k, G.p x a *
    ((if j = j1 then (if a = yy then (1:ℝ) else 0) else 1) *
      (if j = j2 then (if a = yy then (1:ℝ) else 0) else 1))) j1 j2 hj ?_ (by simp) (by simp)
  · rw [key]
    simp [hj, hj.symm, Finset.sum_ite_eq', sq]
  · intro c _ hc
    simp [hc.1, hc.2, h4]

lemma p2m_good (K α η f g : ℝ) (hα : 0 < α) (hK : 0 < K) (hη : 0 ≤ η) (hη2 : η ≤ α^2/2)
    (hg : α^2 ≤ g) (hfg : |f - g| ≤ η) :
    |K / Real.sqrt f - K / Real.sqrt g| ≤ 2 * K * η / α^3 := by
  have hf : α^2/2 ≤ f := by have := (abs_le.mp hfg).1; linarith
  have hsg : α ≤ Real.sqrt g := Real.le_sqrt_of_sq_le hg
  have hsf : α/2 ≤ Real.sqrt f := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsf0 : 0 < Real.sqrt f := by linarith
  have hsg0 : 0 < Real.sqrt g := by linarith
  have hf2 : Real.sqrt f ^ 2 = f := Real.sq_sqrt (by nlinarith)
  have hg2 : Real.sqrt g ^ 2 = g := Real.sq_sqrt (by nlinarith)
  have hd : |Real.sqrt g - Real.sqrt f| ≤ η / α := by
    have h1 : (Real.sqrt g - Real.sqrt f) * (Real.sqrt g + Real.sqrt f) = g - f := by nlinarith
    have h2 : |Real.sqrt g - Real.sqrt f| * (Real.sqrt g + Real.sqrt f) = |g - f| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt g + Real.sqrt f), ← abs_mul, h1]
    rw [le_div_iff₀ hα]
    have : |g - f| ≤ η := by rw [abs_sub_comm]; exact hfg
    nlinarith [abs_nonneg (Real.sqrt g - Real.sqrt f)]
  have : K / Real.sqrt f - K / Real.sqrt g = K * (Real.sqrt g - Real.sqrt f) / (Real.sqrt f * Real.sqrt g) := by
    field_simp
  rw [this, abs_div, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos hsf0 hsg0), div_le_div_iff₀ (mul_pos hsf0 hsg0) (by positivity)]
  have h3 : K * |Real.sqrt g - Real.sqrt f| ≤ K * (η / α) := mul_le_mul_of_nonneg_left hd hK.le
  have h4 : α / 2 * α ≤ Real.sqrt f * Real.sqrt g := by nlinarith
  have h5 : 0 ≤ K * (η / α) := by positivity
  calc K * |Real.sqrt g - Real.sqrt f| * α ^ 3 ≤ K * (η / α) * α ^ 3 := by gcongr
    _ = 2 * K * η * (α / 2 * α) := by field_simp
    _ ≤ 2 * K * η * (Real.sqrt f * Real.sqrt g) := by gcongr

lemma p2m_analytic (K α ε : ℝ) (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) :
    ∃ T0 : ℝ, 1 ≤ T0 ∧ ∀ T g X : ℝ, T0 ≤ T → α^2 ≤ g → g ≤ 1 → 0 ≤ X →
      |K / Real.sqrt ((1 + X) / T) - K / Real.sqrt g| ≤ ε/2 + (ε/2) * ((X - T*g)^2 / T) := by
  obtain ⟨η, hηpos, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ α^2/2 ∧ η ≤ ε * α^3 / (4*K) :=
    ⟨min (α^2/2) (ε * α^3 / (4*K)), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨C, hCpos, hC⟩ : ∃ C : ℝ, 0 < C ∧ C = 8 * K * (1 + 1/α) / (ε * η^2) :=
    ⟨_, by positivity, rfl⟩
  refine ⟨max (max 1 (2/η)) (C^2), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro T g X hT hg hg1 hX
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : 2/η ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : C^2 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hextra : 0 ≤ (ε/2) * ((X - T*g)^2 / T) := by positivity
  by_cases hgood : |(1 + X) / T - g| ≤ η
  · have := p2m_good K α η _ g hα hK hηpos.le hη1 hg hgood
    have h2 : 2 * K * η / α^3 ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : η * (4*K) ≤ ε * α^3 := by rwa [le_div_iff₀ (by positivity)] at hη2
      nlinarith
    linarith
  · push Not at hgood
    have hTη : 2 ≤ T * η := by
      have := (div_le_iff₀ hηpos).mp hT2; linarith
    have habs : T * η / 2 ≤ |X - T*g| := by
      have h1 : |(1 + X) / T - g| = |(1 + X) - T*g| / T := by
        rw [← abs_of_pos hTpos, ← abs_div, abs_of_pos hTpos]
        congr 1; field_simp
      rw [h1, lt_div_iff₀ hTpos] at hgood
      have h3 : |(1 + X) - T*g| ≤ |X - T*g| + 1 := by
        calc |(1 + X) - T*g| = |(X - T*g) + 1| := by ring_nf
          _ ≤ |X - T*g| + |(1:ℝ)| := abs_add_le _ _
          _ = _ := by simp
      nlinarith
    have hsq : T^2 * η^2 / 4 ≤ (X - T*g)^2 := by
      have := sq_le_sq' (by nlinarith [abs_nonneg (X - T*g)] : -|X - T*g| ≤ T * η / 2) habs
      have h0 : (T*η/2)^2 ≤ |X - T*g|^2 := by
        apply pow_le_pow_left₀ (by positivity) habs
      rw [sq_abs] at h0; nlinarith
    have hsq2 : T * η^2 / 4 ≤ (X - T*g)^2 / T := by
      rw [le_div_iff₀ hTpos]; nlinarith
    -- bound LHS
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt T := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hT1
    have hss : s * s = T := by rw [hs]; exact Real.mul_self_sqrt hTpos.le
    have hCs : C ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le hT3
    have hf : 1 / T ≤ (1 + X) / T := by gcongr; linarith
    have hfpos : 0 < (1 + X) / T := by positivity
    have hsf : 1 / s ≤ Real.sqrt ((1 + X) / T) := by
      apply Real.le_sqrt_of_sq_le
      calc (1 / s)^2 = 1 / T := by rw [div_pow, ← hss]; ring
        _ ≤ _ := hf
    have hsf0 : 0 < Real.sqrt ((1 + X) / T) := Real.sqrt_pos.mpr hfpos
    have hsg : α ≤ Real.sqrt g := Real.le_sqrt_of_sq_le hg
    have hA : K / Real.sqrt ((1 + X) / T) ≤ K * s := by
      rw [div_le_iff₀ hsf0]
      have : K * s * (1 / s) = K := by field_simp
      calc K = K * s * (1 / s) := this.symm
        _ ≤ K * s * Real.sqrt ((1 + X) / T) := by gcongr
    have hB : K / Real.sqrt g ≤ K / α := by gcongr
    have hA0 : 0 ≤ K / Real.sqrt ((1 + X) / T) := by positivity
    have hB0 : 0 ≤ K / Real.sqrt g := by positivity
    have hL : |K / Real.sqrt ((1 + X) / T) - K / Real.sqrt g| ≤ K * s + K / α := by
      rw [abs_le]; constructor <;> linarith
    have hK1 : K * s + K / α ≤ K * (1 + 1/α) * s := by
      have : K / α = K * (1/α) := by ring
      have h1α : 0 < 1/α := by positivity
      nlinarith [mul_pos hK h1α]
    have hK2 : K * (1 + 1/α) * s ≤ ε * η^2 / 8 * (s * s) := by
      have : K * (1 + 1/α) = ε * η^2 / 8 * C := by
        rw [hC]; field_simp
      rw [this]
      have : 0 ≤ ε * η^2 / 8 := by positivity
      calc ε * η^2 / 8 * C * s = ε * η^2 / 8 * (C * s) := by ring
        _ ≤ ε * η^2 / 8 * (s * s) := by gcongr
    rw [hss] at hK2
    have : ε * η^2 / 8 * T = (ε/2) * (T * η^2 / 4) := by ring
    have h5 : (ε/2) * (T * η^2 / 4) ≤ (ε/2) * ((X - T*g)^2 / T) := by gcongr
    linarith

lemma p2m_w_sum {m k N M : ℕ} (G : GenModel m k) (hG : G.Valid) :
    ∑ y : Fin N → Fin M → Fin k, ∏ i, p2mMu G (y i) = 1 := by
  rw [p2m_sum_prod (fun (_ : Fin N) (v : Fin M → Fin k) => p2mMu G v)]
  simp [p2mMu_sum G hG]

lemma p2m_w_pair {m k N M : ℕ} (G : GenModel m k) (hG : G.Valid) (a b : Fin N) (hab : a ≠ b)
    (φ ψ : (Fin M → Fin k) → ℝ) :
    ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * (φ (y a) * ψ (y b)) =
      (∑ v, p2mMu G v * φ v) * (∑ v, p2mMu G v * ψ v) := by
  have h1 : ∀ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * (φ (y a) * ψ (y b)) =
      ∏ i, (p2mMu G (y i) * ((if i = a then φ (y i) else 1) * (if i = b then ψ (y i) else 1))) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [h1]
  rw [p2m_sum_prod (fun (i : Fin N) (v : Fin M → Fin k) => p2mMu G v *
    ((if i = a then φ v else 1) * (if i = b then ψ v else 1)))]
  have key := Finset.prod_eq_mul (s := (Finset.univ : Finset (Fin N)))
    (f := fun i : Fin N => ∑ v : Fin M → Fin k, p2mMu G v *
    ((if i = a then φ v else 1) * (if i = b then ψ v else 1))) a b hab ?_ (by simp) (by simp)
  · rw [key]
    simp [hab, hab.symm]
  · intro c _ hc
    simp [hc.1, hc.2, p2mMu_sum G hG]

lemma p2m_w_single {m k N M : ℕ} (G : GenModel m k) (hG : G.Valid) (a : Fin N)
    (φ : (Fin M → Fin k) → ℝ) :
    ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * φ (y a) =
      ∑ v, p2mMu G v * φ v := by
  have h1 : ∀ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * φ (y a) =
      ∏ i, (p2mMu G (y i) * (if i = a then φ (y i) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [h1]
  rw [p2m_sum_prod (fun (i : Fin N) (v : Fin M → Fin k) => p2mMu G v *
    (if i = a then φ v else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have : ∏ i ∈ Finset.univ.erase a, (∑ v : Fin M → Fin k, p2mMu G v * (if i = a then φ v else 1)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have : i ≠ a := Finset.ne_of_mem_erase hi
    simp [this, p2mMu_sum G hG]
  rw [this]; simp

lemma p2m_agree_bounds {m k : ℕ} (G : GenModel m k) (hG : G.Valid) (α : ℝ) (hα : 0 < α)
    (hs : G.AlphaSeparated α) (yy : Fin k) : α^2 ≤ G.agree yy ∧ G.agree yy ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  have hp1 : ∀ x y, G.p x y ≤ 1 := by
    intro x y
    calc G.p x y ≤ ∑ y', G.p x y' :=
          Finset.single_le_sum (f := fun y' => G.p x y') (fun y' _ => h3 x y') (Finset.mem_univ y)
      _ = 1 := h4 x
  have hag : ∀ y, G.agree y ≤ 1 := by
    intro y
    unfold GenModel.agree
    calc ∑ x, G.PX x * G.p x y ^ 2 ≤ ∑ x, G.PX x * 1 := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (h1 x)
          have := h3 x y; have := hp1 x y
          nlinarith
      _ = 1 := by simp [h2]
  refine ⟨?_, hag yy⟩
  have hk : ((Finset.univ : Finset (Fin k)).offDiag).Nonempty := by
    by_contra hne
    have : G.delta = 0 := by unfold GenModel.delta; rw [dif_neg hne]
    have h := hs; unfold GenModel.AlphaSeparated at h
    linarith
  obtain ⟨⟨a, b⟩, hab⟩ := hk
  have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
  obtain ⟨y', hy'⟩ : ∃ y', y' ≠ yy := by
    by_cases h : a = yy
    · exact ⟨b, fun hb => hab' (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  have hmem : (yy, y') ∈ (Finset.univ : Finset (Fin k)).offDiag := by
    simp [Finset.mem_offDiag, hy'.symm]
  have hdelta : G.delta ≤ G.csGap yy y' := by
    have hne : ((Finset.univ : Finset (Fin k)).offDiag).Nonempty := ⟨_, hmem⟩
    have h := Finset.inf'_le (f := fun p : Fin k × Fin k => G.csGap p.1 p.2) (s := (Finset.univ : Finset (Fin k)).offDiag) hmem
    unfold GenModel.delta
    rw [dif_pos hne]
    exact h
  have hα' : α ≤ G.csGap yy y' := le_trans hs hdelta
  unfold GenModel.csGap at hα'
  have hsum : 0 ≤ ∑ x, G.PX x * G.p x yy * G.p x y' :=
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (h1 x) (h3 _ _)) (h3 _ _)
  have hg0 : 0 ≤ G.agree yy := Finset.sum_nonneg fun x _ => mul_nonneg (h1 x) (sq_nonneg _)
  have hle : Real.sqrt (G.agree yy * G.agree y') ≤ Real.sqrt (G.agree yy) :=
    Real.sqrt_le_sqrt (by nlinarith [hag y'])
  have h5 : α ≤ Real.sqrt (G.agree yy) := by linarith
  calc α^2 ≤ (Real.sqrt (G.agree yy))^2 := by gcongr
    _ = G.agree yy := Real.sq_sqrt hg0

lemma p2m_var {m k N M : ℕ} (G : GenModel m k) (hG : G.Valid) (yy : Fin k)
    (hg0 : 0 ≤ G.agree yy) (hg1 : G.agree yy ≤ 1) (A : Finset (Fin N)) (j1 j2 : Fin N → Fin M)
    (hj : ∀ i ∈ A, j1 i ≠ j2 i) :
    ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) *
      (∑ i ∈ A, (p2mB (j1 i) (j2 i) yy (y i) - G.agree yy)) ^ 2 ≤ (A.card : ℝ) := by
  set g := G.agree yy with hgdef
  have hw : ∀ y : Fin N → Fin M → Fin k, 0 ≤ ∏ i, p2mMu G (y i) :=
    fun y => Finset.prod_nonneg fun i _ => p2mMu_nonneg G hG _
  have hexp : ∀ i ∈ A, ∑ v, p2mMu G v * (p2mB (j1 i) (j2 i) yy v - g) = 0 := by
    intro i hi
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, p2m_mu_b G hG _ _ (hj i hi) yy, ← Finset.sum_mul, p2mMu_sum G hG]
    ring
  have hb : ∀ i v, 0 ≤ p2mB (j1 i) (j2 i) yy v ∧ p2mB (j1 i) (j2 i) yy v ≤ 1 := by
    intro i v; unfold p2mB; split_ifs <;> simp
  have hsq : ∀ i, ∑ v, p2mMu G v * ((p2mB (j1 i) (j2 i) yy v - g) * (p2mB (j1 i) (j2 i) yy v - g)) ≤ 1 := by
    intro i
    rw [← p2mMu_sum G hG (k := k) (M := M)]
    apply Finset.sum_le_sum; intro v _
    have := p2mMu_nonneg G hG v
    have h1 := hb i v
    have : (p2mB (j1 i) (j2 i) yy v - g) * (p2mB (j1 i) (j2 i) yy v - g) ≤ 1 := by nlinarith
    nlinarith
  have hterm : ∀ i ∈ A, ∀ i' ∈ A, ∑ y : Fin N → Fin M → Fin k, (∏ l, p2mMu G (y l)) *
      ((p2mB (j1 i) (j2 i) yy (y i) - g) * (p2mB (j1 i') (j2 i') yy (y i') - g)) ≤
      if i' = i then 1 else 0 := by
    intro i hi i' hi'
    by_cases h : i' = i
    · subst h
      simp only [if_true]
      rw [p2m_w_single G hG i' (fun v => (p2mB (j1 i') (j2 i') yy v - g) * (p2mB (j1 i') (j2 i') yy v - g))]
      exact hsq i'
    · rw [if_neg h, p2m_w_pair G hG i i' (Ne.symm h) (fun v => p2mB (j1 i) (j2 i) yy v - g)
        (fun v => p2mB (j1 i') (j2 i') yy v - g), hexp i hi]
      simp
  calc ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) *
      (∑ i ∈ A, (p2mB (j1 i) (j2 i) yy (y i) - g)) ^ 2
      = ∑ i ∈ A, ∑ i' ∈ A, ∑ y : Fin N → Fin M → Fin k, (∏ l, p2mMu G (y l)) *
      ((p2mB (j1 i) (j2 i) yy (y i) - g) * (p2mB (j1 i') (j2 i') yy (y i') - g)) := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ A, ∑ i' ∈ A, (if i' = i then (1:ℝ) else 0) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => hterm i hi i' hi'
    _ = A.card := by
        have : ∀ i ∈ A, ∑ i' ∈ A, (if i' = i then (1:ℝ) else 0) = 1 := by
          intro i hi; simp [hi]
        rw [Finset.sum_congr rfl this]; simp

theorem solution (n : ℕ) (α K ε : ℝ) (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ (k m : ℕ) (G : GenModel m k), G.Valid → G.AlphaSeparated α →
      ∀ (N M : ℕ), N0 < N → ∀ S : Setting N M, S.Valid n →
        ∀ (j : Fin M) (y : Fin k),
          |expE G K S (SqrtAgreement.SRA.symm (truthful k)) j y - K / Real.sqrt (G.agree y)| ≤ ε := by
  obtain ⟨T0, hT01, hT0⟩ := p2m_analytic K α ε hα hK hε
  refine ⟨n + ⌈T0⌉₊, ?_⟩
  intro k m G hG hsep N M hN S hS j yy
  obtain ⟨hgα, hg1⟩ := p2m_agree_bounds G hG α hα hsep yy
  have hg0 : 0 ≤ G.agree yy := by nlinarith
  obtain ⟨hleg, -, hlegal3⟩ := hS.1
  have hcard := hS.2 j
  set A : Finset (Fin N) := Finset.univ \ S.tasks j with hA
  have hAcard : (A.card : ℝ) = (N : ℝ) - ((S.tasks j).card : ℝ) := by
    have : A.card = N - (S.tasks j).card := by
      rw [hA, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
    rw [this, Nat.cast_sub (by simpa using Finset.card_le_univ (S.tasks j))]
  have hTge : T0 ≤ (A.card : ℝ) := by
    rw [hAcard]
    have h1 : (⌈T0⌉₊ : ℝ) ≥ T0 := Nat.le_ceil T0
    have h2 : (n : ℝ) + ⌈T0⌉₊ < N := by exact_mod_cast hN
    have h3 : ((S.tasks j).card : ℝ) ≤ n := by exact_mod_cast hcard
    linarith
  set T : ℝ := (A.card : ℝ) with hTdef
  have hTpos : 0 < T := by linarith
  set X : (Fin N → Fin M → Fin k) → ℝ := fun y =>
    ∑ i ∈ A, p2mB (S.j1 j i) (S.j2 j i) yy (y i) with hX
  have he : ∀ y : Fin N → Fin M → Fin k, e K S y j yy = K / Real.sqrt ((1 + X y) / T) := by
    intro y
    unfold e fbar
    rw [← hAcard, one_div_mul_eq_div]
    rfl
  have hw0 : ∀ y : Fin N → Fin M → Fin k, 0 ≤ ∏ i, p2mMu G (y i) :=
    fun y => Finset.prod_nonneg fun i _ => p2mMu_nonneg G hG _
  have hD : ∀ y : Fin N → Fin M → Fin k, X y - T * G.agree yy =
      ∑ i ∈ A, (p2mB (S.j1 j i) (S.j2 j i) yy (y i) - G.agree yy) := by
    intro y
    rw [Finset.sum_sub_distrib]
    simp [hX, hTdef]
  have hvar := p2m_var (N := N) G hG yy hg0 hg1 A (S.j1 j) (S.j2 j) (by
    intro i hi
    have : i ∉ S.tasks j := by simpa [hA] using hi
    exact (hlegal3 j i this).2.2)
  rw [p2m_collapse]
  have hsum : ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * (K / Real.sqrt (G.agree yy))
      = K / Real.sqrt (G.agree yy) := by
    rw [← Finset.sum_mul, p2m_w_sum G hG, one_mul]
  have hdiff : ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * e K S y j yy
      - K / Real.sqrt (G.agree yy) = ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) *
      (e K S y j yy - K / Real.sqrt (G.agree yy)) := by
    conv_lhs => rw [← hsum]
    rw [← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  rw [hdiff]
  calc |∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) * (e K S y j yy - K / Real.sqrt (G.agree yy))|
      ≤ ∑ y : Fin N → Fin M → Fin k, |(∏ i, p2mMu G (y i)) * (e K S y j yy - K / Real.sqrt (G.agree yy))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) *
        (ε/2 + (ε/2) * ((∑ i ∈ A, (p2mB (S.j1 j i) (S.j2 j i) yy (y i) - G.agree yy))^2 / T)) := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hw0 y)]
        apply mul_le_mul_of_nonneg_left _ (hw0 y)
        rw [he y, ← hD y]
        exact hT0 T _ _ hTge hgα hg1 (Finset.sum_nonneg fun i _ => by unfold p2mB; split_ifs <;> simp)
    _ = ε/2 + (ε/2) * ((1/T) * ∑ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) *
        (∑ i ∈ A, (p2mB (S.j1 j i) (S.j2 j i) yy (y i) - G.agree yy))^2) := by
        have : ∀ y : Fin N → Fin M → Fin k, (∏ i, p2mMu G (y i)) *
          (ε/2 + (ε/2) * ((∑ i ∈ A, (p2mB (S.j1 j i) (S.j2 j i) yy (y i) - G.agree yy))^2 / T)) =
          (ε/2) * (∏ i, p2mMu G (y i)) + (ε/2) * (1/T) * ((∏ i, p2mMu G (y i)) *
          (∑ i ∈ A, (p2mB (S.j1 j i) (S.j2 j i) yy (y i) - G.agree yy))^2) := by
          intro y; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p2m_w_sum G hG]
        ring
    _ ≤ ε/2 + (ε/2) * ((1/T) * T) := by
        gcongr
    _ = ε := by field_simp; ring
