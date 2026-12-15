-- Prove2me | solution 1 for HiddenIntSDP.OracleBound.deterministic_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:28:15.943948+00:00
-- url     : https://prove2.me/submissions/7865fecf-b28b-4840-aa36-9a9ca8c918c8

import Definitions.hex_4e.hex_75.Def_HiddenIntSDP_OracleBound_Proof

open HiddenIntSDP.OracleBound


lemma knap_aux {ι : Type*} [DecidableEq ι] (b x : ι → ℝ) :
    ∀ (m : ℕ) (J : Finset ι) (B : ℝ), J.card = m → 0 ≤ B → (∀ j ∈ J, 0 ≤ x j ∧ x j ≤ 1) →
    0 ≤ ∑ j ∈ J, b j * x j + B →
    ∃ S ⊆ J, 0 ≤ ∑ j ∈ S, b j + B ∧ ∑ j ∈ J, x j ≤ (S.card : ℝ) + 1 := by
  intro m
  induction m generalizing x with
  | zero =>
    intro J B hc hB hx h
    have : J = ∅ := Finset.card_eq_zero.mp hc
    subst this
    exact ⟨∅, by simp, by simpa using hB, by simp⟩
  | succ m ih =>
    intro J B hc hB hx h
    have hne : J.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨j1, hj1, hmax⟩ := Finset.exists_max_image J b hne
    have hcard : (J.erase j1).card = m := by rw [Finset.card_erase_of_mem hj1]; omega
    have hsumJ : ∑ j ∈ J, x j = x j1 + ∑ j ∈ J.erase j1, x j := by
      rw [Finset.add_sum_erase _ _ hj1]
    have hsumJb : ∑ j ∈ J, b j * x j = b j1 * x j1 + ∑ j ∈ J.erase j1, b j * x j := by
      rw [Finset.add_sum_erase _ (fun j => b j * x j) hj1]
    obtain ⟨hx1, hx1'⟩ := hx j1 hj1
    have hx' : ∀ j ∈ J.erase j1, 0 ≤ x j ∧ x j ≤ 1 := fun j hj => hx j (Finset.mem_of_mem_erase hj)
    by_cases hb : 0 ≤ b j1
    · obtain ⟨S', hS', h1, h2⟩ := ih x (J.erase j1) (B + b j1) hcard (by linarith) hx'
        (by nlinarith)
      have hnot : j1 ∉ S' := fun hm => by simpa using hS' hm
      refine ⟨insert j1 S', ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hj1
        · exact Finset.mem_of_mem_erase (hS' hj)
      · rw [Finset.sum_insert hnot]; linarith
      · rw [Finset.card_insert_of_notMem hnot, hsumJ]; push_cast; linarith
    · push_neg at hb
      by_cases hs : ∑ j ∈ J, x j ≤ 1
      · exact ⟨∅, by simp, by simpa using hB, by simp; linarith⟩
      push_neg at hs
      have hle : ∑ j ∈ J, b j * x j ≤ b j1 * ∑ j ∈ J, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => by
          have := hmax j hj
          have := (hx j hj).1
          nlinarith
      have hB1 : 0 ≤ B + b j1 := by nlinarith
      have hle' : ∑ j ∈ J.erase j1, b j * x j ≤ b j1 * ∑ j ∈ J.erase j1, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => by
          have := hmax j (Finset.mem_of_mem_erase hj)
          have := (hx' j hj).1
          nlinarith
      set T := ∑ j ∈ J.erase j1, x j with hT
      have hTpos : 0 < T := by linarith
      set δ := 1 - x j1 with hδ
      have hδT : δ < T := by linarith
      set c := (T - δ) / T with hc
      have hc0 : 0 ≤ c := div_nonneg (by linarith) hTpos.le
      have hc1 : c ≤ 1 := by rw [hc, div_le_one hTpos]; linarith
      obtain ⟨S', hS', h1, h2⟩ := ih (fun j => c * x j) (J.erase j1) (B + b j1) hcard hB1
        (fun j hj => ⟨mul_nonneg hc0 (hx' j hj).1, by nlinarith [hx' j hj]⟩)
        (by
          have e1 : ∑ j ∈ J.erase j1, b j * (c * x j) = c * ∑ j ∈ J.erase j1, b j * x j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [e1]
          have e2 : c * T = T - δ := by rw [hc]; field_simp
          -- c*Σbx ≥ Σbx - δ b1 ... via (1-c) = δ/T
          have e3 : (1 - c) * T = δ := by nlinarith
          have : (1 - c) * (∑ j ∈ J.erase j1, b j * x j) ≤ (1 - c) * (b j1 * T) :=
            mul_le_mul_of_nonneg_left hle' (by linarith)
          nlinarith)
      have hnot : j1 ∉ S' := fun hm => by simpa using hS' hm
      refine ⟨insert j1 S', ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hj1
        · exact Finset.mem_of_mem_erase (hS' hj)
      · rw [Finset.sum_insert hnot]; linarith
      · rw [Finset.card_insert_of_notMem hnot, hsumJ]
        have e4 : ∑ j ∈ J.erase j1, c * x j = c * T := by rw [← Finset.mul_sum]
        have e2 : c * T = T - δ := by rw [hc]; field_simp
        rw [e4, e2] at h2
        push_cast; linarith

lemma psd_le_one {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hP : Y.PosSemidef)
    (hd : ∀ i, Y i i = 1) (i j : Fin n) : Y i j ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [hd]
  have h1 := hP.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ)
  have hs : Y j i = Y i j := by
    have := hP.1.apply i j
    simpa using this
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_sub_distrib, sub_mul, mul_sub,
    Finset.sum_ite_eq, h, Ne.symm h, hd] at h1
  linarith

lemma block_card {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig) (a : Fin k) :
    ((Finset.univ.filter (fun i => sig i = a)).card : ℝ) = ell n k := by
  have h := hbal a
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold ell
  rw [eq_div_iff hk']
  exact_mod_cast h

lemma ell_pos {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) : 0 < ell n k := by
  unfold ell; positivity

lemma row_sum_D {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) (j : Fin n) :
    ∑ i, (Y - Ystar sig) j i = 0 := by
  have h1 : ∑ i, Y j i = ell n k := by
    have := congrFun hY.1 j
    simpa [Matrix.mulVec, dotProduct, ell] using this
  have h2 : ∑ i, Ystar sig j i = ell n k := by
    have : ∑ i, Ystar sig j i = ((Finset.univ.filter (fun i => sig i = sig j)).card : ℝ) := by
      unfold Ystar
      rw [Finset.sum_boole]
      simp only [eq_comm]
    rw [this, block_card hk sig hbal]
  simp [Matrix.sub_apply, Finset.sum_sub_distrib, h1, h2]

lemma col_sum_D {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) (i : Fin n) :
    ∑ j, (Y - Ystar sig) j i = 0 := by
  have := row_sum_D hk sig hbal Y hY i
  have hs : ∀ j, (Y - Ystar sig) j i = (Y - Ystar sig) i j := by
    intro j
    have h1 : Y j i = Y i j := by
      have := hY.2.2.1.1.apply i j
      simpa using this
    have h2 : Ystar sig j i = Ystar sig i j := by
      unfold Ystar; simp [eq_comm]
    simp [Matrix.sub_apply, h1, h2]
  rw [Finset.sum_congr rfl (fun j _ => hs j)]; exact this

lemma beta_self {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) : beta mu sig g j (sig j) = 0 := by
  simp [beta]

lemma step1 {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ j, ∑ i, D j i = 0) (hC : ∀ i, ∑ j, D j i = 0) :
    ∑ j, ∑ i, D j i * beta mu sig g j (sig i) =
      frob D (Gmat g * (EH mu sig).transpose) + (1 / 4 : ℝ) * frob D (EH mu sig * (EH mu sig).transpose) := by
  have hpt : ∀ j i, D j i * beta mu sig g j (sig i) =
      D j i * (Gmat g * (EH mu sig).transpose) j i
      + (1 / 4 : ℝ) * (D j i * (EH mu sig * (EH mu sig).transpose) j i)
      - D j i * (@inner ℝ _ _ (mu (sig j)) (g j) + (1/8 : ℝ) * ‖mu (sig j)‖ ^ 2)
      - (1/8 : ℝ) * (D j i * ‖mu (sig i)‖ ^ 2) := by
    intro j i
    have e1 : (Gmat g * (EH mu sig).transpose) j i = @inner ℝ _ _ (mu (sig i)) (g j) := by
      simp [Matrix.mul_apply, Gmat, EH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have e2 : (EH mu sig * (EH mu sig).transpose) j i = @inner ℝ _ _ (mu (sig i)) (mu (sig j)) := by
      simp [Matrix.mul_apply, EH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have e3 : ‖mu (sig j) - mu (sig i)‖ ^ 2 = ‖mu (sig j)‖ ^ 2 - 2 * @inner ℝ _ _ (mu (sig j)) (mu (sig i)) + ‖mu (sig i)‖ ^ 2 :=
      norm_sub_sq_real _ _
    have e4 : @inner ℝ _ _ (mu (sig i) - mu (sig j)) (g j) = @inner ℝ _ _ (mu (sig i)) (g j) - @inner ℝ _ _ (mu (sig j)) (g j) := inner_sub_left _ _ _
    have e5 : @inner ℝ _ _ (mu (sig i)) (mu (sig j)) = @inner ℝ _ _ (mu (sig j)) (mu (sig i)) := real_inner_comm _ _
    rw [e1, e2, e5]
    unfold beta kappa
    rw [e4, e3]
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ j, ∑ i, D j i * (@inner ℝ _ _ (mu (sig j)) (g j) + (1/8 : ℝ) * ‖mu (sig j)‖ ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.sum_mul, hR j, zero_mul]
  have h2 : ∑ j, ∑ i, D j i * ‖mu (sig i)‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_mul, hC i, zero_mul]
  unfold frob
  rw [h1, h2]; ring

lemma ip_bdd {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    BddAbove {v : ℝ | ∃ X : Matrix (Fin n) (Fin k) ℝ,
    IPFeasible sig X ∧ 0 ≤ ipObj mu sig g X ∧
    v = ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a} := by
  refine ⟨n, ?_⟩
  rintro v ⟨X, hX, -, rfl⟩
  calc ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hX.2 j
    _ = n := by simp

lemma ip_ge {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (am : Fin n → Fin k)
    (ham : ∀ j, am j ≠ sig j) (hS : 0 ≤ ∑ j ∈ S, beta mu sig g j (am j)) :
    (S.card : ℝ) ≤ IP1 mu sig g := by
  classical
  apply le_csSup (ip_bdd mu sig g)
  let X : Matrix (Fin n) (Fin k) ℝ := fun j a => if j ∈ S ∧ a = am j then 1 else 0
  have hrow : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a = if j ∈ S then 1 else 0 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [X, hj, true_and, if_true]
      rw [Finset.sum_ite_eq' ]
      simp [ham j]
    · simp [X, hj]
  refine ⟨X, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j a _
    by_cases h : j ∈ S ∧ a = am j <;> simp [X, h]
  · intro j; rw [hrow]; split_ifs <;> simp
  · have : ipObj mu sig g X = ∑ j ∈ S, beta mu sig g j (am j) := by
      unfold ipObj
      have : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), beta mu sig g j a * X j a =
          if j ∈ S then beta mu sig g j (am j) else 0 := by
        intro j
        by_cases hj : j ∈ S
        · simp only [X, hj, true_and, if_true, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq']
          simp [ham j]
        · simp [X, hj]
      rw [Finset.sum_congr rfl fun j _ => this j]
      simp [Finset.sum_ite_mem]
    rw [this]; exact hS
  · simp only [hrow]
    simp

lemma sum_split {k : ℕ} (f : Fin k → ℝ) (c : Fin k) :
    ∑ a, f a = f c + ∑ a ∈ Finset.univ.filter (fun a => a ≠ c), f a := by
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a = c) f
  rw [Finset.filter_eq' ] at this
  simp only [Finset.mem_univ, if_true, Finset.sum_singleton] at this
  rw [← this]

lemma eta_diff {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (F : Matrix (Fin n) (Fin k) ℝ)
    (hF : ∀ j, ∑ a, F j a = 1) :
    eta mu sig g F - eta mu sig g (Fstar sig) = -8 * ipObj mu sig g F := by
  have hrow : ∀ j, ∑ a, ‖hbar mu sig g j - mu a‖ ^ 2 * F j a - ‖hbar mu sig g j - mu (sig j)‖ ^ 2
      = -8 * ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), beta mu sig g j a * F j a := by
    intro j
    rw [sum_split _ (sig j), Finset.mul_sum]
    have h1 := hF j
    rw [sum_split _ (sig j)] at h1
    have hc : ∀ a, ‖hbar mu sig g j - mu a‖ ^ 2 - ‖hbar mu sig g j - mu (sig j)‖ ^ 2
        = -8 * beta mu sig g j a := by
      intro a
      unfold hbar beta kappa
      have e1 : mu (sig j) + (2 * (1 / 8 : ℝ))⁻¹ • g j - mu a = (mu (sig j) - mu a) + (4 : ℝ) • g j := by
        norm_num; abel
      have e2 : mu (sig j) + (2 * (1 / 8 : ℝ))⁻¹ • g j - mu (sig j) = (4 : ℝ) • g j := by
        norm_num
      rw [e1, e2, norm_add_sq_real, inner_smul_right, norm_smul]
      have e3 : @inner ℝ _ _ (mu a - mu (sig j)) (g j) = - @inner ℝ _ _ (mu (sig j) - mu a) (g j) := by
        rw [← inner_neg_left]; congr 1; abel
      rw [e3, norm_sub_rev (mu (sig j)) (mu a)]
      simp [mul_pow, Real.norm_eq_abs]
      ring
    have hsum : ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), ‖hbar mu sig g j - mu a‖ ^ 2 * F j a
        - ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * (1 - F j (sig j))
        = ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), -8 * (beta mu sig g j a * F j a) := by
      have : 1 - F j (sig j) = ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by linarith
      rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := hc a
      linear_combination F j a * this
    have h0 : ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * F j (sig j) - ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * 1
        = ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * (F j (sig j) - 1) := by ring
    linarith [hsum]
  unfold eta ipObj
  have : ∑ j, ∑ a, ‖hbar mu sig g j - mu a‖ ^ 2 * Fstar sig j a =
      ∑ j, ‖hbar mu sig g j - mu (sig j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fstar]
  rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hrow j

lemma half_l1 {n k : ℕ} (sig : Fin n → Fin k) (F : Matrix (Fin n) (Fin k) ℝ)
    (hF : IsAssignment F) :
    (1 / 2 : ℝ) * l1 (F - Fstar sig) =
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
  unfold l1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : ∀ a, 0 ≤ F j a := fun a => by rcases hF.1 j a with h | h <;> rw [h] <;> norm_num
  have h1 := hF.2 j
  rw [sum_split _ (sig j)] at h1
  have hs0 : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a :=
    Finset.sum_nonneg fun a _ => hnn a
  rw [sum_split _ (sig j)]
  have : ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), |(F - Fstar sig) j a| =
      ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have : a ≠ sig j := by simpa using ha
    simp [Fstar, Ne.symm this, abs_of_nonneg (hnn a)]
  rw [this]
  have h2 : |(F - Fstar sig) j (sig j)| = 1 - F j (sig j) := by
    simp [Fstar]
    rw [abs_of_nonpos (by linarith)]; ring
  rw [h2]; linarith

lemma zero_one_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h01 : ∀ i ∈ s, f i = 0 ∨ f i = 1)
    (hle : ∑ i ∈ s, f i ≤ 1) : ∑ i ∈ s, f i = 0 ∨ ∑ i ∈ s, f i = 1 := by
  by_cases h : ∀ i ∈ s, f i = 0
  · left; exact Finset.sum_eq_zero h
  · right
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    have h1 : f i = 1 := (h01 i hi).resolve_left hne
    have hnn : ∀ i ∈ s, 0 ≤ f i := fun i hi => by rcases h01 i hi with h | h <;> rw [h] <;> norm_num
    have := Finset.single_le_sum hnn hi
    linarith

lemma ip_eq_oracle {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) : IP1 mu sig g = oracleErr mu sig g := by
  unfold IP1 oracleErr
  congr 1
  ext v
  constructor
  · rintro ⟨X, ⟨h01, hle⟩, hobj, rfl⟩
    let F : Matrix (Fin n) (Fin k) ℝ := fun j a =>
      if a = sig j then 1 - ∑ a' ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a' else X j a
    have hFne : ∀ j a, a ≠ sig j → F j a = X j a := fun j a h => by simp [F, h]
    have hFeq : ∀ j, F j (sig j) = 1 - ∑ a' ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a' :=
      fun j => by simp [F]
    have hsumF : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a =
        ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a := fun j =>
      Finset.sum_congr rfl fun a ha => hFne j a (by simpa using ha)
    have hass : IsAssignment F := by
      refine ⟨fun j a => ?_, fun j => ?_⟩
      · by_cases h : a = sig j
        · subst h
          rw [hFeq]
          rcases zero_one_sum _ _ (fun a ha => h01 j a (by simpa using ha)) (hle j) with h | h
          · right; rw [h]; norm_num
          · left; rw [h]; norm_num
        · rw [hFne j a h]; exact h01 j a h
      · rw [sum_split _ (sig j), hsumF, hFeq]; ring
    have hdiff := eta_diff mu sig g F hass.2
    have hobjF : ipObj mu sig g F = ipObj mu sig g X := by
      unfold ipObj
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_
      rw [hFne j a (by simpa using ha)]
    refine ⟨F, hass, ?_, ?_⟩
    · rw [hobjF] at hdiff; linarith
    · rw [half_l1 sig F hass]
      exact Finset.sum_congr rfl fun j _ => (hsumF j).symm
  · rintro ⟨F, hass, hη, rfl⟩
    have hdiff := eta_diff mu sig g F hass.2
    have hnn : ∀ j a, 0 ≤ F j a := fun j a => by rcases hass.1 j a with h | h <;> rw [h] <;> norm_num
    refine ⟨F, ⟨fun j a _ => hass.1 j a, fun j => ?_⟩, ?_, half_l1 sig F hass⟩
    · have h1 := hass.2 j
      rw [sum_split _ (sig j)] at h1
      linarith [hnn j (sig j)]
    · linarith
lemma exists_other {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (j : Fin n) :
    ∃ a : Fin k, a ≠ sig j := by
  by_cases h : sig j = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
  · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩

theorem gamma_le {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y)
    (h17 : 0 ≤ S3 mu sig g Y + (1 / 4 : ℝ) * S4 mu sig Y) :
    gamma sig Y ≤ 4 * ell n k * IP1 mu sig g := by
  classical
  have hℓ := ell_pos hn hk
  have hR := row_sum_D hk sig hbal Y hY
  have hC := col_sum_D hk sig hbal Y hY
  have h0 : 0 ≤ ∑ j, ∑ i, (Y - Ystar sig) j i * beta mu sig g j (sig i) := by
    rw [step1 mu sig g _ hR hC]; unfold S3 S4 at h17; exact h17
  have hex : ∀ j, ∃ a : Fin k, a ≠ sig j ∧ ∀ a', a' ≠ sig j → beta mu sig g j a' ≤ beta mu sig g j a := by
    intro j
    obtain ⟨a0, ha0⟩ := exists_other hk sig j
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun a => a ≠ sig j))
      (beta mu sig g j) ⟨a0, by simpa using ha0⟩
    exact ⟨a, by simpa using ha, fun a' h => hmax a' (by simpa using h)⟩
  choose am ham hmax using hex
  set b : Fin n → ℝ := fun j => beta mu sig g j (am j) with hb
  set y : Fin n → ℝ := fun j => ∑ i, if sig i = sig j then 0 else Y j i with hy
  set yin : Fin n → ℝ := fun j => ∑ i, if sig i = sig j then Y j i else 0 with hyin
  have hYnn : ∀ i j, 0 ≤ Y i j := hY.2.2.2
  have hYle : ∀ i j, Y i j ≤ 1 := fun i j => psd_le_one Y hY.2.2.1 hY.2.1 i j
  have hrowY : ∀ j, ∑ i, Y j i = ell n k := by
    intro j
    have := congrFun hY.1 j
    simpa [Matrix.mulVec, dotProduct, ell] using this
  have hsplit : ∀ j, yin j + y j = ell n k := by
    intro j
    rw [← hrowY j, hy, hyin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hy0 : ∀ j, 0 ≤ y j := fun j => Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact le_rfl
    · exact hYnn _ _
  have hyin0 : ∀ j, 0 ≤ yin j := fun j => Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact hYnn _ _
    · exact le_rfl
  have hyl : ∀ j, y j ≤ ell n k := fun j => by linarith [hsplit j, hyin0 j]
  -- gamma = 2 * sum y
  have hgam : gamma sig Y = 2 * ∑ j, y j := by
    unfold gamma l1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpt : ∀ i, |(Y - Ystar sig) j i| = 2 * (if sig i = sig j then 0 else Y j i) - (Y - Ystar sig) j i := by
      intro i
      by_cases h : sig i = sig j
      · have : Ystar sig j i = 1 := by simp [Ystar, h]
        simp only [h, if_true, Matrix.sub_apply, this]
        rw [abs_of_nonpos (by linarith [hYle j i])]; ring
      · have : Ystar sig j i = 0 := by simp [Ystar, Ne.symm h, ne_comm.mp h]
        simp only [h, if_false, Matrix.sub_apply, this]
        rw [abs_of_nonneg (by linarith [hYnn j i])]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, hR j, ← Finset.mul_sum]
    simp [hy]
  -- main inequality
  have hrowle : ∀ j, ∑ i, (Y - Ystar sig) j i * beta mu sig g j (sig i) ≤ b j * y j := by
    intro j
    rw [hy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : sig i = sig j
    · simp only [h, if_true, mul_zero, beta_self, mul_zero, le_refl]
    · have : Ystar sig j i = 0 := by simp [Ystar, Ne.symm h]
      simp only [h, if_false, Matrix.sub_apply, this, sub_zero]
      have := hmax j (sig i) h
      have := hYnn j i
      nlinarith
  have hby : 0 ≤ ∑ j, b j * y j := le_trans h0 (Finset.sum_le_sum fun j _ => hrowle j)
  set x : Fin n → ℝ := fun j => y j / ell n k with hx
  have hbx : 0 ≤ ∑ j ∈ Finset.univ, b j * x j + 0 := by
    have : ∑ j ∈ Finset.univ, b j * x j = (∑ j, b j * y j) / ell n k := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by simp [hx]; ring
    rw [this]; simpa using div_nonneg hby hℓ.le
  obtain ⟨S, -, hS1, hS2⟩ := knap_aux b x n Finset.univ 0 (by simp) le_rfl
    (fun j _ => ⟨div_nonneg (hy0 j) hℓ.le, (div_le_one hℓ).mpr (hyl j)⟩) hbx
  have hIPS : (S.card : ℝ) ≤ IP1 mu sig g := ip_ge mu sig g S am ham (by simpa using hS1)
  have hsumx : ∑ j, x j ≤ 2 * IP1 mu sig g := by
    by_cases hpos : ∃ j, 0 ≤ b j
    · obtain ⟨j0, hj0⟩ := hpos
      have h1 : ((({j0} : Finset (Fin n)).card : ℕ) : ℝ) ≤ IP1 mu sig g :=
        ip_ge mu sig g {j0} am ham (by simpa using hj0)
      simp at h1
      linarith
    · push_neg at hpos
      have hz : ∀ j, x j = 0 := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨j1, hj1⟩ := hcon
        have hxpos : 0 < x j1 := lt_of_le_of_ne (div_nonneg (hy0 j1) hℓ.le) (Ne.symm hj1)
        have : ∑ j, b j * x j < 0 := by
          apply Finset.sum_neg'
          · intro j _
            exact mul_nonpos_of_nonpos_of_nonneg (hpos j).le (div_nonneg (hy0 j) hℓ.le)
          · exact ⟨j1, Finset.mem_univ _, mul_neg_of_neg_of_pos (hpos j1) hxpos⟩
        simp at hbx; linarith
      simp only [hz, Finset.sum_const_zero]
      have : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
  rw [hgam]
  have : ∑ j, y j = ell n k * ∑ j, x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [hx]; field_simp
  rw [this]
  nlinarith

theorem solution {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y)
    (h17 : 0 ≤ S3 mu sig g Y + (1 / 4 : ℝ) * S4 mu sig Y) :
    gamma sig Y ≤ 4 * ell n k * IP1 mu sig g ∧
    IP1 mu sig g = oracleErr mu sig g :=
  ⟨gamma_le hn hk mu sig hbal g Y hY h17, ip_eq_oracle mu sig g⟩
