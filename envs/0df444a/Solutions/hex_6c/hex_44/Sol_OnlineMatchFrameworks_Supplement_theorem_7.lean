-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:13:59.729163+00:00
-- url     : https://prove2.me/submissions/30e30818-64e1-4dc3-80d1-1210a1739335

import Definitions.hex_2e.hex_d6.Def_OnlineMatchFrameworks_Supplement_ItemArrivalAlgorithm

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 7 (corrected algorithm description).** arXiv:1907.03963v6, Theorem 7, p.29: "For an
appropriate choice of parameters ϕ, ρ, c, our algorithm is a 0.027-approximation."

**Formalization Note.** The parameters are chosen once, before the instance (the proof takes `ρ = 1/4`,
`ϕ = 0.37`, `c ≈ 0.9249`, p.53), in the ranges `ϕ ∈ (0,1)`, `ρ ∈ (0,1/2)` (p.28) and `c ∈ (0,1)` (p.52).
`OPT` is the optimal adaptive policy, not LP (6). `π_Small` is the thinned rule analysed in the proof of
Lemma 4 (pp.49–50); with the unthinned sentence of p.28 the claim is false. Large means `q_i ≥ c/θ`. -/
theorem solution :
    ∃ ϕ ρ c : ℝ, 0 < ϕ ∧ ϕ < 1 ∧ 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ c < 1 ∧
      ∀ (m : ℕ) (G : ItemArrivalInstance (Fin m)) (x : Fin m → ℝ),
        G.IsLPOptimal x → 0.027 * G.OPT ≤ G.ALG ϕ ρ c x := by
          refine ⟨8/25, 49/100, 13/20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          intro m G x hx
          classical
          have ar1 : ∀ nn t : ℝ, 0 < t → nn * t ≤ 1 - t →
              (49/198) * ((nn + 1) * t) ≤ (49/100) * t * (1 - (49/198) * (nn * t)) + (1 - (49/100) * t) * ((49/198) * (nn * t)) := by
            intro nn t ht hnt
            nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hnt)]
          have ar2 : ∀ q u nn t : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ u → u ≤ 1 → 1 - u ≤ nn * q →
              1 - (1 - q) * u ≤ (nn + 1) * q → 0 ≤ nn → 0 < t → nn * t ≤ 1 - t →
              (2450/24651 : ℝ) * ((nn + 1) * t) * (1 - (1 - q) * u) ≤
                q * ((49/100) * t * (1 - (49/198) * (nn * t)) + (1 - (49/100) * t) * ((49/198) * (nn * t)))
                + (1 - q) * ((1 - (49/100) * t) * ((2450/24651 : ℝ) * (nn * t) * (1 - u))) := by
            intro q u nn t hq0 hq1 hu0 hu1 hb1 hb2 hn ht hnt
            have hnt' : nn * t ≤ 1 := by linarith
            have e1 : q * ((49/100) * t * (1 - (49/198) * (nn * t)) + (1 - (49/100) * t) * ((49/198) * (nn * t)))
                ≥ q * ((49/198) * ((nn + 1) * t)) := mul_le_mul_of_nonneg_left (ar1 nn t ht hnt) hq0
            have e3 : (nn * t) * ((1 - q) * (1 - u)) ≤ nn * q := by
              have : (1 - q) * (1 - u) ≤ 1 - u := by nlinarith
              have h0 : 0 ≤ (1 - q) * (1 - u) := mul_nonneg (by linarith) (by linarith)
              calc (nn * t) * ((1 - q) * (1 - u)) ≤ 1 * ((1 - q) * (1 - u)) := mul_le_mul_of_nonneg_right hnt' h0
                _ ≤ nn * q := by linarith
            have e4 : 1 - (1 - q) * u + nn * q + (49/100) * (nn * t) * ((1 - q) * (1 - u))
                ≤ q * ((249/100) * (nn + 1)) := by linarith
            have e5 : (2450/24651 : ℝ) * t * (1 - (1 - q) * u + nn * q + (49/100) * (nn * t) * ((1 - q) * (1 - u)))
                ≤ (2450/24651 : ℝ) * t * (q * ((249/100) * (nn + 1))) :=
              mul_le_mul_of_nonneg_left e4 (by positivity)
            linarith
          have ar3 : ∀ p y : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ y → y ≤ 1 → (1 - p) * y ≤ 1 := by
            intro p y h1 h2 h3 h4; nlinarith
          have hBon : ∀ (q : ℝ) (n : ℕ), 0 ≤ q → q ≤ 1 → (1 - q) ^ n ≤ 1 - n * q + (n * q) ^ 2 / 2 := by
            intro q n hq0 hq1
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ]
              have h1 : 0 ≤ 1 - q := by linarith
              have := mul_le_mul_of_nonneg_right ih h1
              push_cast
              have h2 : 0 ≤ (n:ℝ) ^ 2 * q ^ 3 := by positivity
              nlinarith
          have hK : ∀ (S K : Finset (Fin m)) (a : Fin m → ℝ), K ⊆ S →
              ∑ T ∈ S.powerset, ((∏ i ∈ T, a i) * ∏ i ∈ S \ T, (1 - a i)) * (if K ⊆ T then 1 else 0)
                = ∏ i ∈ K, a i := by
            intro S K a hKS
            have h1 := Finset.prod_add a (fun j => if j ∈ K then 0 else 1 - a j) S
            have h2 : ∏ i ∈ S, (a i + (fun j => if j ∈ K then (0:ℝ) else 1 - a j) i) = ∏ i ∈ K, a i := by
              rw [← Finset.prod_sdiff hKS]
              have : ∏ i ∈ S \ K, (a i + (if i ∈ K then (0:ℝ) else 1 - a i)) = 1 := by
                apply Finset.prod_eq_one
                intro i hi
                rw [Finset.mem_sdiff] at hi
                simp [hi.2]
              simp only at this ⊢
              rw [this, one_mul]
              apply Finset.prod_congr rfl
              intro i hi; simp [hi]
            rw [h2] at h1
            rw [h1]
            apply Finset.sum_congr rfl
            intro T hT
            split_ifs with hKT
            · rw [mul_one]; congr 1
              apply Finset.prod_congr rfl
              intro i hi
              rw [Finset.mem_sdiff] at hi
              have : i ∉ K := fun h => hi.2 (hKT h)
              simp [this]
            · rw [mul_zero]
              obtain ⟨j, hjK, hjT⟩ := Finset.not_subset.mp hKT
              have : ∏ i ∈ S \ T, (if i ∈ K then (0:ℝ) else 1 - a i) = 0 := by
                apply Finset.prod_eq_zero (i := j)
                · exact Finset.mem_sdiff.mpr ⟨hKS hjK, hjT⟩
                · simp [hjK]
              rw [this, mul_zero]
          have hP0 : ∀ R N, 0 ≤ G.arrivalProb R N := by
            intro R N
            unfold ItemArrivalInstance.arrivalProb
            apply mul_nonneg
            · exact Finset.prod_nonneg (fun i _ => G.q_nonneg i)
            · exact Finset.prod_nonneg (fun i _ => by linarith [G.q_le_one i])
          have hP1 : ∀ R, ∑ N ∈ R.powerset, G.arrivalProb R N = 1 := by
            intro R
            have := hK R ∅ G.q (Finset.empty_subset _)
            simpa [ItemArrivalInstance.arrivalProb] using this
          have hPm : ∀ R i, i ∈ R → ∑ N ∈ R.powerset, G.arrivalProb R N * (if i ∈ N then 1 else 0) = G.q i := by
            intro R i hi
            have := hK R {i} G.q (Finset.singleton_subset_iff.mpr hi)
            simpa [ItemArrivalInstance.arrivalProb, Finset.singleton_subset_iff] using this
          -- expectation of an affine function of indicator
          have hEi : ∀ R i, i ∈ R → ∀ u v : ℝ,
              ∑ N ∈ R.powerset, G.arrivalProb R N * (if i ∈ N then u else v) = G.q i * u + (1 - G.q i) * v := by
            intro R i hi u v
            have : ∀ N ∈ R.powerset, G.arrivalProb R N * (if i ∈ N then u else v)
                = v * G.arrivalProb R N + (u - v) * (G.arrivalProb R N * (if i ∈ N then 1 else 0)) := by
              intro N _; split_ifs <;> ring
            rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1, hPm R i hi]
            ring
          have hswap : ∀ (R : Finset (Fin m)) (F : Finset (Fin m) → Fin m → ℝ) (h : Fin m → ℝ),
              ∑ j, h j * (∑ N ∈ R.powerset, G.arrivalProb R N * F N j)
                = ∑ N ∈ R.powerset, G.arrivalProb R N * ∑ j, h j * F N j := by
            intro R F h
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro N _; apply Finset.sum_congr rfl; intro j _; ring
          have hfold : ∀ (s : Finset (Fin m)) (b : ℝ) (f : Fin m → ℝ),
              s.fold max b f ≤ b ∨ ∃ i ∈ s, s.fold max b f ≤ f i := by
            intro s b f
            exact (Finset.le_fold_max (s.fold max b f)).mp le_rfl
          have hOPT : ∀ n : ℕ, ∀ R B : Finset (Fin m), Disjoint R B → ∃ y : Fin m → ℝ,
              (∀ j, 0 ≤ y j) ∧ ∑ j, y j * G.p j ≤ 1 ∧ ∑ j, y j ≤ n ∧
              (∀ j ∈ R, y j ≤ 1 - (1 - G.q j) ^ n) ∧ (∀ j ∈ B, y j ≤ 1) ∧
              (∀ j, j ∉ R → j ∉ B → y j = 0) ∧ G.optFrom n R B ≤ ∑ j, G.w j * y j * G.p j := by
            intro n
            induction n with
            | zero =>
              intro R B _
              refine ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp, by simp, by simp, by simp, ?_⟩
              simp [ItemArrivalInstance.optFrom]
            | succ n ih =>
              intro R B hRB
              have hz : ∀ N, N ⊆ R → ∃ z : Fin m → ℝ,
                  (∀ j, 0 ≤ z j) ∧ ∑ j, z j * G.p j ≤ 1 ∧ ∑ j, z j ≤ (n:ℝ) + 1 ∧
                  (∀ j ∈ B ∪ N, z j ≤ 1) ∧ (∀ j ∈ R \ N, z j ≤ 1 - (1 - G.q j) ^ n) ∧
                  (∀ j, j ∉ R → j ∉ B → z j = 0) ∧
                  (B ∪ N).fold max (G.optFrom n (R \ N) (B ∪ N))
                    (fun i => G.p i * G.w i + (1 - G.p i) * G.optFrom n (R \ N) ((B ∪ N).erase i))
                    ≤ ∑ j, G.w j * z j * G.p j := by
                intro N hN
                have hdis : Disjoint (R \ N) (B ∪ N) := by
                  rw [Finset.disjoint_union_right]
                  exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hRB, Finset.sdiff_disjoint⟩
                rcases hfold (B ∪ N) (G.optFrom n (R \ N) (B ∪ N))
                    (fun i => G.p i * G.w i + (1 - G.p i) * G.optFrom n (R \ N) ((B ∪ N).erase i)) with h | ⟨i, hi, h⟩
                · obtain ⟨y, hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩ := ih (R \ N) (B ∪ N) hdis
                  refine ⟨y, hy0, hy1, by linarith, hy4, hy3, ?_, le_trans h hy6⟩
                  intro j hjR hjB
                  apply hy5
                  · intro h'; exact hjR (Finset.mem_sdiff.mp h').1
                  · intro h'; rcases Finset.mem_union.mp h' with h'' | h''
                    · exact hjB h''
                    · exact hjR (hN h'')
                · have hdis' : Disjoint (R \ N) ((B ∪ N).erase i) :=
                    Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis
                  obtain ⟨y, hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩ := ih (R \ N) ((B ∪ N).erase i) hdis'
                  have hyi : y i = 0 := by
                    apply hy5
                    · intro h'; exact Finset.disjoint_left.mp hdis h' hi
                    · simp
                  have hp0 := G.p_nonneg i
                  have hp1 := G.p_le_one i
                  refine ⟨fun j => (if j = i then 1 else 0) + (1 - G.p i) * y j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro j
                    have := hy0 j
                    have : 0 ≤ (1 - G.p i) * y j := mul_nonneg (by linarith) this
                    dsimp only
                    split_ifs <;> linarith
                  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
                      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
                    nlinarith
                  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
                    have : 0 ≤ ∑ j, y j := Finset.sum_nonneg (fun j _ => hy0 j)
                    nlinarith
                  · intro j hj
                    by_cases hji : j = i
                    · subst hji; simp [hyi]
                    · have := hy4 j (Finset.mem_erase.mpr ⟨hji, hj⟩)
                      simp only [hji, if_false, zero_add]
                      nlinarith [hy0 j]
                  · intro j hj
                    have hji : j ≠ i := by
                      rintro rfl; exact Finset.disjoint_left.mp hdis hj hi
                    have := hy3 j hj
                    simp only [hji, if_false, zero_add]
                    nlinarith [hy0 j]
                  · intro j hjR hjB
                    have hji : j ≠ i := by
                      rintro rfl
                      rcases Finset.mem_union.mp hi with h'' | h''
                      · exact hjB h''
                      · exact hjR (hN h'')
                    have : y j = 0 := by
                      apply hy5
                      · intro h'; exact hjR (Finset.mem_sdiff.mp h').1
                      · intro h'
                        rcases Finset.mem_union.mp (Finset.mem_erase.mp h').2 with h'' | h''
                        · exact hjB h''
                        · exact hjR (hN h'')
                    simp [hji, this]
                  · refine le_trans h ?_
                    simp only
                    have : ∑ j, G.w j * ((if j = i then 1 else 0) + (1 - G.p i) * y j) * G.p j
                        = G.w i * G.p i + (1 - G.p i) * ∑ j, G.w j * y j * G.p j := by
                      simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
                        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
                      congr 1
                      apply Finset.sum_congr rfl; intro j _; ring
                    rw [this]
                    nlinarith
              choose! Z hZ using hz
              refine ⟨fun j => ∑ N ∈ R.powerset, G.arrivalProb R N * Z N j, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j
                exact Finset.sum_nonneg (fun N hN => mul_nonneg (hP0 R N) ((hZ N (Finset.mem_powerset.mp hN)).1 j))
              · have := hswap R Z G.p
                simp only at this ⊢
                rw [show ∑ j, (∑ N ∈ R.powerset, G.arrivalProb R N * Z N j) * G.p j
                    = ∑ j, G.p j * (∑ N ∈ R.powerset, G.arrivalProb R N * Z N j) from
                    Finset.sum_congr rfl (fun j _ => mul_comm _ _), this]
                calc _ ≤ ∑ N ∈ R.powerset, G.arrivalProb R N * 1 := by
                      apply Finset.sum_le_sum; intro N hN
                      apply mul_le_mul_of_nonneg_left _ (hP0 R N)
                      have := (hZ N (Finset.mem_powerset.mp hN)).2.1
                      rw [show ∑ j, G.p j * Z N j = ∑ j, Z N j * G.p j from
                        Finset.sum_congr rfl (fun j _ => mul_comm _ _)]
                      exact this
                  _ = 1 := by simp [hP1]
              · have := hswap R Z (fun _ => 1)
                simp only [one_mul] at this ⊢
                rw [this]
                calc _ ≤ ∑ N ∈ R.powerset, G.arrivalProb R N * ((n:ℝ) + 1) := by
                      apply Finset.sum_le_sum; intro N hN
                      exact mul_le_mul_of_nonneg_left (hZ N (Finset.mem_powerset.mp hN)).2.2.1 (hP0 R N)
                  _ = (n:ℝ) + 1 := by rw [← Finset.sum_mul, hP1, one_mul]
                  _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
              · intro j hj
                calc ∑ N ∈ R.powerset, G.arrivalProb R N * Z N j
                    ≤ ∑ N ∈ R.powerset, G.arrivalProb R N * (if j ∈ N then 1 else 1 - (1 - G.q j) ^ n) := by
                      apply Finset.sum_le_sum; intro N hN
                      apply mul_le_mul_of_nonneg_left _ (hP0 R N)
                      have hN' := Finset.mem_powerset.mp hN
                      split_ifs with hjN
                      · exact (hZ N hN').2.2.2.1 j (Finset.mem_union_right _ hjN)
                      · exact (hZ N hN').2.2.2.2.1 j (Finset.mem_sdiff.mpr ⟨hj, hjN⟩)
                  _ = 1 - (1 - G.q j) ^ (n + 1) := by rw [hEi R j hj]; ring
              · intro j hj
                calc ∑ N ∈ R.powerset, G.arrivalProb R N * Z N j
                    ≤ ∑ N ∈ R.powerset, G.arrivalProb R N * 1 := by
                      apply Finset.sum_le_sum; intro N hN
                      exact mul_le_mul_of_nonneg_left
                        ((hZ N (Finset.mem_powerset.mp hN)).2.2.2.1 j (Finset.mem_union_left _ hj)) (hP0 R N)
                  _ = 1 := by simp [hP1]
              · intro j hjR hjB
                apply Finset.sum_eq_zero; intro N hN
                rw [(hZ N (Finset.mem_powerset.mp hN)).2.2.2.2.2.1 j hjR hjB, mul_zero]
              · rw [ItemArrivalInstance.optFrom]
                have := hswap R Z (fun j => G.w j * G.p j)
                rw [show ∑ j, G.w j * (∑ N ∈ R.powerset, G.arrivalProb R N * Z N j) * G.p j
                    = ∑ j, (G.w j * G.p j) * (∑ N ∈ R.powerset, G.arrivalProb R N * Z N j) from
                    Finset.sum_congr rfl (fun j _ => by ring), this]
                apply Finset.sum_le_sum; intro N hN
                apply mul_le_mul_of_nonneg_left _ (hP0 R N)
                refine le_trans (hZ N (Finset.mem_powerset.mp hN)).2.2.2.2.2.2 (le_of_eq ?_)
                apply Finset.sum_congr rfl; intro j _; ring
          have hsplit : ∀ (R N : Finset (Fin m)) (F H : Fin m → ℝ), N ⊆ R →
              ∑ i ∈ N, F i + ∑ i ∈ R \ N, H i = ∑ i ∈ R, (if i ∈ N then F i else H i) := by
            intro R N F H hN
            rw [Finset.sum_ite]
            have e1 : R.filter (fun i => i ∈ N) = N := by
              ext i; simp only [Finset.mem_filter]; constructor
              · exact fun h => h.2
              · exact fun h => ⟨hN h, h⟩
            have e2 : R.filter (fun i => i ∉ N) = R \ N := by
              ext i; simp [Finset.mem_sdiff]
            rw [e1, e2]
          have hEsum : ∀ (R : Finset (Fin m)) (g h : Fin m → ℝ),
              ∑ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ R, (if i ∈ N then g i else h i)
                = ∑ i ∈ R, (G.q i * g i + (1 - G.q i) * h i) := by
            intro R g h
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i hi; exact hEi R i hi _ _
          have hx0 : ∀ i, 0 ≤ x i := hx.1.nonneg
          have hZ : ∀ i, x i ≤ 1 - (1 - G.q i) ^ G.patience := hx.1.le_arrived
          have hx1 : ∀ i, x i ≤ 1 := by
            intro i; have := hZ i
            have : 0 ≤ (1 - G.q i) ^ G.patience := pow_nonneg (by linarith [G.q_le_one i]) _
            linarith
          have hxp : ∑ i, x i * G.p i ≤ 1 := hx.1.sale_le_one
          have hxs : ∑ i, x i ≤ (G.patience : ℝ) := hx.1.offers_le_patience
          have hwxp : ∀ i, 0 ≤ G.w i * x i * G.p i := fun i =>
            mul_nonneg (mul_nonneg (G.w_nonneg i) (hx0 i)) (G.p_nonneg i)
          have hpow1 : ∀ i (n : ℕ), (1 - G.q i) ^ n ≤ 1 := fun i n =>
            pow_le_one₀ (sub_nonneg.mpr (G.q_le_one i)) (sub_le_self _ (G.q_nonneg i))
          have hpow0 : ∀ i (n : ℕ), 0 ≤ (1 - G.q i) ^ n := fun i n =>
            pow_nonneg (sub_nonneg.mpr (G.q_le_one i)) _
          have hbern : ∀ i (n : ℕ), 1 - (1 - G.q i) ^ n ≤ n * G.q i := by
            intro i n
            have := one_add_mul_le_pow (a := -G.q i) (by linarith [G.q_le_one i]) n
            have e : 1 + (n:ℝ) * -G.q i = 1 - n * G.q i := by ring
            rw [e, ← sub_eq_add_neg] at this
            linarith
          have hθ1 : (1:ℝ) ≤ G.patience := by exact_mod_cast G.one_le_patience
          -- large potential
          set t : ℝ := ((G.patience : ℕ) : ℝ)⁻¹ with ht_def
          have ht0 : 0 < t := inv_pos.mpr (lt_of_lt_of_le one_pos hθ1)
          have hTt : (G.patience : ℝ) * t = 1 := by rw [ht_def]; field_simp
          have hrule : ∀ N B i, G.largeRule (49/100) x N B i = (49/100) * t * x i := by
            intro N B i; simp only [ItemArrivalInstance.largeRule, ht_def]; ring
          let ΦL : ℕ → Finset (Fin m) → Finset (Fin m) → ℝ := fun n R B =>
            ∑ i ∈ B, G.w i * x i * G.p i * ((49/198) * (n * t)) +
              ∑ i ∈ R, G.w i * x i * G.p i * ((2450/24651) * (n * t) * (1 - (1 - G.q i) ^ n))
          have hΦL0 : ∀ n R B, 0 ≤ ΦL n R B := by
            intro n R B
            apply add_nonneg
            · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hwxp i) (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) ht0.le)))
            · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hwxp i)
                (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) ht0.le)) (sub_nonneg.mpr (hpow1 i n))))
          have hLind : ∀ n : ℕ, n ≤ G.patience → ∀ R B : Finset (Fin m), Disjoint R B →
              ΦL n R B ≤ G.ruleFrom (G.largeRule (49/100) x) n R B := by
            intro n
            induction n with
            | zero =>
              intro _ R B _
              simp [ΦL, ItemArrivalInstance.ruleFrom]
            | succ n ih =>
              intro hn R B hRB
              have hnt : (n:ℝ) * t ≤ 1 - t := by
                have : ((n:ℝ) + 1) ≤ G.patience := by exact_mod_cast hn
                have := mul_le_mul_of_nonneg_right this ht0.le
                rw [hTt] at this; linarith
              set δ : ℝ := (49/100) * t with hδ
              set An : ℝ := (49/198) * (n * t) with hAn
              set A' : ℝ := δ * (1 - An) + (1 - δ) * An with hA'
              let Cn : Fin m → ℝ := fun i => (2450/24651) * (n * t) * (1 - (1 - G.q i) ^ n)
              have hAn0 : 0 ≤ An := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) ht0.le)
              have hAn1 : An ≤ 1 := by rw [hAn]; linarith
              have hδ1 : δ ≤ 1 := by
                have : t ≤ 1 := by
                  have := mul_le_mul_of_nonneg_right hθ1 ht0.le; rw [hTt] at this; linarith
                rw [hδ]; linarith
              have hδ0 : 0 ≤ δ := mul_nonneg (by norm_num) ht0.le
              -- per N lower bound
              have hstep : ∀ N, N ⊆ R →
                  ∑ i ∈ B, G.w i * x i * G.p i * A' +
                    ∑ i ∈ R, (if i ∈ N then G.w i * x i * G.p i * A' else (1 - δ) * (G.w i * x i * G.p i * Cn i))
                  ≤ ∑ i ∈ B ∪ N, G.largeRule (49/100) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * G.ruleFrom (G.largeRule (49/100) x) n (R \ N) ((B ∪ N).erase i)) +
                    (1 - ∑ i ∈ B ∪ N, G.largeRule (49/100) x N (B ∪ N) i) *
                      G.ruleFrom (G.largeRule (49/100) x) n (R \ N) (B ∪ N) := by
                intro N hN
                have hBN : Disjoint B N := Finset.disjoint_of_subset_right hN hRB.symm
                have hdis : Disjoint (R \ N) (B ∪ N) := by
                  rw [Finset.disjoint_union_right]
                  exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hRB, Finset.sdiff_disjoint⟩
                set s := B ∪ N with hs
                set Φs := ΦL n (R \ N) s with hΦs
                have hV := ih (by omega) (R \ N) s hdis
                have hVe : ∀ i ∈ s, Φs - G.w i * x i * G.p i * An ≤
                    G.ruleFrom (G.largeRule (49/100) x) n (R \ N) (s.erase i) := by
                  intro i hi
                  have := ih (by omega) (R \ N) (s.erase i)
                    (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis)
                  refine le_trans (le_of_eq ?_) this
                  simp only [hΦs, ΦL]
                  rw [← Finset.add_sum_erase s _ hi]
                  ring
                simp only [hrule]
                have hsr : ∑ i ∈ s, δ * x i ≤ 1 := by
                  rw [← Finset.mul_sum]
                  have : ∑ i ∈ s, x i ≤ G.patience :=
                    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                      (fun i _ _ => hx0 i)) hxs
                  have := mul_le_mul_of_nonneg_left this hδ0
                  have e : δ * (G.patience : ℝ) = 49/100 := by rw [hδ]; linear_combination (49/100) * hTt
                  linarith
                have hsrp : ∑ i ∈ s, δ * x i * G.p i ≤ δ := by
                  have : ∑ i ∈ s, x i * G.p i ≤ 1 :=
                    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                      (fun i _ _ => mul_nonneg (hx0 i) (G.p_nonneg i))) hxp
                  have e : ∑ i ∈ s, δ * x i * G.p i = δ * ∑ i ∈ s, x i * G.p i := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                  rw [e]; exact mul_le_of_le_one_right hδ0 this
                have hΦs0 : 0 ≤ Φs := hΦL0 _ _ _
                have eT : ∑ i ∈ B, G.w i * x i * G.p i * A' +
                    ∑ i ∈ R, (if i ∈ N then G.w i * x i * G.p i * A' else (1 - δ) * (G.w i * x i * G.p i * Cn i))
                    = ∑ i ∈ s, δ * (G.w i * x i * G.p i) * (1 - An) + (1 - δ) * Φs := by
                  rw [← hsplit R N _ _ hN, ← add_assoc, ← Finset.sum_union hBN]
                  have e1 : ∑ i ∈ s, G.w i * x i * G.p i * A' = ∑ i ∈ s, δ * (G.w i * x i * G.p i) * (1 - An)
                      + (1 - δ) * ∑ i ∈ s, G.w i * x i * G.p i * An := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro i _; rw [hA']; ring
                  have e2 : ∑ i ∈ R \ N, (1 - δ) * (G.w i * x i * G.p i * Cn i)
                      = (1 - δ) * ∑ i ∈ R \ N, G.w i * x i * G.p i * Cn i := by rw [Finset.mul_sum]
                  rw [e1, e2, hΦs]
                  simp only [ΦL, Cn]
                  ring
                have e3 : ∑ i ∈ s, δ * x i * (G.p i * G.w i + (1 - G.p i) * (Φs - G.w i * x i * G.p i * An))
                    = ∑ i ∈ s, (δ * x i * G.p i * G.w i - δ * x i * (1 - G.p i) * (G.w i * x i * G.p i * An))
                      + (∑ i ∈ s, δ * x i - ∑ i ∈ s, δ * x i * G.p i) * Φs := by
                  rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro i _; ring
                rw [eT]
                calc _ ≤ ∑ i ∈ s, (δ * x i * G.p i * G.w i - δ * x i * (1 - G.p i) * (G.w i * x i * G.p i * An))
                          + (1 - ∑ i ∈ s, δ * x i * G.p i) * Φs := by
                        apply add_le_add
                        · apply Finset.sum_le_sum; intro i _
                          have h1 : 0 ≤ (1 - G.p i) * x i := mul_nonneg (by linarith [G.p_le_one i]) (hx0 i)
                          have h2 : (1 - G.p i) * x i ≤ 1 := ar3 _ _ (G.p_nonneg i) (G.p_le_one i) (hx0 i) (hx1 i)
                          have h3 := mul_nonneg (mul_nonneg (mul_nonneg (hwxp i) hAn0) hδ0) (sub_nonneg.mpr h2)
                          have e : δ * x i * G.p i * G.w i - δ * x i * (1 - G.p i) * (G.w i * x i * G.p i * An)
                              - δ * (G.w i * x i * G.p i) * (1 - An)
                              = G.w i * x i * G.p i * An * δ * (1 - (1 - G.p i) * x i) := by ring
                          linarith
                        · exact mul_le_mul_of_nonneg_right (by linarith) hΦs0
                  _ = ∑ i ∈ s, δ * x i * (G.p i * G.w i + (1 - G.p i) * (Φs - G.w i * x i * G.p i * An))
                        + (1 - ∑ i ∈ s, δ * x i) * Φs := by rw [e3]; ring
                  _ ≤ _ := by
                        apply add_le_add
                        · apply Finset.sum_le_sum; intro i hi
                          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδ0 (hx0 i))
                          have h1p : 0 ≤ 1 - G.p i := by linarith [G.p_le_one i]
                          linarith [mul_le_mul_of_nonneg_left (hVe i hi) h1p]
                        · exact mul_le_mul_of_nonneg_left hV (by linarith)
              rw [ItemArrivalInstance.ruleFrom]
              calc ΦL (n+1) R B ≤ ∑ i ∈ B, G.w i * x i * G.p i * A' +
                    ∑ i ∈ R, (G.q i * (G.w i * x i * G.p i * A') + (1 - G.q i) * ((1 - δ) * (G.w i * x i * G.p i * Cn i))) := by
                    simp only [ΦL]
                    apply add_le_add
                    · apply Finset.sum_le_sum; intro i _
                      apply mul_le_mul_of_nonneg_left _ (hwxp i)
                      push_cast
                      rw [hA', hAn, hδ]
                      exact ar1 _ _ ht0 hnt
                    · apply Finset.sum_le_sum; intro i _
                      have hq0 := G.q_nonneg i
                      have hq1 := G.q_le_one i
                      have hb2 := hbern i (n+1)
                      rw [pow_succ, mul_comm ((1 - G.q i) ^ n) (1 - G.q i)] at hb2
                      push_cast at hb2
                      have key := ar2 (G.q i) ((1 - G.q i) ^ n) n t hq0 hq1 (hpow0 i n) (hpow1 i n) (hbern i n)
                        hb2 (Nat.cast_nonneg n) ht0 hnt
                      have := mul_le_mul_of_nonneg_left key (hwxp i)
                      simp only [Cn, hA', hAn, hδ]
                      push_cast
                      rw [pow_succ, mul_comm ((1 - G.q i) ^ n) (1 - G.q i)]
                      linarith
                _ = ∑ N ∈ R.powerset, G.arrivalProb R N * (∑ i ∈ B, G.w i * x i * G.p i * A' +
                    ∑ i ∈ R, (if i ∈ N then G.w i * x i * G.p i * A' else (1 - δ) * (G.w i * x i * G.p i * Cn i))) := by
                    have eS : ∀ N ∈ R.powerset, G.arrivalProb R N * (∑ i ∈ B, G.w i * x i * G.p i * A' +
                        ∑ i ∈ R, (if i ∈ N then G.w i * x i * G.p i * A' else (1 - δ) * (G.w i * x i * G.p i * Cn i)))
                        = (∑ i ∈ B, G.w i * x i * G.p i * A') * G.arrivalProb R N + G.arrivalProb R N *
                        ∑ i ∈ R, (if i ∈ N then G.w i * x i * G.p i * A' else (1 - δ) * (G.w i * x i * G.p i * Cn i)) := by
                      intro N _; ring
                    rw [Finset.sum_congr rfl eS, Finset.sum_add_distrib (s := R.powerset), ← Finset.mul_sum, hP1, mul_one, hEsum]
                _ ≤ _ := by
                    apply Finset.sum_le_sum; intro N hN
                    exact mul_le_mul_of_nonneg_left (hstep N (Finset.mem_powerset.mp hN)) (hP0 R N)
          -- small potential
          set L := G.largeItems (13/20) with hL
          have hmemL : ∀ i, i ∈ L ↔ (13/20) / (G.patience : ℝ) ≤ G.q i := by
            intro i; simp [hL, ItemArrivalInstance.largeItems]
          set Zf : Fin m → ℝ := fun i => 1 - (1 - G.q i) ^ G.patience with hZf
          have hZ0 : ∀ i, 0 ≤ Zf i := fun i => le_trans (hx0 i) (hZ i)
          set wp : Fin m → ℝ := fun i => G.wantProb x i with hwp
          have hwp0 : ∀ i, 0 ≤ wp i := fun i => div_nonneg (hx0 i) (hZ0 i)
          have hwp1 : ∀ i, wp i ≤ 1 := fun i => div_le_one_of_le₀ (hZ i) (hZ0 i)
          have hwpZ : ∀ i, wp i * Zf i = x i := by
            intro i
            by_cases h : Zf i = 0
            · have : x i = 0 := le_antisymm (h ▸ hZ i) (hx0 i)
              simp [h, this]
            · simp only [hwp, ItemArrivalInstance.wantProb]
              exact div_mul_cancel₀ _ h
          set ws : Fin m → ℝ := fun i => if i ∈ L then 0 else wp i with hws
          have hws0 : ∀ i, 0 ≤ ws i := by intro i; simp only [hws]; split_ifs; exact le_rfl; exact hwp0 i
          have hws1 : ∀ i, ws i ≤ 1 := by intro i; simp only [hws]; split_ifs; norm_num; exact hwp1 i
          have hsmallq : ∀ i, G.q i * ws i ≤ (40/27) * x i * t := by
            intro i
            have hxt : 0 ≤ (40/27) * x i * t := mul_nonneg (mul_nonneg (by norm_num) (hx0 i)) ht0.le
            simp only [hws]
            split_ifs with hi
            · rw [mul_zero]; exact hxt
            · have hq : G.q i * G.patience < 13/20 := by
                rw [hmemL] at hi; push_neg at hi
                rwa [lt_div_iff₀ (lt_of_lt_of_le one_pos hθ1)] at hi
              have hq0 := G.q_nonneg i
              have hb := hBon (G.q i) G.patience hq0 (G.q_le_one i)
              have hZlow : (27/40) * (G.q i * G.patience) ≤ Zf i := by
                simp only [hZf]
                have h0 : 0 ≤ G.q i * G.patience := mul_nonneg hq0 (Nat.cast_nonneg _)
                have : (G.q i * G.patience) * (G.q i * G.patience) ≤ (13/20) * (G.q i * G.patience) :=
                  mul_le_mul_of_nonneg_right hq.le h0
                have e : ((G.patience : ℝ) * G.q i) ^ 2 = (G.q i * G.patience) * (G.q i * G.patience) := by ring
                rw [e] at hb
                have e2 : (G.patience : ℝ) * G.q i = G.q i * G.patience := mul_comm _ _
                rw [e2] at hb
                linarith
              by_cases hz : Zf i = 0
              · have : x i = 0 := le_antisymm (hz ▸ hZ i) (hx0 i)
                simp only [hwp, ItemArrivalInstance.wantProb]
                rw [this]; simp
              · have hzp : 0 < Zf i := lt_of_le_of_ne (hZ0 i) (Ne.symm hz)
                simp only [hwp, ItemArrivalInstance.wantProb]
                rw [← mul_div_assoc, div_le_iff₀ hzp]
                have hqT : G.q i = G.q i * G.patience * t := by rw [mul_assoc, hTt, mul_one]
                have := mul_le_mul_of_nonneg_left hZlow (mul_nonneg (hx0 i) ht0.le)
                have e : x i * t * ((27/40) * (G.q i * G.patience)) = (27/40) * (x i * (G.q i * G.patience * t)) := by ring
                rw [e, ← hqT] at this
                have e3 : (40/27) * x i * t * Zf i = (40/27) * (x i * t * Zf i) := by ring
                have e4 : G.q i * x i = x i * G.q i := mul_comm _ _
                simp only [hZf] at this e3 ⊢
                rw [e3, e4]
                linarith
          have hγ1 : ∀ R : Finset (Fin m), ∑ j ∈ R, G.q j * ws j ≤ 40/27 := by
            intro R
            calc ∑ j ∈ R, G.q j * ws j ≤ ∑ j ∈ R, (40/27) * x j * t := Finset.sum_le_sum (fun j _ => hsmallq j)
              _ ≤ ∑ j, (40/27) * x j * t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun j _ _ => mul_nonneg (mul_nonneg (by norm_num) (hx0 j)) ht0.le)
              _ = (40/27) * t * ∑ j, x j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
              _ ≤ (40/27) * t * G.patience := mul_le_mul_of_nonneg_left hxs (mul_nonneg (by norm_num) ht0.le)
              _ = 40/27 := by rw [mul_assoc, mul_comm t, hTt, mul_one]
          have hγ2 : ∀ R : Finset (Fin m), ∑ j ∈ R, G.q j * ws j * G.p j ≤ (40/27) * t := by
            intro R
            calc ∑ j ∈ R, G.q j * ws j * G.p j ≤ ∑ j ∈ R, (40/27) * t * (x j * G.p j) :=
                  Finset.sum_le_sum (fun j _ => by
                    have := mul_le_mul_of_nonneg_right (hsmallq j) (G.p_nonneg j)
                    have e : (40/27) * x j * t * G.p j = (40/27) * t * (x j * G.p j) := by ring
                    linarith)
              _ ≤ ∑ j, (40/27) * t * (x j * G.p j) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun j _ _ => mul_nonneg (mul_nonneg (by norm_num) ht0.le) (mul_nonneg (hx0 j) (G.p_nonneg j)))
              _ = (40/27) * t * ∑ j, x j * G.p j := by rw [Finset.mul_sum]
              _ ≤ (40/27) * t * 1 := mul_le_mul_of_nonneg_left hxp (mul_nonneg (by norm_num) ht0.le)
              _ = (40/27) * t := mul_one _
          -- W distribution
          have hPW0 : ∀ S W : Finset (Fin m), 0 ≤ (∏ i ∈ W, wp i) * ∏ i ∈ S \ W, (1 - wp i) := fun S W =>
            mul_nonneg (Finset.prod_nonneg (fun i _ => hwp0 i)) (Finset.prod_nonneg (fun i _ => by linarith [hwp1 i]))
          have hW1 : ∀ S : Finset (Fin m), ∑ W ∈ S.powerset, (∏ i ∈ W, wp i) * ∏ i ∈ S \ W, (1 - wp i) = 1 := by
            intro S; have := hK S ∅ wp (Finset.empty_subset _); simpa using this
          have hWm : ∀ (S : Finset (Fin m)) i, i ∈ S → ∑ W ∈ S.powerset,
              ((∏ i ∈ W, wp i) * ∏ i ∈ S \ W, (1 - wp i)) * (if {i} ⊆ W then 1 else 0) = wp i := by
            intro S i hi; have := hK S {i} wp (Finset.singleton_subset_iff.mpr hi); simpa using this
          have hWp : ∀ (S : Finset (Fin m)) i j, i ∈ S → j ∈ S → i ≠ j → ∑ W ∈ S.powerset,
              ((∏ i ∈ W, wp i) * ∏ i ∈ S \ W, (1 - wp i)) * (if {i, j} ⊆ W then 1 else 0) = wp i * wp j := by
            intro S i j hi hj hij
            have := hK S {i, j} wp (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hi, hj⟩)
            rw [this, Finset.prod_pair hij]
          have hsr : ∀ N B' i, G.smallRule (13/20) x N B' i = ∑ W ∈ (N \ L).powerset,
              ((∏ i ∈ W, wp i) * ∏ i ∈ (N \ L) \ W, (1 - wp i)) * (if i ∈ W then 1 / (W.card : ℝ) else 0) := by
            intro N B' i
            simp only [ItemArrivalInstance.smallRule, hL, hwp]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro W _
            split_ifs <;> ring
          have hr0 : ∀ N B' i, 0 ≤ G.smallRule (13/20) x N B' i := by
            intro N B' i; rw [hsr]
            apply Finset.sum_nonneg; intro W _
            apply mul_nonneg (hPW0 _ _)
            split_ifs
            · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
            · exact le_rfl
          have hrz : ∀ N B' i, i ∉ N \ L → G.smallRule (13/20) x N B' i = 0 := by
            intro N B' i hi; rw [hsr]
            apply Finset.sum_eq_zero; intro W hW
            have : i ∉ W := fun h => hi (Finset.mem_powerset.mp hW h)
            simp [this]
          have hrle : ∀ N B' i, G.smallRule (13/20) x N B' i ≤ ws i := by
            intro N B' i
            by_cases hi : i ∈ N \ L
            · have hiL : i ∉ L := (Finset.mem_sdiff.mp hi).2
              have : ws i = wp i := by simp [hws, hiL]
              rw [this, ← hWm (N \ L) i hi, hsr]
              apply Finset.sum_le_sum; intro W _
              apply mul_le_mul_of_nonneg_left _ (hPW0 _ _)
              simp only [Finset.singleton_subset_iff]
              split_ifs with h
              · have : (1:ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, h⟩
                exact div_le_one_of_le₀ this (Nat.cast_nonneg _)
              · exact le_rfl
            · rw [hrz N B' i hi]; exact hws0 i
          have hrsum : ∀ N B' (s : Finset (Fin m)), ∑ i ∈ s, G.smallRule (13/20) x N B' i ≤ 1 := by
            intro N B' s
            simp only [hsr]
            rw [Finset.sum_comm]
            calc _ ≤ ∑ W ∈ (N \ L).powerset, ((∏ i ∈ W, wp i) * ∏ i ∈ (N \ L) \ W, (1 - wp i)) * 1 := by
                  apply Finset.sum_le_sum; intro W _
                  rw [← Finset.mul_sum]
                  apply mul_le_mul_of_nonneg_left _ (hPW0 _ _)
                  rw [Finset.sum_ite_mem]
                  calc ∑ i ∈ s ∩ W, 1 / (W.card : ℝ) ≤ ∑ i ∈ W, 1 / (W.card : ℝ) :=
                        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                          (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
                    _ ≤ 1 := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                        by_cases hW : W.card = 0
                        · simp [hW]
                        · rw [mul_one_div_cancel (by exact_mod_cast hW)]
              _ = 1 := by simp only [mul_one]; exact hW1 _
          have hrlow : ∀ N B' i, i ∈ N → ws i - (1/2) * ∑ j ∈ N.erase i, ws i * ws j ≤ G.smallRule (13/20) x N B' i := by
            intro N B' i hiN
            by_cases hiL : i ∈ L
            · have : ws i = 0 := by simp [hws, hiL]
              simp only [this, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
              exact hr0 N B' i
            · have hi : i ∈ N \ L := Finset.mem_sdiff.mpr ⟨hiN, hiL⟩
              have hwsi : ws i = wp i := by simp [hws, hiL]
              have e1 : ∑ j ∈ N.erase i, ws i * ws j = ∑ j ∈ (N \ L).erase i, wp i * wp j := by
                rw [hwsi, ← Finset.mul_sum, ← Finset.mul_sum]
                congr 1
                simp only [hws]
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]; tauto
              have e2 : ∀ j ∈ (N \ L).erase i, wp i * wp j = ∑ W ∈ (N \ L).powerset,
                  ((∏ i ∈ W, wp i) * ∏ i ∈ (N \ L) \ W, (1 - wp i)) * (if {i, j} ⊆ W then 1 else 0) := by
                intro j hj
                rw [hWp (N \ L) i j hi (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))]
              rw [e1, hwsi, Finset.sum_congr rfl e2, ← hWm (N \ L) i hi, hsr, Finset.sum_comm, Finset.mul_sum,
                ← Finset.sum_sub_distrib]
              apply Finset.sum_le_sum; intro W hW
              rw [← Finset.mul_sum]
              suffices key : (if {i} ⊆ W then (1:ℝ) else 0) - 1/2 * ∑ j ∈ (N \ L).erase i, (if {i, j} ⊆ W then (1:ℝ) else 0)
                  ≤ (if i ∈ W then 1 / (W.card : ℝ) else 0) by
                have h := mul_le_mul_of_nonneg_left key (hPW0 (N \ L) W)
                have e : ((∏ i ∈ W, wp i) * ∏ i ∈ (N \ L) \ W, (1 - wp i)) *
                    ((if {i} ⊆ W then (1:ℝ) else 0) - 1/2 * ∑ j ∈ (N \ L).erase i, (if {i, j} ⊆ W then (1:ℝ) else 0))
                    = ((∏ i ∈ W, wp i) * ∏ i ∈ (N \ L) \ W, (1 - wp i)) * (if {i} ⊆ W then (1:ℝ) else 0)
                      - 1/2 * (((∏ i ∈ W, wp i) * ∏ i ∈ (N \ L) \ W, (1 - wp i)) *
                        ∑ j ∈ (N \ L).erase i, (if {i, j} ⊆ W then (1:ℝ) else 0)) := by ring
                rw [e] at h; exact h
              have hWS := Finset.mem_powerset.mp hW
              by_cases hiW : i ∈ W
              · have ecount : ∑ j ∈ (N \ L).erase i, (if {i, j} ⊆ W then (1:ℝ) else 0) = (W.card : ℝ) - 1 := by
                  rw [Finset.sum_boole]
                  have : ((N \ L).erase i).filter (fun j => {i, j} ⊆ W) = W.erase i := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_erase, Finset.insert_subset_iff,
                      Finset.singleton_subset_iff]
                    constructor
                    · rintro ⟨⟨h1, _⟩, _, h3⟩; exact ⟨h1, h3⟩
                    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hWS h3⟩, hiW, h3⟩
                  rw [this, Finset.card_erase_of_mem hiW]
                  have : 1 ≤ W.card := Finset.card_pos.mpr ⟨i, hiW⟩
                  push_cast [Nat.cast_sub this]; ring
                rw [ecount]
                simp only [Finset.singleton_subset_iff, if_pos hiW]
                have hk : 1 ≤ W.card := Finset.card_pos.mpr ⟨i, hiW⟩
                rcases Nat.eq_or_lt_of_le hk with h | h
                · rw [← h]; norm_num
                · have h2 : (2:ℝ) ≤ W.card := by exact_mod_cast h
                  rw [le_div_iff₀ (by linarith)]
                  nlinarith
              · have : ∀ j ∈ (N \ L).erase i, (if {i, j} ⊆ W then (1:ℝ) else 0) = 0 := by
                  intro j _
                  rw [if_neg]; intro h; exact hiW (h (Finset.mem_insert_self _ _))
                rw [Finset.sum_congr rfl this]
                simp [hiW]
          have hEN : ∀ (R : Finset (Fin m)) (f : Fin m → ℝ),
              ∑ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ N, f i = ∑ i ∈ R, G.q i * f i := by
            intro R f
            have e : ∀ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ N, f i
                = G.arrivalProb R N * ∑ i ∈ R, (if i ∈ N then f i else (fun _ => (0:ℝ)) i) := by
              intro N hN
              have := hsplit R N f (fun _ => 0) (Finset.mem_powerset.mp hN)
              rw [Finset.sum_const_zero, add_zero] at this
              rw [this]
            rw [Finset.sum_congr rfl e, hEsum]
            simp
          have hER : ∀ (R : Finset (Fin m)) (f : Fin m → ℝ),
              ∑ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ R \ N, f i = ∑ i ∈ R, (1 - G.q i) * f i := by
            intro R f
            have e : ∀ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ R \ N, f i
                = G.arrivalProb R N * ∑ i ∈ R, (if i ∈ N then (fun _ => (0:ℝ)) i else f i) := by
              intro N hN
              have := hsplit R N (fun _ => 0) f (Finset.mem_powerset.mp hN)
              rw [Finset.sum_const_zero, zero_add] at this
              rw [this]
            rw [Finset.sum_congr rfl e, hEsum]
            simp
          have hpairN : ∀ (R : Finset (Fin m)) i j, i ∈ R → j ∈ R → i ≠ j →
              ∑ N ∈ R.powerset, G.arrivalProb R N * (if {i, j} ⊆ N then 1 else 0) = G.q i * G.q j := by
            intro R i j hi hj hij
            have := hK R {i, j} G.q (by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hi, hj⟩)
            rw [Finset.prod_pair hij] at this
            rw [← this]; rfl
          have hENN : ∀ (R : Finset (Fin m)) (c : Fin m → Fin m → ℝ),
              ∑ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ N, ∑ j ∈ N.erase i, c i j
                = ∑ i ∈ R, ∑ j ∈ R.erase i, G.q i * G.q j * c i j := by
            intro R c
            have e : ∀ N ∈ R.powerset, G.arrivalProb R N * ∑ i ∈ N, ∑ j ∈ N.erase i, c i j
                = ∑ i ∈ R, ∑ j ∈ R.erase i, c i j * (G.arrivalProb R N * (if {i, j} ⊆ N then 1 else 0)) := by
              intro N hN
              have hN' := Finset.mem_powerset.mp hN
              have e1 : ∀ i ∈ R, ∑ j ∈ R.erase i, c i j * (G.arrivalProb R N * (if {i, j} ⊆ N then 1 else 0))
                  = G.arrivalProb R N * (if i ∈ N then ∑ j ∈ N.erase i, c i j else 0) := by
                intro i _
                by_cases hi : i ∈ N
                · rw [if_pos hi, Finset.mul_sum]
                  rw [← Finset.sum_subset (Finset.erase_subset_erase i hN')]
                  · apply Finset.sum_congr rfl; intro j hj
                    have : {i, j} ⊆ N := by
                      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                      exact ⟨hi, Finset.mem_of_mem_erase hj⟩
                    rw [if_pos this]; ring
                  · intro j _ hj
                    have : ¬ {i, j} ⊆ N := by
                      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                      intro h; exact hj (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ‹_›, h.2⟩)
                    rw [if_neg this]; ring
                · rw [if_neg hi, mul_zero]
                  apply Finset.sum_eq_zero; intro j _
                  have : ¬ {i, j} ⊆ N := by
                    rw [Finset.insert_subset_iff]; intro h; exact hi h.1
                  rw [if_neg this]; ring
              rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hN']
            rw [Finset.sum_congr rfl e, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i hi
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j hj
            rw [← Finset.mul_sum, hpairN R i j hi (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj))]
            ring
          set fS : Fin m → ℝ := fun i => G.w i * G.p i * ws i with hfS
          have hfS0 : ∀ i, 0 ≤ fS i := fun i => mul_nonneg (mul_nonneg (G.w_nonneg i) (G.p_nonneg i)) (hws0 i)
          set gS : ℕ → Fin m → ℝ := fun n i => fS i * ((7/67) * (1 - (1 - G.q i) ^ n)) with hgS
          have hgS0 : ∀ n i, 0 ≤ gS n i := fun n i =>
            mul_nonneg (hfS0 i) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hpow1 i n)))
          have hSind : ∀ n : ℕ, n ≤ G.patience → ∀ R B : Finset (Fin m), Disjoint R B →
              ∑ i ∈ R, gS n i ≤ G.ruleFrom (G.smallRule (13/20) x) n R B := by
            intro n
            induction n with
            | zero =>
              intro _ R B _
              simp [hgS, ItemArrivalInstance.ruleFrom]
            | succ n ih =>
              intro hn R B hRB
              have hnt : (n:ℝ) * t ≤ 1 - t := by
                have : ((n:ℝ) + 1) ≤ G.patience := by exact_mod_cast hn
                have := mul_le_mul_of_nonneg_right this ht0.le
                rw [hTt] at this; linarith
              have hΦn0 : 0 ≤ ∑ i ∈ R, gS n i := Finset.sum_nonneg (fun i _ => hgS0 n i)
              have hstepS : ∀ N, N ⊆ R →
                  ∑ i ∈ N, fS i - (1/2) * ∑ i ∈ N, ∑ j ∈ N.erase i, fS i * ws j + ∑ i ∈ R \ N, gS n i
                    - (∑ i ∈ N, ws i * G.p i) * ∑ i ∈ R, gS n i
                  ≤ ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * G.ruleFrom (G.smallRule (13/20) x) n (R \ N) ((B ∪ N).erase i)) +
                    (1 - ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i) *
                      G.ruleFrom (G.smallRule (13/20) x) n (R \ N) (B ∪ N) := by
                intro N hN
                have hdis : Disjoint (R \ N) (B ∪ N) := by
                  rw [Finset.disjoint_union_right]
                  exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hRB, Finset.sdiff_disjoint⟩
                have hV1 := ih (by omega) (R \ N) (B ∪ N) hdis
                have hV2 : ∀ i ∈ B ∪ N, ∑ i ∈ R \ N, gS n i ≤
                    G.ruleFrom (G.smallRule (13/20) x) n (R \ N) ((B ∪ N).erase i) := fun i _ =>
                  ih (by omega) (R \ N) _ (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis)
                have hrs := hrsum N (B ∪ N) (B ∪ N)
                have hΦ'0 : 0 ≤ ∑ i ∈ R \ N, gS n i := Finset.sum_nonneg (fun i _ => hgS0 n i)
                have hΦ'le : ∑ i ∈ R \ N, gS n i ≤ ∑ i ∈ R, gS n i :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hgS0 n i)
                have step1 : ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * ∑ i ∈ R \ N, gS n i) +
                    (1 - ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i) * ∑ i ∈ R \ N, gS n i
                    ≤ ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * G.ruleFrom (G.smallRule (13/20) x) n (R \ N) ((B ∪ N).erase i)) +
                    (1 - ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i) *
                      G.ruleFrom (G.smallRule (13/20) x) n (R \ N) (B ∪ N) := by
                  apply add_le_add
                  · apply Finset.sum_le_sum; intro i hi
                    apply mul_le_mul_of_nonneg_left _ (hr0 _ _ _)
                    have h1p : 0 ≤ 1 - G.p i := by linarith [G.p_le_one i]
                    linarith [mul_le_mul_of_nonneg_left (hV2 i hi) h1p]
                  · exact mul_le_mul_of_nonneg_left hV1 (by linarith)
                have eq1 : ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * ∑ i ∈ R \ N, gS n i) +
                    (1 - ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i) * ∑ i ∈ R \ N, gS n i
                    = ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i * (G.p i * G.w i) + ∑ i ∈ R \ N, gS n i
                      - (∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i * G.p i) * ∑ i ∈ R \ N, gS n i := by
                  have e : ∀ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * ∑ i ∈ R \ N, gS n i)
                      = G.smallRule (13/20) x N (B ∪ N) i * (G.p i * G.w i)
                        + G.smallRule (13/20) x N (B ∪ N) i * ∑ i ∈ R \ N, gS n i
                        - G.smallRule (13/20) x N (B ∪ N) i * G.p i * ∑ i ∈ R \ N, gS n i := by
                    intro i _; ring
                  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul]
                  ring
                have hzero : ∀ (f : Fin m → ℝ), ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i * f i
                    = ∑ i ∈ N, G.smallRule (13/20) x N (B ∪ N) i * f i := by
                  intro f
                  symm
                  apply Finset.sum_subset Finset.subset_union_right
                  intro i _ hi
                  rw [hrz N (B ∪ N) i (fun h => hi (Finset.mem_sdiff.mp h).1), zero_mul]
                have low1 : ∑ i ∈ N, fS i - (1/2) * ∑ i ∈ N, ∑ j ∈ N.erase i, fS i * ws j
                    ≤ ∑ i ∈ N, G.smallRule (13/20) x N (B ∪ N) i * (G.p i * G.w i) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  apply Finset.sum_le_sum; intro i hi
                  have hpw : 0 ≤ G.p i * G.w i := mul_nonneg (G.p_nonneg i) (G.w_nonneg i)
                  have h := mul_le_mul_of_nonneg_left (hrlow N (B ∪ N) i hi) hpw
                  have e1 : ∑ j ∈ N.erase i, fS i * ws j = (G.p i * G.w i) * ∑ j ∈ N.erase i, ws i * ws j := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp only [hfS]; ring
                  have e2 : fS i = (G.p i * G.w i) * ws i := by simp only [hfS]; ring
                  rw [e1, e2]
                  have e3 : G.p i * G.w i * (ws i - 1 / 2 * ∑ j ∈ N.erase i, ws i * ws j)
                      = G.p i * G.w i * ws i - 1 / 2 * (G.p i * G.w i * ∑ j ∈ N.erase i, ws i * ws j) := by ring
                  rw [e3] at h
                  linarith
                have up1 : (∑ i ∈ N, G.smallRule (13/20) x N (B ∪ N) i * G.p i) * ∑ i ∈ R \ N, gS n i
                    ≤ (∑ i ∈ N, ws i * G.p i) * ∑ i ∈ R, gS n i := by
                  apply mul_le_mul _ hΦ'le hΦ'0
                  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hws0 i) (G.p_nonneg i))
                  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrle _ _ _) (G.p_nonneg i))
                have z1 := hzero (fun i => G.p i * G.w i)
                have z2 := hzero (fun i => G.p i)
                rw [z2] at eq1
                linarith
              rw [ItemArrivalInstance.ruleFrom]
              have hper : ∑ i ∈ R, gS (n+1) i ≤ ∑ i ∈ R, (G.q i * fS i - (1/2) * ((40/27) * (G.q i * fS i))
                  + (1 - G.q i) * gS n i - (40/27) * t * gS n i) := by
                apply Finset.sum_le_sum; intro i _
                have hq0 := G.q_nonneg i
                have h1 : t * (1 - (1 - G.q i) ^ n) ≤ G.q i := by
                  have a1 := mul_le_mul_of_nonneg_left (hbern i n) ht0.le
                  have a2 : t * (n * G.q i) = (n * t) * G.q i := by ring
                  have a3 := mul_le_mul_of_nonneg_right (show (n:ℝ) * t ≤ 1 by linarith) hq0
                  linarith
                have e : G.q i * fS i - (1/2) * ((40/27) * (G.q i * fS i)) + (1 - G.q i) * gS n i
                    - (40/27) * t * gS n i - gS (n+1) i
                    = fS i * (280/1809) * (G.q i - t * (1 - (1 - G.q i) ^ n)) := by
                  simp only [hgS]; rw [pow_succ]; ring
                have := mul_nonneg (mul_nonneg (hfS0 i) (by norm_num : (0:ℝ) ≤ 280/1809)) (sub_nonneg.mpr h1)
                linarith
              have esplit : ∑ i ∈ R, (G.q i * fS i - (1/2) * ((40/27) * (G.q i * fS i))
                  + (1 - G.q i) * gS n i - (40/27) * t * gS n i)
                  = ∑ i ∈ R, G.q i * fS i - (1/2) * ∑ i ∈ R, (40/27) * (G.q i * fS i)
                    + ∑ i ∈ R, (1 - G.q i) * gS n i - (40/27) * t * ∑ i ∈ R, gS n i := by
                simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
              have hpair : ∑ i ∈ R, ∑ j ∈ R.erase i, G.q i * G.q j * (fS i * ws j)
                  ≤ ∑ i ∈ R, (40/27) * (G.q i * fS i) := by
                apply Finset.sum_le_sum; intro i _
                have e : ∑ j ∈ R.erase i, G.q i * G.q j * (fS i * ws j) = (G.q i * fS i) * ∑ j ∈ R.erase i, G.q j * ws j := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
                rw [e, mul_comm (40/27 : ℝ)]
                apply mul_le_mul_of_nonneg_left _ (mul_nonneg (G.q_nonneg i) (hfS0 i))
                refine le_trans ?_ (hγ1 R)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun j _ _ => mul_nonneg (G.q_nonneg j) (hws0 j))
              have hD : (∑ i ∈ R, G.q i * (ws i * G.p i)) * ∑ i ∈ R, gS n i ≤ (40/27) * t * ∑ i ∈ R, gS n i := by
                apply mul_le_mul_of_nonneg_right _ hΦn0
                refine le_trans (le_of_eq ?_) (hγ2 R)
                apply Finset.sum_congr rfl; intro i _; ring
              have hexp : ∑ N ∈ R.powerset, G.arrivalProb R N * (∑ i ∈ N, fS i
                    - (1/2) * ∑ i ∈ N, ∑ j ∈ N.erase i, fS i * ws j + ∑ i ∈ R \ N, gS n i
                    - (∑ i ∈ N, ws i * G.p i) * ∑ i ∈ R, gS n i)
                  = ∑ i ∈ R, G.q i * fS i - (1/2) * ∑ i ∈ R, ∑ j ∈ R.erase i, G.q i * G.q j * (fS i * ws j)
                    + ∑ i ∈ R, (1 - G.q i) * gS n i - (∑ i ∈ R, G.q i * (ws i * G.p i)) * ∑ i ∈ R, gS n i := by
                have eP : ∀ N ∈ R.powerset, G.arrivalProb R N * (∑ i ∈ N, fS i
                    - (1/2) * ∑ i ∈ N, ∑ j ∈ N.erase i, fS i * ws j + ∑ i ∈ R \ N, gS n i
                    - (∑ i ∈ N, ws i * G.p i) * ∑ i ∈ R, gS n i)
                    = G.arrivalProb R N * ∑ i ∈ N, fS i
                      - (1/2) * (G.arrivalProb R N * ∑ i ∈ N, ∑ j ∈ N.erase i, fS i * ws j)
                      + G.arrivalProb R N * ∑ i ∈ R \ N, gS n i
                      - (G.arrivalProb R N * ∑ i ∈ N, ws i * G.p i) * ∑ i ∈ R, gS n i := by
                  intro N _; ring
                rw [Finset.sum_congr rfl eP, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.sum_mul, hEN, hENN, hER, hEN]
              have hfin : ∑ N ∈ R.powerset, G.arrivalProb R N * (∑ i ∈ N, fS i
                    - (1/2) * ∑ i ∈ N, ∑ j ∈ N.erase i, fS i * ws j + ∑ i ∈ R \ N, gS n i
                    - (∑ i ∈ N, ws i * G.p i) * ∑ i ∈ R, gS n i)
                  ≤ ∑ N ∈ R.powerset, G.arrivalProb R N *
                    (∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i *
                      (G.p i * G.w i + (1 - G.p i) * G.ruleFrom (G.smallRule (13/20) x) n (R \ N) ((B ∪ N).erase i)) +
                    (1 - ∑ i ∈ B ∪ N, G.smallRule (13/20) x N (B ∪ N) i) *
                      G.ruleFrom (G.smallRule (13/20) x) n (R \ N) (B ∪ N)) := by
                apply Finset.sum_le_sum; intro N hN
                exact mul_le_mul_of_nonneg_left (hstepS N (Finset.mem_powerset.mp hN)) (hP0 R N)
              rw [esplit] at hper
              rw [hexp] at hfin
              linarith
          -- final assembly
          have hOPTle : G.OPT ≤ G.lpObjective x := by
            obtain ⟨y, hy0, hy1, hy2, hy3, _, _, hy6⟩ := hOPT G.patience Finset.univ ∅ (Finset.disjoint_empty_right _)
            have hyf : G.IsLPFeasible y := ⟨hy1, hy2, fun j => hy3 j (Finset.mem_univ j), hy0⟩
            exact le_trans hy6 (hx.2 y hyf)
          have hLP0 : 0 ≤ G.lpObjective x := Finset.sum_nonneg (fun i _ => hwxp i)
          have hsplitL : ∑ i, (if i ∈ L then 0 else G.w i * x i * G.p i) = G.lpObjective x - ∑ i ∈ L, G.w i * x i * G.p i := by
            have : ∑ i ∈ L, G.w i * x i * G.p i = ∑ i, (if i ∈ L then G.w i * x i * G.p i else 0) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            rw [this, ItemArrivalInstance.lpObjective, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
          unfold ItemArrivalInstance.ALG
          split_ifs with h1 h2
          · -- patience = 1
            have hb : G.OPT = G.bestArrivedValue := by
              unfold ItemArrivalInstance.OPT ItemArrivalInstance.bestArrivedValue
              rw [h1, ItemArrivalInstance.optFrom]
              apply Finset.sum_congr rfl
              intro N _
              congr 1
              simp only [Finset.empty_union, ItemArrivalInstance.optFrom, mul_zero, add_zero]
              congr 1
              funext i; ring
            have h0 : 0 ≤ G.bestArrivedValue := by
              unfold ItemArrivalInstance.bestArrivedValue
              apply Finset.sum_nonneg; intro N _
              exact mul_nonneg (hP0 _ _) ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))
            rw [hb]; linarith
          · -- large
            have hA := hLind G.patience le_rfl Finset.univ ∅ (Finset.disjoint_empty_right _)
            have hlow : ∀ i ∈ L, (351/800 : ℝ) ≤ 1 - (1 - G.q i) ^ G.patience := by
              intro i hi
              rw [hmemL] at hi
              have hT : (0:ℝ) < G.patience := lt_of_lt_of_le one_pos hθ1
              have hc1 : (13/20) / (G.patience : ℝ) ≤ 1 := by rw [div_le_one hT]; linarith
              have hc0 : 0 ≤ (13/20) / (G.patience : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
              have hp : (1 - G.q i) ^ G.patience ≤ (1 - (13/20) / (G.patience : ℝ)) ^ G.patience :=
                pow_le_pow_left₀ (sub_nonneg.mpr (G.q_le_one i)) (sub_le_sub_left hi 1) G.patience
              have hb := hBon ((13/20) / (G.patience : ℝ)) G.patience hc0 hc1
              have e : (G.patience : ℝ) * ((13/20) / (G.patience : ℝ)) = 13/20 := by field_simp
              rw [e] at hb
              linarith
            have hΦ : (2450/24651 : ℝ) * (351/800) * ∑ i ∈ L, G.w i * x i * G.p i ≤ ΦL G.patience Finset.univ ∅ := by
              simp only [ΦL, Finset.sum_empty, zero_add]
              rw [hTt, Finset.mul_sum]
              calc ∑ i ∈ L, (2450/24651 : ℝ) * (351/800) * (G.w i * x i * G.p i)
                  ≤ ∑ i ∈ L, G.w i * x i * G.p i * ((2450/24651) * 1 * (1 - (1 - G.q i) ^ G.patience)) := by
                    apply Finset.sum_le_sum; intro i hi
                    have := mul_le_mul_of_nonneg_left (hlow i hi) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2450/24651) (hwxp i))
                    linarith
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun i _ _ => mul_nonneg (hwxp i) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hpow1 i G.patience))))
            have hc : (1 - 8/25) * G.lpObjective x ≤ ∑ i ∈ L, G.w i * x i * G.p i := h2
            nlinarith
          · -- small
            have hS := hSind G.patience le_rfl Finset.univ ∅ (Finset.disjoint_empty_right _)
            have hc : ¬ (1 - 8/25) * G.lpObjective x ≤ ∑ i ∈ L, G.w i * x i * G.p i := h2
            push_neg at hc
            have hΦ : ∑ i, gS G.patience i = (7/67) * ∑ i, (if i ∈ L then 0 else G.w i * x i * G.p i) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              simp only [hgS, hfS, hws]
              split_ifs with hi
              · ring
              · have := hwpZ i
                simp only [hZf] at this
                rw [show G.w i * G.p i * wp i * (7 / 67 * (1 - (1 - G.q i) ^ G.patience))
                  = 7/67 * (G.w i * G.p i * (wp i * (1 - (1 - G.q i) ^ G.patience))) by ring, this]
                ring
            rw [hΦ, hsplitL] at hS
            nlinarith
