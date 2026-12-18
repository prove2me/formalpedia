-- Prove2me | solution 1 for ShortPathDequant.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:04.021692+00:00
-- url     : https://prove2.me/submissions/b7400dd8-9576-4e4b-bdb8-9e5162d93d6b

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP
import Theorems.hex_bd.hex_6c.Thm_ShortPathDequant_proposition_3_4
import Theorems.hex_2a.hex_f3.Thm_ShortPathDequant_lemma_5_4
import Theorems.hex_fa.hex_91.Thm_ShortPathDequant_lemma_5_6

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology

namespace T35

variable {n k : ℕ}

/-- The number of local assignments of a constraint. -/
lemma card_local (I : WCSP n k) (j : Fin I.m) :
    Fintype.card ((I.vars j) → Bool) = 2 ^ I.arity j := by
  simp [WCSP.arity]

/-- `s_j < 2^{k_j}`. -/
lemma numSat_lt (I : WCSP n k) (j : Fin I.m) : I.numSat j < 2 ^ I.arity j := by
  rw [← card_local I j]
  unfold WCSP.numSat
  obtain ⟨a, ha⟩ := (I.nontrivial j).2
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h (Finset.mem_univ a)
  rw [Finset.mem_filter] at this
  rw [this.2] at ha
  exact Bool.noConfusion ha

/-- Summing a function of the local assignment over the cube. -/
lemma sum_local (I : WCSP n k) (j : Fin I.m) (G : ((I.vars j) → Bool) → ℝ) :
    ∑ x : Cube n, G (I.localAssign x j)
      = (Fintype.card ({i // i ∉ I.vars j} → Bool) : ℝ) * ∑ a, G a := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I.vars j) (fun _ => Bool)
  have h1 : ∑ x : Cube n, G (I.localAssign x j) = ∑ x : Cube n, G (e x).1 := rfl
  rw [h1, Equiv.sum_comp e (fun p => G p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Each centered contribution averages to zero over the cube. -/
lemma sum_C (I : WCSP n k) (j : Fin I.m) : ∑ x : Cube n, I.C j x = 0 := by
  classical
  have h := sum_local I j (fun a => if I.P j a = true then -(I.w j : ℝ)
    else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j)
  have hC : ∀ x, I.C j x = (fun a => if I.P j a = true then -(I.w j : ℝ)
      else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j) (I.localAssign x j) :=
    fun x => rfl
  simp_rw [hC]
  rw [h]
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast numSat_lt I j
  have hzero : ∑ a : (I.vars j) → Bool, (if I.P j a = true then -(I.w j : ℝ)
      else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j) = 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : ((Finset.univ.filter fun a => I.P j a = true).card : ℝ) = I.numSat j := rfl
    have hc2 : ((Finset.univ.filter fun a => ¬ I.P j a = true).card : ℝ)
        = 2 ^ I.arity j - I.numSat j := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((I.vars j) → Bool)))
        (fun a => I.P j a = true)
      rw [Finset.card_univ, card_local] at this
      have h' : ((Finset.univ.filter fun a => ¬ I.P j a = true).card : ℝ)
          = ((2 ^ I.arity j : ℕ) : ℝ) - ((Finset.univ.filter fun a => I.P j a = true).card : ℝ) := by
        rw [← this]
        push_cast
        ring
      rw [h', hc1]
      push_cast
      ring
    rw [hc1, hc2]
    have hne : (2 : ℝ) ^ I.arity j - I.numSat j ≠ 0 := by linarith
    field_simp
    ring
  rw [hzero, mul_zero]

/-- `H_min ≤ 0`: the centered objective averages to zero. -/
lemma Hmin_nonpos (I : WCSP n k) : Hmin I.H ≤ 0 := by
  have hsum : ∑ x : Cube n, I.H x = 0 := by
    unfold WCSP.H
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => sum_C I j
  have hle : ∑ _x : Cube n, Hmin I.H ≤ ∑ x : Cube n, I.H x :=
    Finset.sum_le_sum fun x _ => Finset.inf'_le _ (Finset.mem_univ x)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  nlinarith

lemma Lambda_nonneg (I : WCSP n k) (j : Fin I.m) : 0 ≤ I.Lambda j := by
  unfold WCSP.Lambda
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast numSat_lt I j
  apply div_nonneg (by positivity)
  linarith

lemma LambdaMax_nonneg (I : WCSP n k) : 0 ≤ I.LambdaMax :=
  Real.iSup_nonneg fun j => Lambda_nonneg I j

lemma deg_nonneg (I : WCSP n k) (i : Fin n) : 0 ≤ I.deg i :=
  Finset.sum_nonneg fun j _ => by exact_mod_cast (I.w_pos j).le

lemma Sigma_nonneg (I : WCSP n k) : 0 ≤ I.Sigma :=
  Finset.sum_nonneg fun i _ => deg_nonneg I i

lemma davg_nonneg (I : WCSP n k) : 0 ≤ I.davg :=
  div_nonneg (Sigma_nonneg I) (Nat.cast_nonneg n)

lemma theta_nonneg (I : WCSP n k) (η : ℝ) (hη : 0 ≤ η) : 0 ≤ I.theta η := by
  unfold WCSP.theta
  apply div_nonneg (mul_nonneg hη (abs_nonneg _))
  exact mul_nonneg (LambdaMax_nonneg I) (Sigma_nonneg I)

/-- The bit-flip map `y ↦ x ⊕ x' ⊕ y` exchanges the restricted balls centred at `x` and `x'`. -/
lemma card_restrictedBall_eq (L : Finset (Fin n)) (x x' : Cube n) (r : ℕ) :
    (restrictedBall L x r).card = (restrictedBall L x' r).card := by
  classical
  have key : ∀ (a b : Cube n) (y : Cube n) (l : Fin n),
      (b l ≠ xor (xor (b l) (a l)) (y l)) ↔ (a l ≠ y l) := by
    intro a b y l
    cases a l <;> cases b l <;> cases y l <;> simp
  have hmap : ∀ (a b : Cube n), ∀ y ∈ restrictedBall L a r,
      (fun i => xor (xor (b i) (a i)) (y i)) ∈ restrictedBall L b r := by
    intro a b y hy
    simp only [restrictedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨fun l hl => hy1 l ((key a b y l).mp hl), ?_⟩
    have : hammingDist b (fun i => xor (xor (b i) (a i)) (y i)) = hammingDist a y := by
      unfold hammingDist
      congr 1
      exact Finset.filter_congr fun l _ => key a b y l
    rw [this]
    exact hy2
  have hinv : ∀ (a b : Cube n) (y : Cube n),
      (fun i => xor (xor (a i) (b i)) ((fun i => xor (xor (b i) (a i)) (y i)) i)) = y := by
    intro a b y
    funext l
    show xor (xor (a l) (b l)) (xor (xor (b l) (a l)) (y l)) = y l
    cases a l <;> cases b l <;> cases y l <;> rfl
  exact Finset.card_nbij' (fun y => fun i => xor (xor (x' i) (x i)) (y i))
    (fun y => fun i => xor (xor (x i) (x' i)) (y i))
    (fun y hy => hmap x x' y hy) (fun y hy => hmap x' x y hy)
    (fun y _ => hinv x x' y) (fun y _ => hinv x' x y)

/-- A restricted ball contains the flips of `x` on every `r₀`-subset of `L`, `r₀ ≤ r`. -/
lemma choose_le_card_restrictedBall (L : Finset (Fin n)) (x : Cube n) (r r₀ : ℕ)
    (hr : r₀ ≤ r) : L.card.choose r₀ ≤ (restrictedBall L x r).card := by
  classical
  rw [← Finset.card_powersetCard]
  let f : Finset (Fin n) → Cube n := fun A i => if i ∈ A then !(x i) else x i
  have hdiff : ∀ A i, x i ≠ f A i ↔ i ∈ A := by
    intro A i
    simp only [f]
    split_ifs with h <;> simp [h]
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    simp only [Finset.coe_filter, restrictedBall, Set.mem_setOf_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_coe]
    refine ⟨fun i hi => hA.1 ((hdiff A i).mp hi), ?_⟩
    have : hammingDist x (f A) = A.card := by
      unfold hammingDist
      congr 1
      ext i
      simp [hdiff A i]
    rw [this, hA.2]
    exact hr
  · intro A _ B _ hAB
    ext i
    rw [← hdiff A i, ← hdiff B i, hAB]

end T35

/-- **Theorem 3.5** (Successful-set bound in the local-Lipschitz regime), arXiv:2604.12131v1,
pp. 17–18 (PDF 19–20).

Fix `k` and `η ∈ (0, 1)`. There is `g = o(n)` such that for every weighted MAX-k-CSP instance
with `m ≥ 1` constraints on `n` variables and every optimum `x*`, the set
`S^lip_η = B_light(x*, r^lip_η)` satisfies:
1. `S^lip_η ⊆ T_η`;
2. for every `x ∈ S^lip_η`, `B_light(x, r^lip_η)` contains an optimum assignment;
3. `|S^lip_η| ≥ 2^{κ^lip_η n − g(n)}` with `κ^lip_η = ½ h(θ_η)`;
4. `|B_light(x, r^lip_η)| = |S^lip_η|` for every `x ∈ {−1, 1}^n` (so the region is searched in
   `|S^lip_η|` steps). -/
theorem solution (k : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
      ∀ xstar : Cube n, I.H xstar = Hmin I.H →
        I.lipSuccessfulSet η xstar ⊆ thresholdSet I.H η ∧
        (∀ x ∈ I.lipSuccessfulSet η xstar,
          ∃ y ∈ restrictedBall I.light x (I.rLip η), I.H y = Hmin I.H) ∧
        (2 : ℝ) ^ (h (I.theta η) / 2 * n - g n) ≤ (I.lipSuccessfulSet η xstar).card ∧
        ∀ x : Cube n,
          (restrictedBall I.light x (I.rLip η)).card = (I.lipSuccessfulSet η xstar).card := by
  classical
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set g : ℕ → ℝ := fun n => 1 + Real.logb 2 (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
    with hg
  have hg_ge : ∀ m : ℕ, 1 ≤ g m := by
    intro m
    simp only [hg]
    have : 0 ≤ Real.logb 2 (Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      apply Real.logb_nonneg one_lt_two
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h2 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h3 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by gcongr
    linarith
  refine ⟨g, ?_, ?_⟩
  · -- `g = o(n)`
    unfold IsLittleON
    have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      refine (h.comp hn).congr fun n => ?_
      simp only [Function.comp, pow_one]
      congr 1
      ring
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      refine (h.comp hn).congr fun n => ?_
      simp only [Function.comp, pow_one]
      congr 1
      ring
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h4 := h3.add ((h3.add (h1.add h2)).const_mul (1 / Real.log 2))
    simp only [add_zero, mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [hg]
    rw [Real.logb, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    field_simp
    ring
  · intro n I hm xstar hxstar
    have hH0 := T35.Hmin_nonpos I
    -- part 1: `S ⊆ T_η`
    have hpart1 : I.lipSuccessfulSet η xstar ⊆ thresholdSet I.H η := by
      intro x hx
      have h34 := proposition_3_4 I xstar hxstar (I.rLip η) x hx
      have hD0 : 0 ≤ 2 * I.LambdaMax * I.davg := by
        have := T35.LambdaMax_nonneg I
        have := T35.davg_nonneg I
        positivity
      have hbound : 2 * I.LambdaMax * I.davg * (I.rLip η : ℝ) ≤ η * |Hmin I.H| := by
        rcases hD0.lt_or_eq with hpos | hzero
        · have hfl : ((I.rLip η : ℕ) : ℝ) ≤ η * |Hmin I.H| / (2 * I.LambdaMax * I.davg) :=
            Nat.floor_le (div_nonneg (mul_nonneg hη0.le (abs_nonneg _)) hpos.le)
          rw [le_div_iff₀ hpos] at hfl
          linarith
        · rw [← hzero, zero_mul]
          exact mul_nonneg hη0.le (abs_nonneg _)
      rw [abs_of_nonpos hH0] at hbound
      simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]
      nlinarith
    -- part 2: the optimum lies in every searched ball
    have hpart2 : ∀ x ∈ I.lipSuccessfulSet η xstar,
        ∃ y ∈ restrictedBall I.light x (I.rLip η), I.H y = Hmin I.H := by
      intro x hx
      refine ⟨xstar, ?_, hxstar⟩
      simp only [WCSP.lipSuccessfulSet, restrictedBall, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx ⊢
      exact ⟨fun i hi => hx.1 i (Ne.symm hi), by rw [hammingDist_comm]; exact hx.2⟩
    -- part 4: all restricted balls of the same radius have the same size
    have hpart4 : ∀ x : Cube n, (restrictedBall I.light x (I.rLip η)).card
        = (I.lipSuccessfulSet η xstar).card :=
      fun x => T35.card_restrictedBall_eq _ x xstar _
    -- part 3: the size of the successful set
    have hpart3 : (2 : ℝ) ^ (h (I.theta η) / 2 * n - g n)
        ≤ (I.lipSuccessfulSet η xstar).card := by
      set θ := I.theta η with hθ
      have hθ0 : 0 ≤ θ := T35.theta_nonneg I η hη0.le
      have hhle : ∀ u : ℝ, h u ≤ 1 := by
        intro u
        unfold h
        rw [div_le_one hl2]
        exact Real.binEntropy_le_log_two
      set N := n / 2 with hN
      have hNn : (N : ℝ) ≤ n / 2 := Nat.cast_div_le
      have hNn' : ((n : ℝ) - 1) / 2 ≤ N := by
        have h1 : n ≤ 2 * N + 1 := by omega
        have h2 : (n : ℝ) ≤ 2 * N + 1 := by exact_mod_cast h1
        linarith
      have hNL : N ≤ I.light.card := by
        have h1 := lemma_5_4 I
        have h2 : (N : ℝ) ≤ I.light.card := le_trans hNn h1
        exact_mod_cast h2
      have hcard1 : 1 ≤ (I.lipSuccessfulSet η xstar).card := by
        apply Finset.card_pos.mpr
        refine ⟨xstar, ?_⟩
        simp [WCSP.lipSuccessfulSet, restrictedBall]
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · -- `n ≤ 1`
        have hn1 : n ≤ 1 := by omega
        have hn1' : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
        have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        calc (2 : ℝ) ^ (h θ / 2 * n - g n) ≤ 2 ^ (0 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le one_le_two
              have h1 := hhle θ
              have h2 := hg_ge n
              nlinarith
          _ = 1 := Real.rpow_zero 2
          _ ≤ _ := by exact_mod_cast hcard1
      · set t := min θ (1 / 2) with ht
        have ht0 : 0 ≤ t := le_min hθ0 (by norm_num)
        have ht1 : t ≤ 1 / 2 := min_le_right _ _
        have htθ : t ≤ θ := min_le_left _ _
        have hht : h θ ≤ h t := by
          rcases le_or_gt θ (1 / 2) with hle | hlt
          · rw [ht, min_eq_left hle]
          · rw [ht, min_eq_right hlt.le]
            have h12 : h (1 / 2) = 1 := by
              unfold h
              rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
              field_simp
            rw [h12]
            exact hhle θ
        have hht0 : 0 ≤ h t := by
          unfold h
          exact div_nonneg (Real.binEntropy_nonneg ht0 (by linarith)) hl2.le
        have hn2 : (2 : ℝ) ≤ n := by
          have : 2 ≤ n := by omega
          exact_mod_cast this
        set r0 := ⌊(N : ℝ) * t⌋₊ with hr0
        have hr0r : r0 ≤ I.rLip η := by
          apply Nat.floor_le_floor
          have h1 : (N : ℝ) * t ≤ (n / 2) * θ := by
            have := mul_le_mul hNn htθ ht0 (by positivity)
            linarith
          have h2 : (n / 2 : ℝ) * θ = η * |Hmin I.H| / (2 * I.LambdaMax * I.davg) := by
            rw [hθ]
            unfold WCSP.theta WCSP.davg
            have hn0 : (n : ℝ) ≠ 0 := by linarith
            rcases eq_or_ne I.LambdaMax 0 with hΛ | hΛ
            · simp [hΛ]
            rcases eq_or_ne I.Sigma 0 with hSig | hSig
            · simp [hSig]
            field_simp
          linarith
        have h56 := lemma_5_6 N hNpos t ht0 ht1
        have hchoose : (N.choose r0 : ℝ) ≤ (I.lipSuccessfulSet η xstar).card := by
          have h1 : N.choose r0 ≤ I.light.card.choose r0 := Nat.choose_le_choose r0 hNL
          have h2 := T35.choose_le_card_restrictedBall I.light xstar (I.rLip η) r0 hr0r
          exact_mod_cast h1.trans h2
        have hpos : 0 < Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
        have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
        calc (2 : ℝ) ^ (h θ / 2 * n - g n)
            = 2 ^ (h θ / 2 * n - 1) / (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
              simp only [hg]
              rw [show h θ / 2 * n - (1 + Real.logb 2 (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2)))
                  = (h θ / 2 * n - 1) - Real.logb 2 (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
                  by ring]
              rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hpos]
          _ ≤ 2 ^ ((N : ℝ) * h t) / (Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
              apply div_le_div_of_nonneg_right _ hpos.le
              apply Real.rpow_le_rpow_of_exponent_le one_le_two
              have e1 := mul_le_mul_of_nonneg_right hNn' hht0
              have e2 : (n : ℝ) * h θ ≤ n * h t := mul_le_mul_of_nonneg_left hht (by linarith)
              have e3 := hhle t
              nlinarith
          _ ≤ 2 ^ ((N : ℝ) * h t) / (Real.exp 1 * N * (N + 1)) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              have hNn2 : (N : ℝ) ≤ n := by linarith
              have he : 0 < Real.exp 1 := Real.exp_pos 1
              gcongr
              all_goals linarith
          _ ≤ N.choose r0 := h56
          _ ≤ _ := hchoose
    exact ⟨hpart1, hpart2, hpart3, hpart4⟩
