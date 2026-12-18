-- Prove2me | solution 1 for GaussTesting.theorem_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:05:10.824216+00:00
-- url     : https://prove2.me/submissions/5fd67b1e-cd43-4877-8bd6-c8aae303aac0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_09.hex_16.Thm_GaussTesting_theorem_5_16
import Theorems.hex_9b.hex_07.Thm_GaussTesting_proposition_5_5
import Theorems.hex_ec.hex_1e.Thm_GaussTesting_theorem_3_6

open GaussTesting

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31S

open FermiCap.Gaussian Matrix

lemma pauliX_herm : pauliXᴴ = pauliX := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, conjTranspose_apply]

lemma pauliY_herm : pauliYᴴ = pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, conjTranspose_apply]

lemma pauliZ_herm : pauliZᴴ = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, conjTranspose_apply]

lemma pauliString_herm {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ k, (σ k)ᴴ = σ k) :
    (pauliString σ)ᴴ = pauliString σ := by
  ext x y
  simp only [conjTranspose_apply, pauliString, star_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  have := congrFun (congrFun (h k) (x k)) (y k)
  simpa [conjTranspose_apply] using this

lemma majorana_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p)ᴴ = majorana n p := by
  unfold majorana
  apply pauliString_herm
  intro k
  split_ifs
  · exact pauliZ_herm
  · exact pauliX_herm
  · exact pauliY_herm
  · simp

lemma quadGen_skew (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hh : h.transpose = -h) :
    (quadGen n h)ᴴ = -quadGen n h := by
  unfold quadGen
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, majorana_herm,
    star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have : h q p = - h p q := by
    have := congrFun (congrFun hh p) q
    simpa [transpose_apply] using this
  rw [this]
  push_cast
  rw [neg_smul]

lemma exp_unitary_of_skew {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (hA : Aᴴ = -A) : (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_conjTranspose, hA, ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).neg_left),
    neg_add_cancel, NormedSpace.exp_zero]

lemma list_prod_unitary {m : Type*} [Fintype m] [DecidableEq m] (L : List (Matrix m m ℂ))
    (hL : ∀ U ∈ L, Uᴴ * U = 1) : (L.prod)ᴴ * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons U L ih =>
    rw [List.prod_cons, conjTranspose_mul]
    have hU := hL U (by simp)
    have ih' := ih (fun V hV => hL V (by simp [hV]))
    calc (L.prod)ᴴ * Uᴴ * (U * L.prod) = (L.prod)ᴴ * (Uᴴ * U) * L.prod := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, ih']

lemma norm_sq_eq_sum {α : Type*} [Fintype α] (f : Ell2 α) : ‖f‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, tsum_fintype]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h2]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ => by positivity))]
  norm_num

lemma Gf_unit (n : ℕ) (ψ : Ell2 (Qubits n)) (hψ : ψ ∈ Gf n) : ‖ψ‖ = 1 := by
  obtain ⟨θ, hs, hskew, b, hx⟩ := hψ
  set U := (hs.map (fun h => NormedSpace.exp (quadGen n h))).prod with hU
  have hUU : Uᴴ * U = 1 := by
    apply list_prod_unitary
    intro V hV
    rw [List.mem_map] at hV
    obtain ⟨h, hh, rfl⟩ := hV
    exact exp_unitary_of_skew _ (quadGen_skew n h (hskew h hh))
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum]
    have hcol : ∀ x, ψ x = Complex.exp (θ * Complex.I) * U x (refState n b) := by
      intro x
      rw [hx x, Matrix.mulVec_single_one]
      rfl
    have hphase : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    simp_rw [hcol, norm_mul, hphase, one_mul]
    have hdiag := congrFun (congrFun hUU (refState n b)) (refState n b)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    simp only [conjTranspose_apply] at hdiag
    have : ∑ x, ‖U x (refState n b)‖ ^ 2 = (∑ x, star (U x (refState n b)) * U x (refState n b)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
      simp
    rw [this, hdiag]
    simp
  have h0 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith [hsq]

lemma tpow_apply' {ι : Type*} (k : ℕ) (ψ : Ell2 ι) (x : Fin k → ι) :
    tpow k ψ x = ∏ j, ψ (x j) := rfl

lemma maj_apply (n : ℕ) (p : Fin (2 * n)) (x y : Qubits n) :
    majorana n p x y = ∏ k, (if k.val < p.val / 2 then pauliZ else if k.val = p.val / 2 then
      (if p.val % 2 = 0 then pauliX else pauliY) else 1) (x k) (y k) := rfl

/-- The column of `cⱼ` at the vacuum vanishes: `cⱼ |0ⁿ⟩ = 0`. -/
lemma ann_col_vac (n : ℕ) (j : Fin n) (x : Qubits n) :
    GaussTesting.annihilator n j x (fun _ => 0) = 0 := by
  have hdef : GaussTesting.annihilator n j x (fun _ => 0) = (1 / 2 : ℂ) *
      (majorana n ⟨2 * j.val, by omega⟩ x (fun _ => 0) +
        Complex.I * majorana n ⟨2 * j.val + 1, by omega⟩ x (fun _ => 0)) := rfl
  rw [hdef, maj_apply, maj_apply]
  simp only [Fin.val_mk]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j)]
  have h1 : (2 * j.val) / 2 = j.val := by omega
  have h2 : (2 * j.val + 1) / 2 = j.val := by omega
  have h3 : (2 * j.val) % 2 = 0 := by omega
  have h4 : (2 * j.val + 1) % 2 = 1 := by omega
  simp only [h1, h2, h3, h4, lt_irrefl, if_false, if_true, one_ne_zero]
  have hP : ∏ k ∈ Finset.univ \ {j}, (if k.val < j.val then pauliZ
        else if k.val = j.val then pauliX else 1) (x k) 0 =
      ∏ k ∈ Finset.univ \ {j}, (if k.val < j.val then pauliZ
        else if k.val = j.val then pauliY else 1) (x k) 0 := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hkj : k.val ≠ j.val := fun h =>
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr (Fin.ext h))
    simp only [hkj, if_false]
  rw [hP]
  have hx : pauliX (x j) 0 + Complex.I * pauliY (x j) 0 = 0 := by
    rcases Fin.exists_fin_two.mp ⟨x j, rfl⟩ with h | h <;> rw [h] <;>
      simp [pauliX, pauliY, Complex.I_mul_I]
  linear_combination (1 / 2 : ℂ) * (∏ k ∈ Finset.univ \ {j},
      (if k.val < j.val then pauliZ else if k.val = j.val then pauliY else 1) (x k) 0) * hx

/-- The vacuum. -/
noncomputable def fvac (n : ℕ) : Ell2 (Qubits n) := lp.single 2 (refState n 0) (1 : ℂ)

lemma refState_zero (n : ℕ) : refState n 0 = fun _ => 0 := by
  funext j; simp [refState]

lemma fvac_fun (n : ℕ) : (fun x => fvac n x) = Pi.single (refState n 0) 1 := by
  funext x; unfold fvac; rw [lp.single_apply]

lemma fvac_mem_Slater (n : ℕ) : fvac n ∈ Slater n := by
  refine ⟨⟨0, [], by simp, 0, fun x => ?_⟩, 0, ?_⟩
  · simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
    exact congrFun (fvac_fun n) x
  · rw [fvac_fun, zero_smul]
    unfold numberOp
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    have : Matrix.col (GaussTesting.annihilator n j) (refState n 0) = 0 := by
      funext x
      show GaussTesting.annihilator n j x (refState n 0) = 0
      rw [refState_zero]
      exact ann_col_vac n j x
    rw [this, Matrix.mulVec_zero]

lemma inner_tpow_two {α : Type*} [Fintype α] (φ ψ : Ell2 α) :
    inner ℂ (tpow 2 φ) (tpow 2 ψ) = (inner ℂ φ ψ) ^ 2 := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
  simp only [tpow_apply', Fin.prod_univ_two, RCLike.inner_apply']
  rw [sq, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ => α) _ _ (fun x => ?_)
  simp only [piFinTwoEquiv_apply, map_mul]
  ring

lemma norm_tpow_two {α : Type*} [Fintype α] (φ : Ell2 α) (hφ : ‖φ‖ = 1) : ‖tpow 2 φ‖ = 1 := by
  have h := inner_tpow_two φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hφ] at h
  have h2 : ((‖tpow 2 φ‖ : ℂ)) ^ 2 = 1 := by simpa using h
  have h3 : ‖tpow 2 φ‖ ^ 2 = 1 := by exact_mod_cast h2
  have h0 : 0 ≤ ‖tpow 2 φ‖ := norm_nonneg _
  nlinarith

/-- Completeness gives the upper bound `q(ψ) ≤ 2 dist(ψ, 𝒞)²` (eq. (3.2) with `k = 2`). -/
lemma rej_le_two_dist {α : Type*} [Fintype α] (C : Set (Ell2 α))
    (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → α))) (hC : C.Nonempty) (hCunit : ∀ φ ∈ C, ‖φ‖ = 1)
    (hcomp : ∀ φ ∈ C, tpow 2 φ ∈ K) (ψ : Ell2 α) (hψ : ‖ψ‖ = 1) :
    rejProb K ψ ≤ 2 * distTo ψ C ^ 2 := by
  have hpt : ∀ φ ∈ C, rejProb K ψ ≤ 2 * pdist ψ φ ^ 2 := by
    intro φ hφ
    set P := (K : Submodule ℂ (Ell2 (Fin 2 → α))).starProjection with hP
    set v := tpow 2 ψ
    set w := tpow 2 φ
    have hw1 : ‖w‖ = 1 := norm_tpow_two φ (hCunit φ hφ)
    have hwK : P w = w := by
      rw [hP, Submodule.starProjection_eq_self_iff]; exact hcomp φ hφ
    have hPv : P (P v) = P v := by
      rw [hP, Submodule.starProjection_eq_self_iff]
      exact Submodule.starProjection_apply_mem _ _
    have hvPv : inner ℂ v (P v) = ((‖P v‖ : ℂ)) ^ 2 := by
      rw [← hPv, ← Submodule.inner_starProjection_left_eq_right, hPv, inner_self_eq_norm_sq_to_K]
      rfl
    have hwv : inner ℂ w v = inner ℂ w (P v) := by
      rw [← Submodule.inner_starProjection_left_eq_right, hwK]
    have hcs : ‖inner ℂ w (P v)‖ ≤ ‖P v‖ := by
      calc ‖inner ℂ w (P v)‖ ≤ ‖w‖ * ‖P v‖ := norm_inner_le_norm _ _
        _ = ‖P v‖ := by rw [hw1, one_mul]
    set s := ‖inner ℂ φ ψ‖ with hs
    have hs1 : s ≤ 1 := by
      calc s ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hCunit φ hφ, hψ, one_mul]
    have hs0 : 0 ≤ s := norm_nonneg _
    have hwvn : ‖inner ℂ w v‖ = s ^ 2 := by
      rw [inner_tpow_two, norm_pow]
    have hre : (inner ℂ v (P v)).re = ‖P v‖ ^ 2 := by
      rw [hvPv]; norm_cast
    have hrej : rejProb K ψ = 1 - ‖P v‖ ^ 2 := by
      unfold rejProb proj; rw [← hre]
    have hge : s ^ 2 ≤ ‖P v‖ := by rw [← hwvn, hwv]; exact hcs
    have hpd : pdist ψ φ ^ 2 = 1 - s ^ 2 := by
      unfold pdist
      rw [Real.sq_sqrt (by nlinarith)]
    rw [hrej, hpd]
    have : (s ^ 2) ^ 2 ≤ ‖P v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    nlinarith
  by_cases hneg : rejProb K ψ ≤ 0
  · have : 0 ≤ distTo ψ C ^ 2 := sq_nonneg _
    linarith
  push Not at hneg
  have hle : Real.sqrt (rejProb K ψ / 2) ≤ distTo ψ C := by
    unfold distTo
    apply le_csInf (hC.image _)
    rintro _ ⟨φ, hφ, rfl⟩
    have h1 := hpt φ hφ
    have h0 : 0 ≤ pdist ψ φ := Real.sqrt_nonneg _
    calc Real.sqrt (rejProb K ψ / 2) ≤ Real.sqrt (pdist ψ φ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = pdist ψ φ := Real.sqrt_sq h0
  have h2 : (Real.sqrt (rejProb K ψ / 2)) ^ 2 ≤ distTo ψ C ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (by linarith)] at h2
  linarith

lemma mem_matKer_of {α : Type*} [Fintype α] (M : Matrix α α ℂ) (f : Ell2 α)
    (hf : M.mulVec (fun x => f x) = 0) : f ∈ matKer M := by
  unfold matKer
  rw [Submodule.mem_closure_iff]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hf)

end W31S

/-- **Theorem 5.1.** Tolerant tester for Slater determinants (two copies per round). -/
theorem solution :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → Real.sqrt 12 * ε₁ < ε₂ →
      0 < δ → δ < 1 / 2 →
      ∃ T : BlockTester (FermiCap.Gaussian.Qubits n) 2, IsTester (Slater n) T ε₁ ε₂ δ ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - Real.sqrt 12 * ε₁) ^ 2) := by
  obtain ⟨A₀, hA₀, h36⟩ := theorem_3_6
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (A₀ / (1 / 6) + 1 / Real.log 2), by positivity, ?_⟩
  intro n δ ε₁ ε₂ h0 h12 h21 hβ hδ hδ'
  have hne : (Slater n).Nonempty := ⟨_, W31S.fvac_mem_Slater n⟩
  have hunit : ∀ φ ∈ Slater n, ‖φ‖ = 1 := fun φ hφ => W31S.Gf_unit n φ hφ.1
  have hcomp : ∀ φ ∈ Slater n, tpow 2 φ ∈ testSlater n := by
    intro φ hφ
    exact W31S.mem_matKer_of _ _ ((proposition_5_5 n φ (hunit φ hφ)).mpr hφ)
  -- the sandwich bound: Theorem 5.16 and completeness (Proposition 5.5)
  have hbounds : ∀ ψ : Ell2 (FermiCap.Gaussian.Qubits n), ‖ψ‖ = 1 →
      (1 / 6 : ℝ) * distTo ψ (Slater n) ^ 2 ≤
          1 - (inner ℂ (tpow 2 ψ) (proj (testSlater n) (tpow 2 ψ))).re ∧
        1 - (inner ℂ (tpow 2 ψ) (proj (testSlater n) (tpow 2 ψ))).re ≤
          2 * distTo ψ (Slater n) ^ 2 := by
    intro ψ hψ
    exact ⟨theorem_5_16 n ψ hψ, W31S.rej_le_two_dist _ _ hne hunit hcomp ψ hψ⟩
  have hE₀ : (proj (testSlater n)).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    unfold proj
    rw [← Submodule.starProjection_bot (𝕜 := ℂ)]
    exact Submodule.starProjection_le_starProjection_iff.mpr bot_le
  have hE₁ : (1 - proj (testSlater n)).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive, sub_nonneg]
    unfold proj
    rw [← Submodule.starProjection_top' (𝕜 := ℂ)]
    exact Submodule.starProjection_le_starProjection_iff.mpr le_top
  have hsq : Real.sqrt (2 / (1 / 6)) = Real.sqrt 12 := by norm_num
  set β := Real.sqrt 12 with hβdef
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  set x := ε₂ - β * ε₁ with hxdef
  have hx0 : 0 < x := by rw [hxdef]; linarith
  have hx1 : x ≤ 1 := by
    have : 0 ≤ β * ε₁ := mul_nonneg hβ0 h0
    rw [hxdef]; linarith
  set L := Real.log (1 / δ) with hLdef
  have hL2 : Real.log 2 ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL2
  set t : ℕ := ⌈A₀ * L / ((1 / 6) * x ^ 2)⌉₊ with htdef
  have htest := h36 (Slater n) (proj (testSlater n)) hE₀ hE₁ 2 (1 / 6) hne hunit
    (by norm_num) (by norm_num) (by norm_num) hbounds δ ε₁ ε₂ hδ hδ' h0 h12 h21.le
    (by rw [hsq]; exact hβ) t (by rw [hsq]; exact Nat.le_ceil _)
  refine ⟨algorithm1 (proj (testSlater n)) hE₀ hE₁ t ε₁ ε₂ 2 (1 / 6), htest, ?_⟩
  show ((2 * t : ℕ) : ℝ) ≤ _
  have hx2 : 0 < x ^ 2 := by positivity
  have hx21 : x ^ 2 ≤ 1 := by nlinarith
  have harg : 0 ≤ A₀ * L / ((1 / 6) * x ^ 2) := by positivity
  have ht : (t : ℝ) ≤ A₀ * L / ((1 / 6) * x ^ 2) + 1 := (Nat.ceil_lt_add_one harg).le
  have h1 : A₀ * L / ((1 / 6) * x ^ 2) = (A₀ / (1 / 6)) * (L / x ^ 2) := by
    field_simp
  have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * (L / x ^ 2) := by
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity), one_mul]
    calc Real.log 2 * x ^ 2 ≤ Real.log 2 * 1 := by gcongr
      _ ≤ L := by linarith
  push_cast
  rw [h1] at ht
  nlinarith
