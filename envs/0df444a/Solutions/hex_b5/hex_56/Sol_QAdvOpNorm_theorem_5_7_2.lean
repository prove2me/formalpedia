-- Prove2me | solution 2 for QAdvOpNorm.theorem_5_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:33:40.298531+00:00
-- url     : https://prove2.me/submissions/c7a759ef-5745-43d3-a239-48f6cd796723
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games
import Theorems.hex_70.hex_b7.Thm_QAdvOpNorm_corollary_3_6
import Theorems.hex_3b.hex_e4.Thm_QAdvOpNorm_lemma_5_6

set_option autoImplicit false

open Matrix QAdvOpNorm

namespace GW

lemma omega_star (m k k' : ℕ) (h : m ∣ k + k') : star (omega m k) = omega m k' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [omega]
  obtain ⟨c, hc⟩ := h
  have hk' : (k' : ℂ) = m * c - k := by
    have : ((k + k' : ℕ) : ℂ) = ((m * c : ℕ) : ℂ) := by rw [hc]
    push_cast at this; linear_combination this
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold omega
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj, hk']
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (↑m * ↑c - ↑k) / ↑m =
      (c : ℂ) * (2 * Real.pi * Complex.I) + (-(2 * Real.pi * Complex.I * k / m)) by
    field_simp; ring]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring


lemma omega_add' (m a b : ℕ) : omega m (a + b) = omega m a * omega m b := by
  unfold omega; push_cast; rw [← Complex.exp_add]; congr 1; ring

lemma omega_zero' (m : ℕ) : omega m 0 = 1 := by simp [omega]

lemma omega_sum' {ι : Type} (m : ℕ) (s : Finset ι) (a : ι → ℕ) :
    omega m (∑ i ∈ s, a i) = ∏ i ∈ s, omega m (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega_zero']
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, omega_add', ih]

/-- orthogonality of characters: `Σ_u ω_N^{u k} = 0` unless `N ∣ k` -/
lemma omega_geom_sum (N k : ℕ) (hN : 0 < N) (hk : ¬ N ∣ k) :
    ∑ u : Fin N, omega N ((u : ℕ) * k) = 0 := by
  set ζ := omega N k
  have hpow : ∀ u : ℕ, omega N (u * k) = ζ ^ u := by
    intro u; unfold ζ omega; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζN : ζ ^ N = 1 := by
    rw [← hpow]; unfold omega
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N * k : ℕ) : ℂ) / (N : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hζ1 : ζ ≠ 1 := by
    intro h
    unfold ζ omega at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (k : ℂ) = n * N := by
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h' : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (2 * Real.pi * Complex.I) * (n * N) := by
        rw [div_eq_iff hN'] at hn; rw [hn]; ring
      exact mul_left_cancel₀ hpi h'
    have h3 : (k : ℤ) = n * N := by exact_mod_cast h2
    apply hk
    have : (N : ℤ) ∣ (k : ℤ) := ⟨n, by rw [h3]; ring⟩
    exact_mod_cast this
  rw [Fin.sum_univ_eq_sum_range (fun u => omega N (u * k)) N]
  simp only [hpow]
  rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]


lemma omega_mul_self (m u : ℕ) (hm : 0 < m) : omega m (u * m) = 1 := by
  unfold omega
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((u * m : ℕ) : ℂ) / (m : ℂ) =
    (u : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
  exact Complex.exp_nat_mul_two_pi_mul_I u

lemma dftInv_orth (m : ℕ) (hm : 0 < m) (v v' : Fin m) :
    ∑ u : Fin m, dftInv m v u * star (dftInv m v' u) = if v = v' then 1 else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * ((Real.sqrt (m : ℝ))⁻¹ : ℂ) = 1 / (m : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have hstar : star (((Real.sqrt (m : ℝ))⁻¹ : ℂ)) = ((Real.sqrt (m : ℝ))⁻¹ : ℂ) := by
    simp [Complex.conj_ofReal]
  have e : ∀ u : Fin m, dftInv m v u * star (dftInv m v' u) =
      (1 / (m : ℂ)) * omega m ((u : ℕ) * (m - (v : ℕ) + (v' : ℕ))) := by
    intro u
    unfold dftInv
    rw [star_mul', star_star, hstar]
    have h1 : star (omega m ((u : ℕ) * (v : ℕ))) = omega m ((u : ℕ) * (m - (v : ℕ))) := by
      apply omega_star
      refine ⟨u, ?_⟩
      have := v.2
      rw [← Nat.mul_add, Nat.add_sub_cancel' this.le, mul_comm]
    rw [h1, show (u : ℕ) * (m - (v : ℕ) + (v' : ℕ)) = (u : ℕ) * (m - (v : ℕ)) + (u : ℕ) * v' by ring,
      omega_add']
    rw [← hs]; ring
  simp only [e]
  rw [← Finset.mul_sum]
  by_cases hvv : v = v'
  · subst hvv
    rw [if_pos rfl]
    have : ∀ u : Fin m, omega m ((u : ℕ) * (m - (v : ℕ) + (v : ℕ))) = 1 := by
      intro u
      rw [Nat.sub_add_cancel v.2.le]
      exact omega_mul_self m u hm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hvv]
    have hk : ¬ m ∣ (m - (v : ℕ) + (v' : ℕ)) := by
      intro hd
      have h1 := v.2; have h2 := v'.2
      have hne : (v : ℕ) ≠ (v' : ℕ) := fun h => hvv (Fin.ext h)
      obtain ⟨c, hc⟩ := hd
      have h3 : m - (v : ℕ) + (v' : ℕ) < 2 * m := by omega
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
    rw [show (∑ u : Fin m, omega m ((u : ℕ) * (m - (v : ℕ) + (v' : ℕ)))) = 0 from
      omega_geom_sum m _ hm hk, mul_zero]

lemma dftInv_mul_star (m : ℕ) (hm : 0 < m) : dftInv m * star (dftInv m) = 1 := by
  ext v v'
  rw [mul_apply, one_apply]
  simp only [star_apply]
  exact dftInv_orth m hm v v'

lemma blockB_unitary {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (B : Matrix β β ℂ) (hB : B * star B = 1)
    (M : Matrix ((α × β) × γ) ((α × β) × γ) ℂ)
    (hM : ∀ r c, M r c = if r.1.1 = c.1.1 ∧ r.2 = c.2 then B r.1.2 c.1.2 else 0) :
    M ∈ unitaryGroup ((α × β) × γ) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext r c
  rw [mul_apply, one_apply]
  simp only [star_apply, hM]
  have hBe := congrFun (congrFun hB r.1.2) c.1.2
  rw [mul_apply, one_apply] at hBe
  simp only [star_apply] at hBe
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r.1.1]
  · rw [Finset.sum_comm, Finset.sum_eq_single r.2]
    · by_cases h : r.1.1 = c.1.1 ∧ r.2 = c.2
      · simp only [true_and, h, and_self, if_true]
        rw [hBe]
        obtain ⟨⟨r1, r2⟩, r3⟩ := r
        obtain ⟨⟨c1, c2⟩, c3⟩ := c
        simp only at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        simp
      · have : r ≠ c := fun h' => h ⟨by rw [h'], by rw [h']⟩
        rw [if_neg this]
        apply Finset.sum_eq_zero; intro b _
        by_cases h1 : c.1.1 = r.1.1 ∧ c.2 = r.2
        · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h
        · simp [h1]
    · intro g _ hg; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm hg]
    · simp
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro g _
    simp [Ne.symm ha]
  · simp

lemma diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (hd : ∀ i, d i * star (d i) = 1) : diagonal d ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, one_apply, Pi.star_apply]
  split_ifs with h
  · subst h; exact hd i
  · rfl

lemma unifAmp_normSq (ι : Type) [Fintype ι] :
    Complex.normSq (unifAmp ι) = 1 / (Fintype.card ι : ℝ) := by
  unfold unifAmp
  rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

lemma yao_init (N : ℕ) (hN : 0 < N) :
    ∑ r : (Fin N × Fin 2) × (Fin N × Fin 2 × (Fin N × Fin 2)),
      Complex.normSq (unifAmp (Fin N) * unifAmp (Fin 2) *
        (if r.2.1 = r.1.1 ∧ r.2.2.1 = 0 ∧ r.2.2.2 = (⟨0, hN⟩, 0) then 1 else 0)) = 1 := by
  rw [Fintype.sum_prod_type]
  have inner : ∀ x : Fin N × Fin 2, ∑ y : Fin N × Fin 2 × (Fin N × Fin 2),
      Complex.normSq (unifAmp (Fin N) * unifAmp (Fin 2) *
        (if y.1 = x.1 ∧ y.2.1 = 0 ∧ y.2.2 = (⟨0, hN⟩, 0) then 1 else 0)) =
      1 / (N : ℝ) * (1 / 2) := by
    intro x
    rw [Finset.sum_eq_single (x.1, 0, (⟨0, hN⟩, 0))]
    · simp only [and_self, if_true, mul_one, map_mul, unifAmp_normSq, Fintype.card_fin]
      norm_num
    · intro y _ hy
      have : ¬ (y.1 = x.1 ∧ y.2.1 = 0 ∧ y.2.2 = (⟨0, hN⟩, 0)) := by
        rintro ⟨h1, h2, h3⟩; apply hy
        obtain ⟨y1, y2, y3⟩ := y; simp only at h1 h2 h3; rw [h1, h2, h3]
      rw [if_neg this, mul_zero, map_zero]
    · simp
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast; field_simp

lemma yao_WF (N : ℕ) (hN : 0 < N) : (yaoBox N hN).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsUnitVec
    exact yao_init N hN
  · intro i _
    exact one_mem _
  · intro i _
    unfold IsUnitaryMat
    by_cases hi : i = 0
    · have e : (yaoBox N hN).iface.U i = Matrix.diagonal fun r : (Fin N × Fin 2) ×
          (Fin N × Fin 2 × (Fin N × Fin 2)) =>
          if r.2.2.2.1 = r.1.1 ∧ r.2.2.2.2 = 1 then (-1 : ℂ) else 1 := by
        simp only [yaoBox, if_pos hi]
      rw [e]
      apply diag_unitary
      intro r
      split_ifs <;> simp
    · have e : (yaoBox N hN).iface.U i = 1 := by simp [yaoBox, hi]; rfl
      rw [e]; exact one_mem _
  · intro i _
    unfold IsUnitaryMat
    by_cases hi : i = 0
    · have e : (yaoBox N hN).verify.U i = 1 := by subst hi; simp [yaoBox]; rfl
      rw [e]; exact one_mem _
    · exact blockB_unitary (α := Fin N) (dftInv 2) (dftInv_mul_star 2 two_pos) _
        (fun r c => by simp [yaoBox, hi]; rfl)

end GW

/-- Theorem 5.7 (arXiv:2609.37467v1, p. 26). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N) (S T : ℕ),
      advQAI (yaoBox N hN) S T ≤ C * Real.sqrt ((S * (T + 1) : ℝ) / N) := by
  refine ⟨2 * (1 + Real.sqrt 2), by positivity, ?_⟩
  intro N hN S T
  have hG := GW.yao_WF N hN
  have h1 := corollary_3_6 (BaseModel.qrom N 2 hN two_pos) (yaoBox N hN) hG S T
  have hP : ((2 * S * ((yaoBox N hN).TS + T + (yaoBox N hN).TV) : ℕ) : ℝ) =
      2 * ((S : ℝ) * (T + 1)) := by
    show ((2 * S * (0 + T + 1) : ℕ) : ℝ) = _
    push_cast; ring
  have h2 : opSup (BaseModel.qrom N 2 hN two_pos) (yaoBox N hN)
      (2 * S * ((yaoBox N hN).TS + T + (yaoBox N hN).TV)) T ≤
      (1 + Real.sqrt 2) * Real.sqrt (2 * ((S : ℝ) * (T + 1)) / N) := by
    apply Real.sSup_le
    · rintro x ⟨A, _, _, alg, halg, rfl⟩
      have := (lemma_5_6 N hN T A alg halg).2 (2 * S * ((yaoBox N hN).TS + T + (yaoBox N hN).TV))
      rw [hP] at this
      exact this.trans (min_le_right _ _)
    · positivity
  have hsq : Real.sqrt (2 * ((S : ℝ) * (T + 1)) / N) =
      Real.sqrt 2 * Real.sqrt ((S * (T + 1) : ℝ) / N) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [hsq] at h2
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc _ ≤ _ := h1
    _ ≤ Real.sqrt 2 * ((1 + Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt ((S * (T + 1) : ℝ) / N))) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 2 * (1 + Real.sqrt 2) * Real.sqrt ((S * (T + 1) : ℝ) / N) := by
        rw [show Real.sqrt 2 * ((1 + Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt ((S * (T + 1) : ℝ) / N)))
          = (Real.sqrt 2 * Real.sqrt 2) * (1 + Real.sqrt 2) * Real.sqrt ((S * (T + 1) : ℝ) / N) by ring,
          hs2]
