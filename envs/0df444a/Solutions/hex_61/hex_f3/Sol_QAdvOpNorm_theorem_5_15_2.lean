-- Prove2me | solution 2 for QAdvOpNorm.theorem_5_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:34:32.456279+00:00
-- url     : https://prove2.me/submissions/db7ffa45-a717-4b41-b13d-1d0958c94d29
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games
import Theorems.hex_70.hex_b7.Thm_QAdvOpNorm_corollary_3_6
import Theorems.hex_6f.hex_f7.Thm_QAdvOpNorm_lemma_5_14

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

lemma perm_init (N : ℕ) (hN : 0 < N) :
    ∑ r : (Fin N × Fin N) × (Fin N × Fin N × (Fin N × Fin N)),
      Complex.normSq (unifAmp (Fin N) * unifAmp (Fin N) *
        (if r.2.1 = r.1.1 ∧ r.2.2.1 = ⟨0, hN⟩ ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hN⟩) then 1 else 0)) = 1 := by
  rw [Fintype.sum_prod_type]
  have inner : ∀ x : Fin N × Fin N, ∑ y : Fin N × Fin N × (Fin N × Fin N),
      Complex.normSq (unifAmp (Fin N) * unifAmp (Fin N) *
        (if y.1 = x.1 ∧ y.2.1 = ⟨0, hN⟩ ∧ y.2.2 = (⟨0, hN⟩, ⟨0, hN⟩) then 1 else 0)) =
      1 / (N : ℝ) * (1 / N) := by
    intro x
    rw [Finset.sum_eq_single (x.1, ⟨0, hN⟩, (⟨0, hN⟩, ⟨0, hN⟩))]
    · simp only [and_self, if_true, mul_one, map_mul, unifAmp_normSq, Fintype.card_fin]
    · intro y _ hy
      have : ¬ (y.1 = x.1 ∧ y.2.1 = ⟨0, hN⟩ ∧ y.2.2 = (⟨0, hN⟩, ⟨0, hN⟩)) := by
        rintro ⟨h1, h2, h3⟩; apply hy
        obtain ⟨y1, y2, y3⟩ := y; simp only at h1 h2 h3; rw [h1, h2, h3]
      rw [if_neg this, mul_zero, map_zero]
    · simp
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast; field_simp

lemma perm_WF (N : ℕ) (hN : 0 < N) : (permInv N hN).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsUnitVec
    exact perm_init N hN
  · intro i _
    exact one_mem _
  · intro i _
    exact one_mem _
  · intro i _
    unfold IsUnitaryMat
    by_cases hi : i = 0
    · have e : (permInv N hN).verify.U i = 1 := by subst hi; simp [permInv]; rfl
      rw [e]; exact one_mem _
    · exact blockB_unitary (α := Fin N) (dftInv N) (dftInv_mul_star N hN) _
        (fun r c => by simp [permInv, hi]; rfl)

end GW

/-- Theorem 5.15 (arXiv:2609.37467v1, p. 29). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (hN : 0 < N) (S T : ℕ),
      advQAI (permInv N hN) S T ≤ C * ((S : ℝ) * (T + 1) + ((T : ℝ) + 1) ^ 2) / N := by
  obtain ⟨C0, hC0, h0⟩ := lemma_5_14
  refine ⟨2 * Real.sqrt 2 * C0, by positivity, ?_⟩
  intro N hN S T
  have hG := GW.perm_WF N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := corollary_3_6 (BaseModel.qrpm N hN) (permInv N hN) hG S T
  have hP : ((2 * S * ((permInv N hN).TS + T + (permInv N hN).TV) : ℕ) : ℝ) =
      2 * ((S : ℝ) * (T + 1)) := by
    show ((2 * S * (0 + T + 1) : ℕ) : ℝ) = _
    push_cast; ring
  have h2 : opSup (BaseModel.qrpm N hN) (permInv N hN)
      (2 * S * ((permInv N hN).TS + T + (permInv N hN).TV)) T ≤
      C0 * (2 * ((S : ℝ) * (T + 1)) + ((T : ℝ) + 1) ^ 2) / N := by
    apply Real.sSup_le
    · rintro x ⟨A, _, _, alg, halg, rfl⟩
      have := (h0 N hN T A alg halg).2 (2 * S * ((permInv N hN).TS + T + (permInv N hN).TV))
      rw [hP] at this
      exact this.trans (min_le_right _ _)
    · positivity
  have h3 : C0 * (2 * ((S : ℝ) * (T + 1)) + ((T : ℝ) + 1) ^ 2) / N ≤
      2 * C0 * ((S : ℝ) * (T + 1) + ((T : ℝ) + 1) ^ 2) / N := by
    apply div_le_div_of_nonneg_right _ hNr.le
    have : 0 ≤ ((T : ℝ) + 1) ^ 2 := sq_nonneg _
    nlinarith
  calc _ ≤ _ := h1
    _ ≤ Real.sqrt 2 * (2 * C0 * ((S : ℝ) * (T + 1) + ((T : ℝ) + 1) ^ 2) / N) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt 2 * C0 * ((S : ℝ) * (T + 1) + ((T : ℝ) + 1) ^ 2) / N := by ring
