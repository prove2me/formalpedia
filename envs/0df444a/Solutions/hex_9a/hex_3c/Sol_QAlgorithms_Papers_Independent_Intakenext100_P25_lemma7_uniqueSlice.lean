-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P25.lemma7_uniqueSlice
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:57:44.469515+00:00
-- url     : https://prove2.me/submissions/f3b077f3-ab22-4fb0-abf1-b2f21a99229a

import Definitions.hex_97.hex_10.Def_QAlgorithms_Papers_Independent_Intakenext100_P25

noncomputable section

open scoped ENNReal BigOperators

open QAlgorithms.Papers.Independent.Intakenext100.P25

open QAlgorithms.RealRegisters (Hilbert)

section L7

variable {K : Type*} [Countable K]

lemma l7_sum (z : Hilbert (ℕ × K)) : Summable (fun i : ℕ × K => ‖z i‖ ^ 2) := by
  have := (memℓp_gen_iff (p := (2 : ENNReal)) (by norm_num)).1 z.2
  simpa using this

lemma l7_row_mem (z : Hilbert (ℕ × K)) (b : ℕ) :
    Memℓp (fun e : K => z (b, e)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have := (l7_sum z).comp_injective (i := fun e : K => (b, e)) (fun e1 e2 h => (Prod.mk.inj h).2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact this

def l7_row (z : Hilbert (ℕ × K)) (b : ℕ) : Hilbert K := ⟨fun e => z (b, e), l7_row_mem z b⟩

lemma l7_row_norm (z : Hilbert (ℕ × K)) (b : ℕ) :
    ‖l7_row z b‖ ^ 2 = ∑' e : K, ‖z (b, e)‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) (l7_row z b)
  simpa [l7_row] using this

lemma l7_norm (z : Hilbert (ℕ × K)) : ‖z‖ ^ 2 = ∑' i : ℕ × K, ‖z i‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) z
  simpa using this

def l7_fun (tau : Hilbert K) (z : Hilbert (ℕ × K)) (b : ℕ) : ℂ := inner ℂ tau (l7_row z b)

lemma l7_fun_eq (tau : Hilbert K) (z : Hilbert (ℕ × K)) (b : ℕ) :
    l7_fun tau z b = ∑' e : K, star (tau e) * z (b, e) := by
  unfold l7_fun
  rw [lp.inner_eq_tsum]
  refine tsum_congr (fun e => ?_)
  simp [l7_row, mul_comm]

lemma l7_fun_bound (tau : Hilbert K) (htau : ‖tau‖ = 1) (z : Hilbert (ℕ × K)) (b : ℕ) :
    ‖l7_fun tau z b‖ ^ 2 ≤ ∑' e : K, ‖z (b, e)‖ ^ 2 := by
  rw [← l7_row_norm]
  have h := norm_inner_le_norm (𝕜 := ℂ) tau (l7_row z b)
  rw [htau, one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma l7_fun_mem (tau : Hilbert K) (htau : ‖tau‖ = 1) (z : Hilbert (ℕ × K)) :
    Memℓp (l7_fun tau z) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs : Summable fun b : ℕ => ∑' e : K, ‖z (b, e)‖ ^ 2 := (l7_sum z).prod
  simpa using Summable.of_nonneg_of_le (fun b => by positivity) (l7_fun_bound tau htau z) hs

def l7_slice (tau : Hilbert K) (htau : ‖tau‖ = 1) : Hilbert (ℕ × K) →ₗ[ℂ] Hilbert ℕ where
  toFun z := ⟨l7_fun tau z, l7_fun_mem tau htau z⟩
  map_add' z1 z2 := by
    ext b
    have : l7_row (z1 + z2) b = l7_row z1 b + l7_row z2 b := rfl
    show l7_fun tau (z1 + z2) b = l7_fun tau z1 b + l7_fun tau z2 b
    simp only [l7_fun, this, inner_add_right]
  map_smul' c z := by
    ext b
    have : l7_row (c • z) b = c • l7_row z b := rfl
    show l7_fun tau (c • z) b = c * l7_fun tau z b
    simp only [l7_fun, this, inner_smul_right]

lemma l7_slice_apply (tau : Hilbert K) (htau : ‖tau‖ = 1) (z : Hilbert (ℕ × K)) (b : ℕ) :
    l7_slice tau htau z b = ∑' e : K, star (tau e) * z (b, e) := l7_fun_eq tau z b

lemma l7_slice_norm (tau : Hilbert K) (htau : ‖tau‖ = 1) (z : Hilbert (ℕ × K)) :
    ‖l7_slice tau htau z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), l7_norm z,
    (l7_sum z).tsum_prod]
  have hn := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) (l7_slice tau htau z)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  rw [hn]
  have hs : Summable fun b : ℕ => ∑' e : K, ‖z (b, e)‖ ^ 2 := (l7_sum z).prod
  refine (Summable.tsum_le_tsum (fun b => ?_) ?_ hs)
  · exact l7_fun_bound tau htau z b
  · have := (l7_fun_mem tau htau z)
    rw [memℓp_gen_iff (by norm_num)] at this
    simpa [l7_slice] using this

lemma l7_tensorBra (tau : Hilbert K) (htau : ‖tau‖ = 1) (psi : Hilbert ℕ) (z : Hilbert (ℕ × K)) :
    tensorBra psi tau z = inner ℂ psi (l7_slice tau htau z) := by
  unfold tensorBra
  rw [lp.inner_eq_tsum]
  refine tsum_congr (fun b => ?_)
  have : inner ℂ (psi b) ((l7_slice tau htau z) b) = star (psi b) * (l7_slice tau htau z) b := by
    simp [mul_comm]
  rw [this, l7_slice_apply, ← tsum_mul_left]
  refine tsum_congr (fun e => ?_)
  rw [star_mul]; ring

end L7

theorem solution {K : Type*} [Countable K]
    (G : EnergyObservable) (V : G.root.domain →ₗ[ℂ] Hilbert (ℕ × K))
    (hV : RelativelyBounded G V) (tau : Hilbert K) (htau : ‖tau‖ = 1) :
    ∃! W : G.root.domain →ₗ[ℂ] Hilbert ℕ,
      RelativelyBounded G W ∧
      (∀ E : ℝ, 0 < E → operatorEnergyNorm G W E ≤ operatorEnergyNorm G V E) ∧
      (∀ (x : G.root.domain) (psi : Hilbert ℕ),
        tensorBra psi tau (V x) = inner ℂ psi (W x)) := by
  refine ⟨(l7_slice tau htau).comp V, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := hV
    refine ⟨a, ha, b, hb, fun x => le_trans ?_ (h x)⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (l7_slice_norm tau htau (V x)) 2
  · intro E _
    unfold operatorEnergyNorm
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    unfold operatorEnergyMass
    refine iSup_mono (fun u => ?_)
    refine ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (l7_slice_norm tau htau (V (u.val n))) 2
  · intro x psi
    exact l7_tensorBra tau htau psi (V x)
  · rintro W' ⟨-, -, h3⟩
    ext x b
    have key : ∀ psi : Hilbert ℕ, inner ℂ psi (W' x) = inner ℂ psi (((l7_slice tau htau).comp V) x) := by
      intro psi
      rw [← h3 x psi, l7_tensorBra tau htau psi (V x)]
      rfl
    have h : inner ℂ (W' x - ((l7_slice tau htau).comp V) x)
        (W' x - ((l7_slice tau htau).comp V) x) = 0 := by
      rw [inner_sub_right, key, sub_self]
    have h2 := inner_self_eq_zero.1 h
    rw [sub_eq_zero] at h2
    rw [h2]

end
