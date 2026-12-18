-- Prove2me | solution 1 for RenyiNonaddAllP.renyi_ranges_eq_68_69
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:38:24.961534+00:00
-- url     : https://prove2.me/submissions/55508bbc-bdf6-44f4-ab5a-53453788ad32
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate
import Theorems.hex_8b.hex_85.Thm_RenyiNonaddAllP_theorem_V_1

open RenyiNonaddAllP
open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

namespace RR

/-- (68): the integral form of `B_{p,r}(γ)/(pγ)`. -/
lemma partb (r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : 0 < p) (γ : ℝ) (hγ : 0 < γ) :
    Bpr p r γ / (p * γ) = (1 / (γ / (r : ℝ) ^ 2)) *
      ∫ s in (1 : ℝ)..(1 + γ / (r : ℝ) ^ 2), (1 + γ / (r : ℝ) ^ 2 - s) * s ^ (p - 2) := by
  set R : ℝ := (r : ℝ) ^ 2 with hRdef
  have hR : 0 < R := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  set x : ℝ := 1 + γ / R with hxdef
  have hx1 : 1 < x := by
    have : 0 < γ / R := by positivity
    linarith
  have hx0 : 0 < x := by linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 x := by
    rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith
  have hpos : ∀ s ∈ Set.uIcc (1 : ℝ) x, 0 < s := by
    intro s hs
    rw [Set.uIcc_of_le hx1.le] at hs
    linarith [hs.1]
  have hsplit : ∫ s in (1 : ℝ)..x, (x - s) * s ^ (p - 2) =
      x * (∫ s in (1 : ℝ)..x, s ^ (p - 2)) - ∫ s in (1 : ℝ)..x, s ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro s hs
      have hs0 := hpos s hs
      have : s ^ (p - 1) = s ^ (p - 2) * s := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
      simp only
      rw [this]; ring
    · exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul x
    · exact intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  rw [hsplit]
  have hγR : γ / R = x - 1 := by rw [hxdef]; ring
  by_cases hp1 : p = 1
  · subst hp1
    have e1 : ∫ s in (1 : ℝ)..x, s ^ ((1 : ℝ) - 2) = Real.log x := by
      have : ∀ s : ℝ, s ^ ((1 : ℝ) - 2) = s⁻¹ := by
        intro s; rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      simp_rw [this]
      rw [integral_inv_of_pos (by norm_num) hx0, div_one]
    have e2 : ∫ s in (1 : ℝ)..x, s ^ ((1 : ℝ) - 1) = x - 1 := by
      simp
    rw [e1, e2]
    unfold Bpr
    rw [if_pos rfl]
    rw [← hxdef, hγR]
    have hx1' : x - 1 ≠ 0 := by linarith
    have hγ' : γ = R * (x - 1) := by rw [← hγR]; field_simp
    rw [hγ']
    field_simp
    ring
  · have e1 : ∫ s in (1 : ℝ)..x, s ^ (p - 2) = (x ^ (p - 1) - 1) / (p - 1) := by
      rw [integral_rpow (Or.inr ⟨by intro h; apply hp1; linarith, h0⟩)]
      rw [show p - 2 + 1 = p - 1 by ring, Real.one_rpow]
    have e2 : ∫ s in (1 : ℝ)..x, s ^ (p - 1) = (x ^ p - 1) / p := by
      rw [integral_rpow (Or.inl (by linarith))]
      rw [show p - 1 + 1 = p by ring, Real.one_rpow]
    rw [e1, e2, Real.rpow_sub_one hx0.ne']
    unfold Bpr
    rw [if_neg hp1]
    rw [← hxdef, hγR]
    have hx1' : x - 1 ≠ 0 := by linarith
    have hγ' : γ = R * (x - 1) := by rw [← hγR]; field_simp
    have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    have hp1'' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
    rw [hγ']
    field_simp
    ring

lemma Q_nonneg (p : ℝ) (hp : 0 ≤ p) (y : ℝ) (hy : 1 < y) : 0 ≤ (y ^ p - 1) / (y - 1) := by
  apply div_nonneg _ (by linarith)
  have := Real.one_le_rpow hy.le hp
  linarith

lemma Q_tendsto_zero (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun y : ℝ => (y ^ p - 1) / (y - 1)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun y : ℝ => 2 * y ^ (-(1 - p))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).const_mul 2
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
  · filter_upwards [eventually_gt_atTop 1] with y hy
    exact Q_nonneg p hp.le y hy
  · filter_upwards [eventually_ge_atTop 2] with y hy
    have hy0 : 0 < y := by linarith
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy0 p
    have e : y ^ (-(1 - p)) = y ^ p / y := by
      rw [show -(1 - p) = p - 1 by ring, Real.rpow_sub_one hy0.ne']
    rw [e, div_le_iff₀ (by linarith)]
    have : y ^ p - 1 ≤ y ^ p := by linarith
    have h3 : 2 * (y ^ p / y) * (y - 1) = y ^ p * (2 * (y - 1) / y) := by field_simp
    rw [h3]
    have h4 : 1 ≤ 2 * (y - 1) / y := by rw [le_div_iff₀ hy0]; linarith
    nlinarith

lemma Q_tendsto_top (p : ℝ) (hp1 : 1 < p) :
    Tendsto (fun y : ℝ => (y ^ p - 1) / (y - 1)) atTop atTop := by
  have h1 : Tendsto (fun y : ℝ => y ^ (p - 1) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_rpow_atTop (by linarith))
  apply tendsto_atTop_mono' _ _ h1
  filter_upwards [eventually_ge_atTop 2] with y hy
  have hy0 : 0 < y := by linarith
  have hyp : 1 ≤ y ^ p := Real.one_le_rpow (by linarith) (by linarith)
  have e : y ^ (p - 1) = y ^ p / y := Real.rpow_sub_one hy0.ne' p
  rw [e]
  have h2 : (y ^ p - 1) / y ≤ (y ^ p - 1) / (y - 1) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have h3 : y ^ p / y - 1 ≤ (y ^ p - 1) / y := by
    rw [sub_div]
    have : 1 / y ≤ 1 := by rw [div_le_one hy0]; linarith
    linarith
  linarith

lemma ratio_eq (r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : 0 < p) (hp1 : p ≠ 1) (γ : ℝ) (hγ : 0 < γ) :
    Bpr p r γ / (p * γ) = 1 / (1 - p) -
      ((1 + γ / (r : ℝ) ^ 2) ^ p - 1) / ((1 + γ / (r : ℝ) ^ 2) - 1) / ((1 - p) * p) := by
  have hR : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  unfold Bpr
  rw [if_neg hp1]
  have hp1'' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have e : 1 + γ / (r : ℝ) ^ 2 - 1 = γ / (r : ℝ) ^ 2 := by ring
  rw [e]
  field_simp

lemma y_tendsto (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun γ : ℝ => 1 + γ / (r : ℝ) ^ 2) atTop atTop := by
  have hR : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hR)

lemma partc (r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun γ : ℝ => Bpr p r γ / (p * γ)) atTop (𝓝 (1 / (1 - p))) := by
  have hQ := (Q_tendsto_zero p hp hp1).comp (y_tendsto r hr)
  have h1 : Tendsto (fun γ : ℝ => 1 / (1 - p) -
      ((1 + γ / (r : ℝ) ^ 2) ^ p - 1) / ((1 + γ / (r : ℝ) ^ 2) - 1) / ((1 - p) * p)) atTop
      (𝓝 (1 / (1 - p) - 0 / ((1 - p) * p))) :=
    tendsto_const_nhds.sub (hQ.div_const _)
  rw [zero_div, sub_zero] at h1
  apply h1.congr'
  filter_upwards [eventually_gt_atTop 0] with γ hγ
  rw [ratio_eq r hr p hp hp1.ne γ hγ]

lemma partd (r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun γ : ℝ => Bpr p r γ / (p * γ)) atTop atTop := by
  have hR : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · subst hp1
    have hl : Tendsto (fun γ : ℝ => Real.log (1 + γ / (r : ℝ) ^ 2) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp (y_tendsto r hr))
    apply tendsto_atTop_mono' _ _ hl
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    unfold Bpr
    rw [if_pos rfl, one_mul]
    have hy : 1 ≤ 1 + γ / (r : ℝ) ^ 2 := by
      have : 0 ≤ γ / (r : ℝ) ^ 2 := by positivity
      linarith
    have hlog : 0 ≤ Real.log (1 + γ / (r : ℝ) ^ 2) := Real.log_nonneg hy
    rw [le_div_iff₀ hγ]
    nlinarith [mul_nonneg hR.le hlog]
  · have hQ := (Q_tendsto_top p hp1).comp (y_tendsto r hr)
    have h1 : Tendsto (fun γ : ℝ =>
        (((1 + γ / (r : ℝ) ^ 2) ^ p - 1) / ((1 + γ / (r : ℝ) ^ 2) - 1) - p) / ((p - 1) * p))
        atTop atTop :=
      (tendsto_atTop_add_const_right _ _ hQ).atTop_div_const (by nlinarith)
    apply h1.congr'
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    rw [ratio_eq r hr p (by linarith) hp1.ne' γ hγ]
    have hp1' : p - 1 ≠ 0 := by linarith
    have hp1'' : 1 - p ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    field_simp
    ring

lemma parte (r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : max (1 - (r : ℝ) / 4) 0 < p) :
    ∀ᶠ γ in atTop, 4 * p * γ / (r : ℝ) < Bpr p r γ := by
  have hp0 : 0 < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hpr : 1 - (r : ℝ) / 4 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hev : ∀ᶠ γ in atTop, 4 / (r : ℝ) < Bpr p r γ / (p * γ) := by
    by_cases hp1 : p < 1
    · have hlim : 4 / (r : ℝ) < 1 / (1 - p) := by
        rw [div_lt_div_iff₀ hr0 (by linarith)]
        linarith
      exact (partc r hr p hp0 hp1).eventually (lt_mem_nhds hlim)
    · push Not at hp1
      exact (partd r hr p hp1).eventually_gt_atTop _
  filter_upwards [hev, eventually_gt_atTop 0] with γ h hγ
  rw [lt_div_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ hr0]
  have : 4 / (r : ℝ) * (p * γ) * r = 4 * p * γ := by field_simp
  nlinarith

lemma spec_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℂ) :
    spec (SuperaddPerm.conjMat Y) = spec Y := by
  unfold spec SuperaddPerm.conjMat
  rw [Matrix.charpoly_map Y (starRingEnd ℂ)]
  have hc : Y.charpoly.roots.card = Y.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree (RingHom.injective _) hc,
    Multiset.map_map]
  congr 1

lemma renyi_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (Y : Matrix ι ι ℂ) :
    renyi p (SuperaddPerm.conjMat Y) = renyi p Y := by
  unfold renyi; rw [spec_conj]

lemma conjMat_conjMat {ι : Type*} (Y : Matrix ι ι ℂ) :
    SuperaddPerm.conjMat (SuperaddPerm.conjMat Y) = Y := by
  ext i j; simp [SuperaddPerm.conjMat]

lemma density_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (hρ : SuperaddPerm.IsDensity ρ) : SuperaddPerm.IsDensity (SuperaddPerm.conjMat ρ) := by
  have hH := hρ.1.1
  have e : SuperaddPerm.conjMat ρ = ρᵀ := by
    ext i j
    simp only [SuperaddPerm.conjMat, Matrix.map_apply, Matrix.transpose_apply]
    have := hH.apply j i
    rw [← this]
    simp
  rw [e]
  exact ⟨hρ.1.transpose, by rw [Matrix.trace_transpose]; exact hρ.2⟩

lemma Smin_conjChan {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (p : ℝ)
    (Φ : Matrix A A ℂ → Matrix B B ℂ) : Smin p (conjChan Φ) = Smin p Φ := by
  unfold Smin
  congr 1
  ext x
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨SuperaddPerm.conjMat ρ, density_conj ρ hρ, ?_⟩
    simp only [conjChan, renyi_conj]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨SuperaddPerm.conjMat σ, density_conj σ hσ, ?_⟩
    simp only [conjChan, conjMat_conjMat, renyi_conj]

lemma Smin_lt {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (p : ℝ)
    (Φ : Matrix A A ℂ → Matrix B B ℂ) (ρ : Matrix A A ℂ) (hρ : SuperaddPerm.IsDensity ρ)
    (c : ℝ) (hc : 0 < c) (h : renyi p (Φ ρ) < c) : Smin p Φ < c := by
  unfold Smin
  by_cases hb : BddBelow ((fun ρ => renyi p (Φ ρ)) '' {ρ | SuperaddPerm.IsDensity ρ})
  · exact lt_of_le_of_lt (csInf_le hb ⟨ρ, hρ, rfl⟩) h
  · rw [Real.sInf_of_not_bddBelow hb]; exact hc

lemma trace_maxEnt (n : ℕ) (hn : 1 ≤ n) : (SuperaddPerm.maxEnt (Fin n)).trace = 1 := by
  have hk0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Matrix.trace, Matrix.diag, SuperaddPerm.maxEnt, Fintype.card_fin, and_self]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma maxEnt_density (n : ℕ) (hn : 1 ≤ n) : SuperaddPerm.IsDensity (SuperaddPerm.maxEnt (Fin n)) := by
  refine ⟨?_, trace_maxEnt n hn⟩
  set w : Fin n × Fin n → ℂ := fun a => if a.1 = a.2 then 1 else 0
  have h : SuperaddPerm.maxEnt (Fin n) = ((n : ℂ))⁻¹ • Matrix.vecMulVec w (star w) := by
    ext a b
    simp only [SuperaddPerm.maxEnt, Fintype.card_fin, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, w, smul_eq_mul]
    split_ifs <;> simp_all
  rw [h]
  apply (Matrix.posSemidef_vecMulVec_self_star w).smul
  have : ((n : ℂ))⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.zero_le_real]
  positivity

lemma choose_ge_two (k r : ℕ) (hr : 1 ≤ r) (hrk : r < k) : 2 ≤ k.choose r := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.choose_succ_succ]
  have h1 := Nat.choose_pos (show r' ≤ k' by omega)
  have h2 : 0 < k'.choose r'.succ := Nat.choose_pos (show r'.succ ≤ k' by omega)
  omega

lemma parta (r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : 0 < p) (γ : ℝ) (hγ : 0 < γ)
    (hB : 4 * p * γ / (r : ℝ) < Bpr p r γ) :
    ∀ᶠ k in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : HaarProjSeq Ω μ k (1 / (1 + γ))), M.Indep →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        Smin p (QFairEx.kronMap (Theta k r (M.P n ω)) (conjChan (Theta k r (M.P n ω)))) <
          Smin p (Theta k r (M.P n ω)) + Smin p (conjChan (Theta k r (M.P n ω))) := by
  have ht0 : 0 < 1 / (1 + γ) := by positivity
  have ht1 : 1 / (1 + γ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hγt : (1 - 1 / (1 + γ)) / (1 / (1 + γ)) = γ := by field_simp; ring
  obtain ⟨L₁, L₂, hmodel, hL1, hL2⟩ := RenyiNonaddAllP.theorem_V_1 r hr (1 / (1 + γ)) ht0 ht1 p hp
  rw [hγt] at hL1 hL2
  set c := Bpr p r γ - 4 * p * γ / (r : ℝ) with hcdef
  have hc : 0 < c := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 := hL1.def (show 0 < c / 8 by positivity)
  have e2 := hL2.def (show 0 < c / 8 by positivity)
  have hsq : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ k : ℕ in atTop, (2 * p * γ / (r : ℝ) + c / 8) * ((k : ℝ) ^ 2)⁻¹ < Real.log 2 := by
    have : Tendsto (fun k : ℕ => (2 * p * γ / (r : ℝ) + c / 8) * ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hsq).const_mul (2 * p * γ / (r : ℝ) + c / 8)
      simpa using this
    exact this.eventually (gt_mem_nhds (Real.log_pos (by norm_num)))
  have hkt : ∀ᶠ k : ℕ in atTop, 1 < (k : ℝ) ^ 2 * (1 / (1 + γ)) :=
    (hsq.atTop_mul_const ht0).eventually_gt_atTop 1
  filter_upwards [e1, e2, hsmall, hkt, eventually_gt_atTop r] with k hk1 hk2 hk3 hk4 hk5
  intro Ω _ μ _ M hM
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set a : ℝ := ((k : ℝ) ^ 2)⁻¹ with hadef
  have ha : 0 < a := by positivity
  have hnorm : ‖(k : ℝ) ^ (-2 : ℝ)‖ = a := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hkpos _), Real.rpow_neg hkpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hk2r : 2 * p * γ / ((r : ℝ) * (k : ℝ) ^ 2) = 2 * p * γ / (r : ℝ) * a := by
    rw [hadef]; field_simp
  have hkB : Bpr p r γ / (k : ℝ) ^ 2 = Bpr p r γ * a := by rw [hadef]; field_simp
  rw [hnorm, Real.norm_eq_abs, abs_le, hk2r] at hk1
  rw [hnorm, Real.norm_eq_abs, abs_le, hkB] at hk2
  have hC2 : (2 : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast choose_ge_two k r hr hk5
  have hlogC : Real.log 2 ≤ Real.log (k.choose r : ℝ) := Real.log_le_log (by norm_num) hC2
  set D := 2 * L₁ k - L₂ k with hDdef
  have hD : 0 < D := by
    have h4 : 0 < (c - 3 * (c / 8)) * a := mul_pos (by linarith) ha
    have h5 : Bpr p r γ * a - 2 * (2 * p * γ / (r : ℝ) * a) = c * a := by
      rw [hcdef]; ring
    nlinarith [hk1.1, hk1.2, hk2.1, hk2.2]
  have hL1pos : 0 < L₁ k := by
    have : (2 * p * γ / (r : ℝ) + c / 8) * a = 2 * p * γ / (r : ℝ) * a + c / 8 * a := by ring
    nlinarith [hk1.1]
  have hmod := hmodel k hk5.le hk4 Ω μ M hM
  filter_upwards [hmod] with ω hω
  obtain ⟨h1, h2⟩ := hω
  set η := min (D / 4) (L₁ k / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηD : η ≤ D / 4 := min_le_left _ _
  have hηL : η ≤ L₁ k / 2 := min_le_right _ _
  have ev1 := h1.eventually (lt_mem_nhds (show L₁ k - η < L₁ k by linarith))
  have ev2 := h2.eventually (gt_mem_nhds (show L₂ k < L₂ k + η by linarith))
  filter_upwards [ev1, ev2, eventually_ge_atTop 1] with n hn1 hn2 hn3
  rw [Smin_conjChan]
  apply Smin_lt p _ (SuperaddPerm.maxEnt (Fin n)) (maxEnt_density n hn3) _ (by linarith)
  linarith

end RR

open RR in
theorem solution :
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 0 < p → ∀ γ : ℝ, 0 < γ → 4 * p * γ / (r : ℝ) < Bpr p r γ →
      ∀ᶠ k in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (M : HaarProjSeq Ω μ k (1 / (1 + γ))), M.Indep →
        ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
          Smin p (QFairEx.kronMap (Theta k r (M.P n ω)) (conjChan (Theta k r (M.P n ω)))) <
            Smin p (Theta k r (M.P n ω)) + Smin p (conjChan (Theta k r (M.P n ω)))) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 0 < p → ∀ γ : ℝ, 0 < γ →
      Bpr p r γ / (p * γ) = (1 / (γ / (r : ℝ) ^ 2)) *
        ∫ s in (1 : ℝ)..(1 + γ / (r : ℝ) ^ 2), (1 + γ / (r : ℝ) ^ 2 - s) * s ^ (p - 2)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 0 < p → p < 1 →
      Tendsto (fun γ : ℝ => Bpr p r γ / (p * γ)) atTop (𝓝 (1 / (1 - p)))) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun γ : ℝ => Bpr p r γ / (p * γ)) atTop atTop) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, max (1 - (r : ℝ) / 4) 0 < p →
      ∀ᶠ γ in atTop, 4 * p * γ / (r : ℝ) < Bpr p r γ) :=
  ⟨parta, partb, partc, partd, parte⟩
