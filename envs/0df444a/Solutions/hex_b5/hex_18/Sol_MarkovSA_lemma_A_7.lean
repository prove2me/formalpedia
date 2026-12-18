-- Prove2me | solution 1 for MarkovSA.lemma_A_7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T06:12:54.002268+00:00
-- url     : https://prove2.me/submissions/c7f36d32-1a29-42f7-99c9-6f6501126b8f

import Mathlib
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_21.hex_7c.Def_MarkovSA_Assumption23
import Definitions.hex_21.hex_fb.Def_MarkovSA_IsSmoothingData
import Definitions.hex_3f.hex_b2.Def_MarkovSA_phi1
import Definitions.hex_7a.hex_de.Def_MarkovSA_phi2
import Definitions.hex_ff.hex_78.Def_MarkovSA_phi3
import Definitions.hex_b6.hex_06.Def_MarkovSA_Aconst
import Definitions.hex_2f.hex_77.Def_MarkovSA_Admissible
import Definitions.hex_d0.hex_c7.Def_MarkovSA_Kidx
import Definitions.hex_19.hex_0d.Def_MarkovSA_winSum
open MeasureTheory

namespace MarkovSAGroup2

open Filter Finset
open scoped Topology
open MarkovSA MarkovMixing

/-! ### Part 1: Mixing-time bounds from `Assumption23` -/

lemma mixingTime_le_of_le {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {k : ℕ} {δ : ℝ}
    (hk : distStationary P μ k ≤ δ) : mixingTime P μ δ ≤ k :=
  Nat.sInf_le hk

lemma distStationary_mixingTime_le {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) : distStationary P μ (mixingTime P μ δ) ≤ δ := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hdec := hchain.2.2.2.2.2
  have ht : Tendsto (fun k : ℕ => C * σ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht).2 δ hδ).exists
  have hne : {t : ℕ | distStationary P μ t ≤ δ}.Nonempty := ⟨k, (hdec k).trans hk.le⟩
  exact Nat.sInf_mem hne

lemma mixingTime_antitone_on {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    mixingTime P μ δ₂ ≤ mixingTime P μ δ₁ :=
  mixingTime_le_of_le ((distStationary_mixingTime_le hchain hδ₁).trans hle)

lemma mixingTime_le_max_log {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) :
    (mixingTime P μ δ : ℝ) ≤ max 0 ((Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hdec := hchain.2.2.2.2.2
  have hlogσ : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div hσ0 hσ1)
  by_cases hδC : C ≤ δ
  · have h0 := mixingTime_le_of_le ((hdec 0).trans (by simpa using hδC))
    simp [Nat.eq_zero_of_le_zero h0]
  · push Not at hδC
    set x : ℝ := (Real.log (1 / δ) + Real.log C) / Real.log (1 / σ)
    have hx_pos : 0 < x := div_pos (by
      rw [← Real.log_mul (by positivity) hC.ne', one_div_mul_eq_div]
      exact Real.log_pos ((one_lt_div hδ).mpr hδC)) hlogσ
    have hk_le : mixingTime P μ δ ≤ ⌈x⌉₊ := by
      refine mixingTime_le_of_le ((hdec ⌈x⌉₊).trans ?_)
      have hmul := (div_le_iff₀ hlogσ).mp (Nat.le_ceil x)
      rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul
      have hexp := Real.exp_le_exp.mpr
        (show Real.log C + (⌈x⌉₊ : ℝ) * Real.log σ ≤ Real.log δ by linarith)
      rwa [Real.exp_add, Real.exp_log hC, Real.exp_nat_mul, Real.exp_log hσ0, Real.exp_log hδ]
        at hexp
    refine le_max_of_le_right
      ((Nat.cast_le.mpr hk_le).trans ((Nat.ceil_lt_add_one hx_pos.le).le.trans_eq ?_))
    rw [div_add_one hlogσ.ne', add_assoc, ← Real.log_mul hC.ne' (by positivity), mul_one_div]

lemma mixingTime_le_log_of_le_div {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) (hδC : δ ≤ C / σ) :
    (mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hrhs : 0 ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ) := by
    refine div_nonneg ?_ (Real.log_pos (one_lt_one_div hσ0 hσ1)).le
    rw [← Real.log_mul (by positivity) (by positivity), one_div_mul_eq_div]
    exact Real.log_nonneg ((one_le_div hδ).mpr hδC)
  exact (mixingTime_le_max_log hchain hδ).trans (max_eq_right hrhs).le

lemma tendsto_mul_mixingTime_nhdsGT_zero {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ) :
    Tendsto (fun δ : ℝ => δ * (mixingTime P μ δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  set g : ℝ → ℝ := fun δ => (-(δ * Real.log δ) + δ * Real.log (C / σ)) / Real.log (1 / σ)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hm := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hi := (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [g] using (hm.neg.add (hi.mul_const (Real.log (C / σ)))).div_const (Real.log (1 / σ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hC hσ0)] with δ ⟨hδ0, hδC⟩
    exact (mul_le_mul_of_nonneg_left (mixingTime_le_log_of_le_div hchain hδ0 hδC.le) hδ0.le).trans_eq
      (by simp only [g, one_div, Real.log_inv]; ring)

lemma half_le_distStationary_zero {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) {μ : 𝒴 → ℝ} (hμ : IsDist μ) :
    (1 / 2 : ℝ) ≤ distStationary P μ 0 := by
  have hsingle (y : 𝒴) : 1 - μ y ≤ tvDist (rowDist P 0 y) μ := by
    have hpow : rowDist P 0 y = fun z => if y = z then (1 : ℝ) else 0 := by
      ext z; simp [rowDist, pow_zero, Matrix.one_apply]
    have hbdd : BddAbove (Set.range fun A : Finset 𝒴 => |∑ x ∈ A, rowDist P 0 y x - ∑ x ∈ A, μ x|) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hle := le_ciSup hbdd {y}
    have hval : |∑ x ∈ ({y} : Finset 𝒴), rowDist P 0 y x - ∑ x ∈ ({y} : Finset 𝒴), μ x| = 1 - μ y := by
      simp only [Finset.sum_singleton, hpow, ↓reduceIte]
      have hμ_le : μ y ≤ 1 := by
        rw [← hμ.2]
        exact Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ y)
      exact abs_of_nonneg (sub_nonneg.mpr hμ_le)
    rw [hval] at hle
    exact hle
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne 𝒴
  have hpair : μ y₁ + μ y₂ ≤ 1 := by
    rw [← hμ.2, ← Finset.sum_pair hne]
    exact Finset.sum_le_univ_sum_of_nonneg hμ.1
  have hbdd_dist : BddAbove (Set.range fun x : 𝒴 => tvDist (rowDist P 0 x) μ) :=
    Set.Finite.bddAbove (Set.finite_range _)
  by_cases h1 : μ y₁ ≤ 1 / 2
  · exact (by linarith [hsingle y₁] : (1 / 2 : ℝ) ≤ _).trans (le_ciSup hbdd_dist y₁)
  · exact (by linarith [hsingle y₂] : (1 / 2 : ℝ) ≤ _).trans (le_ciSup hbdd_dist y₂)

lemma one_le_mixingTime {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) : 1 ≤ mixingTime P μ δ := by
  by_contra! hlt
  have h0 : mixingTime P μ δ = 0 := Nat.lt_one_iff.mp hlt
  have h1 := distStationary_mixingTime_le hchain hδ0
  rw [h0] at h1
  linarith [half_le_distStationary_zero P hchain.2.1.1]

lemma polyStep_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (ξ : ℝ) (k : ℕ) :
    0 < polyStep a h ξ k :=
  div_pos ha (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hh) ξ)

lemma polyStep_antitone {a h ξ : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hξ : 0 ≤ ξ) :
    Antitone (polyStep a h ξ) := fun k₁ k₂ hk => by
  have hk₁ : 0 < (k₁ : ℝ) + h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k₁) hh
  exact div_le_div_of_nonneg_left ha (Real.rpow_pos_of_pos hk₁ ξ)
    (Real.rpow_le_rpow hk₁.le (by linarith [(Nat.cast_le.mpr hk : (k₁ : ℝ) ≤ k₂)]) hξ)

lemma le_winSum_of_antitone {α : ℕ → ℝ} (hα0 : ∀ j, 0 ≤ α j) (hanti : Antitone α)
    {t k : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) : α k ≤ winSum α (k - t) k := by
  rw [winSum]
  exact (hanti (Nat.sub_le k 1)).trans
    (Finset.single_le_sum (fun j _ => hα0 j) (by rw [Finset.mem_Ico]; omega))

lemma winSum_le_mul_of_antitone {α : ℕ → ℝ} (hanti : Antitone α) {t k : ℕ} (htk : t ≤ k) :
    winSum α (k - t) k ≤ (t : ℝ) * α (k - t) := by
  rw [winSum]
  refine (Finset.sum_le_sum fun j hj => hanti (Finset.mem_Ico.mp hj).1).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self htk, nsmul_eq_mul]

lemma phi2_pos_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    0 < phi2 β ℓ u θ := by
  rw [phi2, phi1, sub_pos]
  have hlt : β ^ 2 < (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) := hsm.2.2.2.2.2
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hinv : (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) > 0 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) :=
    Real.sqrt_pos.mpr hinv
  have hmul : β ^ 2 * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) < 1 := by
    have h1 : 0 < (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) := hinv
    have h2 : (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) = 1 := by
      field_simp [(by positivity : 1 + θ * ℓ ^ 2 ≠ 0), (by positivity : 1 + θ * u ^ 2 ≠ 0)]
    nlinarith
  have hsq : (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hinv.le, one_pow]
    exact hmul
  rcases le_or_gt (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) 0 with hle | hgt
  · linarith
  · exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

lemma phi3_pos_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    0 < phi3 L ℓ u θ := by
  have hL : 0 < L := hsm.1.2.1
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  rw [phi3]
  positivity

lemma exists_polyStep_threshold {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {φ₂ φ₃ A : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hA : 0 < A)
    {a ξ : ℝ} (ha : 0 < a) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ hbar > 0, ∀ h ≥ hbar, Admissible P μ φ₂ φ₃ A a ξ h := by
  set M : ℝ := min (φ₂ / (φ₃ * A ^ 2)) (1 / (4 * A))
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  have hδ0 : Tendsto (fun u : ℝ => a / u ^ ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hξ0)
  have hδ_tend : Tendsto (fun u : ℝ => a / u ^ ξ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ0
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact div_pos ha (Real.rpow_pos_of_pos hu ξ))
  have hm_tend : Tendsto (fun δ : ℝ => max (δ * (mixingTime P μ δ : ℝ)) δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_mixingTime_nhdsGT_zero hchain).max
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
  obtain ⟨h_bar, h_ev⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp (hm_tend.comp hδ_tend)).2 (min (M / 2) (a / 2))
      (lt_min (half_pos hM) (half_pos ha))).and
      (((tendsto_order.mp hδ0).2 (1 / 2) (by norm_num)).and (eventually_ge_atTop (2 : ℝ))))
  let h0 : ℝ := if ξ < 1 then max (max h_bar 2) ((2 * ξ / (φ₂ * a)) ^ (1 / (1 - ξ)))
    else max h_bar 2
  have hh0_pos : 0 < h0 := by
    dsimp [h0]
    split_ifs <;> positivity
  refine ⟨h0, hh0_pos, fun h hh => ?_⟩
  have hge_hb : max h_bar 2 ≤ h := by
    dsimp [h0] at hh
    split_ifs at hh
    · exact (le_max_left _ _).trans hh
    · exact hh
  have hh_pos : 0 < h := by linarith [le_max_right h_bar 2]
  have hkey (k : ℕ) :
      polyStep a h ξ k * ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤
        min (M / 2) (a / 2) ∧
      ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤ ((k : ℝ) + h) / 2 := by
    obtain ⟨hlt, _, _⟩ := h_ev ((k : ℝ) + h)
      ((le_max_left h_bar 2).trans (hge_hb.trans (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    have hδ_pos : 0 < polyStep a h ξ k := polyStep_pos ha hh_pos ξ k
    have hprod : polyStep a h ξ k *
        ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤ min (M / 2) (a / 2) := by
      rw [Nat.cast_max, Nat.cast_one, mul_max_of_nonneg _ _ hδ_pos.le, mul_one]
      exact hlt.le
    have h1 := hprod.trans (min_le_right _ _)
    have hux : ((k : ℝ) + h) ^ ξ ≤ (k : ℝ) + h := by
      have hge2 : (2 : ℝ) ≤ (k : ℝ) + h := by
        linarith [le_max_right h_bar 2, Nat.cast_nonneg (α := ℝ) k]
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hξ1
    nth_rw 1 [polyStep] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) ξ)] at h1
    exact ⟨hprod, by nlinarith⟩
  have hratio (k t : ℕ) (ht_max : t ≤ max (mixingTime P μ (polyStep a h ξ k)) 1)
      (htk : t ≤ k) : polyStep a h ξ (k - t) ≤ 2 * polyStep a h ξ k := by
    have hu_pos : 0 < (k : ℝ) + h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hh_pos
    have hsub_ge : ((k : ℝ) + h) / 2 ≤ ((k - t : ℕ) : ℝ) + h := by
      rw [Nat.cast_sub htk]; linarith [(Nat.cast_le.mpr ht_max).trans (hkey k).2]
    refine (div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos (half_pos hu_pos) ξ)
      (Real.rpow_le_rpow (half_pos hu_pos).le hsub_ge hξ0.le)).trans ?_
    rw [Real.div_rpow hu_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div, mul_comm,
      mul_div_assoc, ← polyStep]
    refine mul_le_mul_of_nonneg_right ?_ (polyStep_pos ha hh_pos ξ k).le
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ1
  have hα0_lt : polyStep a h ξ 0 < 1 / 2 := by
    have h0_ev := (h_ev h ((le_max_left h_bar 2).trans hge_hb)).2.1
    simpa [polyStep] using h0_ev
  have ht1 : ∀ k, 1 ≤ stepMix P μ (polyStep a h ξ) k := fun k => by
    have hk_pos : 0 < polyStep a h ξ k := polyStep_pos ha hh_pos ξ k
    have hk_lt : polyStep a h ξ k < 1 / 2 :=
      (polyStep_antitone ha.le hh_pos hξ0.le (Nat.zero_le k)).trans_lt hα0_lt
    exact one_le_mixingTime hchain hk_pos hk_lt
  refine ⟨⟨polyStep_antitone ha.le hh_pos hξ0.le, fun k htk => ?_⟩, ht1,
    fun k htk => hratio k _ (le_max_left _ _) htk, fun hξ_lt => ?_⟩
  · set tm : ℕ := max (mixingTime P μ (polyStep a h ξ k)) 1
    have htk' : mixingTime P μ (polyStep a h ξ k) ≤ k := htk
    have htm_eq : tm = stepMix P μ (polyStep a h ξ) k := max_eq_left (ht1 k)
    have htm_le_k : tm ≤ k := by rw [htm_eq]; exact htk'
    have hkey1 : polyStep a h ξ k * (tm : ℝ) ≤ M / 2 := (hkey k).1.trans (min_le_left _ _)
    have hw : winSum (polyStep a h ξ) (k - tm) k ≤ M :=
      (winSum_le_mul_of_antitone (polyStep_antitone ha.le hh_pos hξ0.le) htm_le_k).trans
        ((mul_le_mul_of_nonneg_left (hratio k tm le_rfl htm_le_k) (Nat.cast_nonneg _)).trans
          (by linarith))
    rwa [htm_eq] at hw
  · dsimp [h0] at hh
    rw [if_pos hξ_lt] at hh
    exact (le_max_right _ _).trans hh

theorem thresholds_exist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β) :
    (∀ δ : ℝ, 0 < δ → δ ≤ C / σ →
      (MarkovMixing.mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) ∧
    (∃ αbar : ℝ, 0 < αbar ∧ αbar < 1 ∧ ∀ a : ℝ, 0 < a → a < αbar →
      a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) ∧
    (∀ a : ℝ, 0 < a → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ a : ℝ, 0 < a →
      ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h) := by
  have hφ₂ : 0 < phi2 β ℓ u θ := phi2_pos_of_smoothing hsm
  have hφ₃ : 0 < phi3 L ℓ u θ := phi3_pos_of_smoothing hsm
  have hA : 0 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  refine ⟨fun δ hδ0 hδC => mixingTime_le_log_of_le_div hchain hδ0 hδC, ?_,
    fun a ha => exists_polyStep_threshold hchain hφ₂ hφ₃ hA ha zero_lt_one le_rfl,
    fun ξ hξ0 hξ1 a ha => exists_polyStep_threshold hchain hφ₂ hφ₃ hA ha hξ0 hξ1.le⟩
  set M : ℝ := min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  obtain ⟨u0, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.mp (tendsto_mul_mixingTime_nhdsGT_zero hchain)).2 M hM)
  refine ⟨min u0 (1 / 2), lt_min hu0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun a ha0 ha => (hu ⟨ha0, ha.trans_le (min_le_left _ _)⟩).le⟩

/-! ### Part 2: Step-size Unrolling Bounds (`lemma_A_7` and `lemma_A_8`) -/

private lemma rpow_succ_div_bound {x r s c : ℝ} (hx : 0 < x) (hr0 : r ≠ 0)
    (hc : ∀ t ∈ Set.Icc x (x + 1), c ≤ s * t ^ (r - 1)) : c ≤ s * ((x + 1) ^ r - x ^ r) / r := by
  have hg t (ht : t ∈ Set.Icc x (x + 1)) :
      HasDerivAt (fun u => s * (u ^ r / r) - c * u) (s * t ^ (r - 1) - c) t :=
    ((((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : (t : ℝ) ≠ 0))).div_const
      r).congr_deriv (mul_div_cancel_left₀ _ hr0)).const_mul s).sub
      (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c))
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x (x + 1))
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hg t (interior_subset ht)).deriv]; linarith [hc t (interior_subset ht)])
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp at hm
  linarith [show s * ((x + 1) ^ r / r) - s * (x ^ r / r) = s * ((x + 1) ^ r - x ^ r) / r by ring]

private lemma log_succ_sub_le {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

private lemma inv_succ_le_log_sub {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  linarith [show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring]

private lemma prod_one_sub_le_exp_neg_sum {ι' : Type*} (s : Finset ι') {u : ι' → ℝ}
    (hu : ∀ j ∈ s, u j ≤ 1) : ∏ j ∈ s, (1 - u j) ≤ Real.exp (-∑ j ∈ s, u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-u a)])
      (ih fun j hj => hu j (mem_insert_of_mem hj))
      (prod_nonneg fun j hj => sub_nonneg.mpr (hu j (mem_insert_of_mem hj))) (Real.exp_pos _).le

private lemma sum_Ico_telescope (g : ℕ → ℝ) {K₀ k : ℕ} (hk : K₀ ≤ k) :
    ∑ i ∈ Ico K₀ k, (g (i + 1) - g i) = g k - g K₀ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ico_succ_top hm, ih]; ring

private lemma prod_one_sub_linear_Ico_pos {p h : ℝ} {K₀ k : ℕ} (hKh : 0 < (K₀ : ℝ) + h)
    (hp : 0 < p) (hk : K₀ ≤ k) (hle : ∀ j ∈ Ico K₀ k, p / ((j : ℝ) + h) ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - p / ((j : ℝ) + h)) ≤ (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ p := by
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hsum : Real.log ((k : ℝ) + h) - Real.log ((K₀ : ℝ) + h) ≤ ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) :=
    (sum_Ico_telescope (fun j : ℕ => Real.log ((j : ℝ) + h)) hk) ▸ sum_le_sum fun j hj => by
      simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using log_succ_sub_le
        (show 0 < (j : ℝ) + h by linarith [(Nat.cast_le.mpr (mem_Ico.mp hj).1 : (K₀ : ℝ) ≤ j)])
  have hmul : ∑ j ∈ Ico K₀ k, p / ((j : ℝ) + h) = p * ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => div_eq_mul_one_div p _
  refine (prod_one_sub_le_exp_neg_sum _ hle).trans ?_; rw [hmul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsum hp.le))).trans_eq (by
    rw [Real.rpow_def_of_pos (div_pos hKh hkh0), Real.log_div hKh.ne' hkh0.ne']; congr 1; ring)

private lemma sq_succ_add_div_le_four {h : ℝ} {i : ℕ} (hih : 1 ≤ (i : ℝ) + h) :
    (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ 4 :=
  (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
    ((div_le_iff₀ (zero_lt_one.trans_le hih)).mpr (show (i : ℝ) + 1 + h ≤ 2 * ((i : ℝ) + h) by
      linarith)) 2).trans_eq (by norm_num)

private lemma sum_linear_le_mul_sum_rpow {α₀ p h κ : ℝ} {K₀ k : ℕ} (hp : 0 < p)
    (hi_pos : ∀ i ∈ Ico K₀ k, 0 < (i : ℝ) + h)
    (hκ : ∀ i ∈ Ico K₀ k, (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ κ)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, p / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) * ∏ j ∈ Ico (i + 1) k, (1 - p / ((j : ℝ) + h)) ≤
      (κ * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) := by
  rw [mul_sum]; refine sum_le_sum fun i hi => ?_
  have hhi := hi_pos i hi; have hik := (mem_Ico.mp hi).2; have hi1 : 0 < (i : ℝ) + 1 + h := by
    linarith
  have hk0 : 0 < (k : ℝ) + h := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith
  have hp_le := prod_one_sub_linear_Ico_pos (K₀ := i + 1) (k := k) (by push_cast; linarith) hp hik
    fun j hj => hle j (Ico_subset_Ico_left (Nat.add_le_add_right (mem_Ico.mp hi).1 1) hj)
  rw [show ((i + 1 : ℕ) : ℝ) + h = (i : ℝ) + 1 + h by push_cast; ring,
    Real.div_rpow hi1.le hk0.le] at hp_le
  have hrp : ((i : ℝ) + 1 + h) ^ p / ((i : ℝ) + 1 + h) ^ 2 = ((i : ℝ) + 1 + h) ^ (p - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hi1]; push_cast; rfl
  have hsq : α₀ ^ 2 / ((i : ℝ) + h) ^ 2 * (((i : ℝ) + 1 + h) ^ p / ((k : ℝ) + h) ^ p) =
      (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 * (α₀ ^ 2 / ((k : ℝ) + h) ^ p) *
        ((i : ℝ) + 1 + h) ^ (p - 2) := by rw [← hrp]; field_simp [hhi.ne', hi1.ne']
  exact (mul_le_mul_of_nonneg_left hp_le (by positivity)).trans (hsq ▸
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ i hi)
      (div_nonneg (sq_nonneg α₀) (Real.rpow_nonneg hk0.le p)))
      (Real.rpow_nonneg hi1.le (p - 2))).trans_eq (by ring))

private lemma sum_rpow_sub_two_tel {p h c : ℝ} {K₀ k : ℕ} (hh : 0 < (K₀ : ℝ) + h + c) (hp_ne : p ≠ 1)
    (hk : K₀ ≤ k)
    (hcmp : ∀ i ∈ Ico K₀ k, ∀ t ∈ Set.Icc ((i : ℝ) + h + c) ((i : ℝ) + h + c + 1),
      ((i : ℝ) + 1 + h) ^ (p - 2) ≤ t ^ (p - 2)) :
    ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤
      (((k : ℝ) + h + c) ^ (p - 1) - ((K₀ : ℝ) + h + c) ^ (p - 1)) / (p - 1) := by
  have htel : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ ∑ i ∈ Ico K₀ k,
      ((((i + 1 : ℕ) : ℝ) + h + c) ^ (p - 1) - ((i : ℝ) + h + c) ^ (p - 1)) / (p - 1) :=
    sum_le_sum fun i hi => by
      have hi_le : (K₀ : ℝ) ≤ i := Nat.cast_le.mpr (mem_Ico.mp hi).1
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, one_mul, sub_div] using
        rpow_succ_div_bound (x := (i : ℝ) + h + c) (s := 1) (r := p - 1)
          (c := ((i : ℝ) + 1 + h) ^ (p - 2)) (by linarith)
          (sub_ne_zero.mpr hp_ne) fun t ht => by
            rw [one_mul, show p - 1 - 1 = p - 2 by ring]; exact hcmp i hi t ht
  simp_rw [div_eq_mul_inv] at htel
  rwa [← sum_mul, sum_Ico_telescope (fun i : ℕ => ((i : ℝ) + h + c) ^ (p - 1)) hk,
    ← div_eq_mul_inv] at htel

private lemma sum_linearStep_lt_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hKh : 1 ≤ (K₀ : ℝ) + h) (hp0 : 0 < φ₂ * α₀) (hp1 : φ₂ * α₀ < 1)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 / (1 - φ₂ * α₀)) / ((k : ℝ) + h) ^ (φ₂ * α₀) := by
  set p := φ₂ * α₀
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hK : ((K₀ : ℝ) + h) ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKh (by linarith)
  have hstep : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ 1 / (1 - p) := by
    have htel := sum_rpow_sub_two_tel (p := p) (h := h) (c := 0) (by linarith) hp1.ne hk
      fun i hi t ht => Real.rpow_le_rpow_of_nonpos
        (by linarith [ht.1, (Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
        (by linarith [ht.2]) (by linarith)
    simp only [add_zero] at htel
    refine htel.trans ?_
    rw [show (((k : ℝ) + h) ^ (p - 1) - ((K₀ : ℝ) + h) ^ (p - 1)) / (p - 1) =
        (((K₀ : ℝ) + h) ^ (p - 1) - ((k : ℝ) + h) ^ (p - 1)) / (1 - p) by
      field_simp [show 1 - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg hkh0.le (p - 1)]) (by linarith)
  exact (sum_linear_le_mul_sum_rpow hp0
    (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi => sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])) hle).trans
    ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))

private lemma sum_linearStep_eq_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hKh : 1 ≤ (K₀ : ℝ) + h)
    (hp1 : φ₂ * α₀ = 1) : ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 * Real.log ((k : ℝ) + h)) / ((k : ℝ) + h) := by
  have hlog : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ ((1 : ℝ) - 2) ≤ Real.log ((k : ℝ) + h) := by
    have htel := sum_le_sum fun i (hi : i ∈ Ico K₀ k) => show ((i : ℝ) + 1 + h) ^ ((1 : ℝ) - 2) ≤
        Real.log (((i + 1 : ℕ) : ℝ) + h) - Real.log ((i : ℝ) + h) by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← one_div]
      simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using inv_succ_le_log_sub
        (show 0 < (i : ℝ) + h by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    rw [sum_Ico_telescope (fun i : ℕ => Real.log ((i : ℝ) + h)) hk] at htel
    linarith [Real.log_nonneg hKh]
  have hj1 j (hj : j ∈ Ico (K₀ + 1) k) : 1 ≤ (j : ℝ) + h := by
    have : (K₀ : ℝ) + 1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    linarith
  simp_rw [hp1]
  refine (sum_linear_le_mul_sum_rpow (κ := 4) zero_lt_one
    (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi => sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)]))
    (fun j hj => div_le_one_of_le₀ (hj1 j hj) (by linarith [hj1 j hj]))).trans ?_
  rw [Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hlog (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg α₀))
    (by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]))).trans_eq (by ring)

private lemma sum_linearStep_Ioc_one_two_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hKh : 1 ≤ (K₀ : ℝ) + h) (hp1 : 1 < φ₂ * α₀) (hp2 : φ₂ * α₀ ≤ 2)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  set p := φ₂ * α₀
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hstep : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ ((k : ℝ) + h) ^ (p - 1) / (p - 1) := by
    have htel := sum_rpow_sub_two_tel (p := p) (h := h) (c := 0) (by linarith) hp1.ne' hk
      fun i hi t ht => Real.rpow_le_rpow_of_nonpos
        (by linarith [ht.1, (Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
        (by linarith [ht.2]) (by linarith)
    simp only [add_zero] at htel
    exact htel.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by linarith))
  refine (sum_linear_le_mul_sum_rpow (zero_lt_one.trans hp1)
    (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi => sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])) hle).trans
    ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_)
  rw [show (4 * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * (((k : ℝ) + h) ^ (p - 1) / (p - 1)) =
      (4 * α₀ ^ 2 / (p - 1)) * (((k : ℝ) + h) ^ (p - 1) / ((k : ℝ) + h) ^ p) by ring,
    ← Real.rpow_sub hkh0, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
  ring

private lemma sum_linearStep_gt_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hKh : 1 ≤ (K₀ : ℝ) + h) (hp1 : 1 < φ₂ * α₀)
    (hkh_le : φ₂ * α₀ / ((k : ℝ) + h) ≤ 1)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * Real.exp 1 * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  set p := φ₂ * α₀
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  rcases le_or_gt p 2 with hp2 | hp2
  · have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (sum_linearStep_Ioc_one_two_le hk hKh hp1 hp2 hle).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg α₀]) (by linarith)) hkh0.le)
  · have htel := (sum_rpow_sub_two_tel (p := p) (h := h) (c := 1) (by linarith) hp1.ne' hk
        fun i hi t ht => Real.rpow_le_rpow
          (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
          (by linarith [ht.1]) (by linarith)).trans (div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by linarith))
    have hexp : ((k : ℝ) + h + 1) ^ (p - 1) ≤ Real.exp 1 * ((k : ℝ) + h) ^ (p - 1) := by
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos hkh0 _), ← Real.div_rpow (by positivity) hkh0.le,
        Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hsub : ((k : ℝ) + h + 1) / ((k : ℝ) + h) - 1 = 1 / ((k : ℝ) + h) := by
        rw [div_sub_one hkh0.ne']; ring
      have hlog := (Real.log_le_sub_one_of_pos
        (show 0 < ((k : ℝ) + h + 1) / ((k : ℝ) + h) by positivity)).trans_eq hsub
      have hpm : (p - 1) / ((k : ℝ) + h) ≤ p / ((k : ℝ) + h) :=
        div_le_div_of_nonneg_right (by linarith) hkh0.le
      calc Real.log (((k : ℝ) + h + 1) / ((k : ℝ) + h)) * (p - 1)
          ≤ (1 / ((k : ℝ) + h)) * (p - 1) := mul_le_mul_of_nonneg_right hlog (by linarith)
        _ = (p - 1) / ((k : ℝ) + h) := by ring
        _ ≤ p / ((k : ℝ) + h) := hpm
        _ ≤ 1 := hkh_le
    refine (sum_linear_le_mul_sum_rpow (zero_lt_one.trans hp1)
      (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
      (fun i hi => sq_succ_add_div_le_four
        (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])) hle).trans
      ((mul_le_mul_of_nonneg_left (htel.trans (div_le_div_of_nonneg_right hexp (by linarith)))
        (by positivity)).trans_eq ?_)
    rw [show (4 * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * (Real.exp 1 * ((k : ℝ) + h) ^ (p - 1) / (p - 1))
        = (4 * Real.exp 1 * α₀ ^ 2 / (p - 1)) * (((k : ℝ) + h) ^ (p - 1) / ((k : ℝ) + h) ^ p) by
        ring, ← Real.rpow_sub hkh0, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
    ring

private lemma prod_one_sub_poly_le {φ₂ α₀ h ξ : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hh : 0 < h)
    (hξ : ξ ∈ Set.Ioo 0 1) (hp : 0 < φ₂ * α₀)
    (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - φ₂ * α₀ / ((j : ℝ) + h) ^ ξ) ≤
      Real.exp (-(φ₂ * α₀ / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have hsum : (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) ≤
      ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) ^ ξ := by
    rw [← sum_Ico_telescope (fun j : ℕ => ((j : ℝ) + h) ^ (1 - ξ)) hk, Finset.sum_div]
    refine sum_le_sum fun j _ => ?_
    have hj0 : 0 < (j : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hr := rpow_succ_div_bound (s := -1) (r := 1 - ξ) (c := -(((j : ℝ) + h) ^ (-ξ))) hj0
      h1ξ.ne' fun t ht => by
        rw [show 1 - ξ - 1 = -ξ by ring, neg_one_mul]
        exact neg_le_neg (Real.rpow_le_rpow_of_nonpos hj0 ht.1 (by linarith [hξ.1]))
    rw [show -1 * (((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) =
        -((((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ)) by ring,
      Real.rpow_neg hj0.le, ← one_div] at hr
    simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using
      show (((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) ≤
        1 / ((j : ℝ) + h) ^ ξ by linarith
  have hmul : ∑ j ∈ Ico K₀ k, (φ₂ * α₀) / ((j : ℝ) + h) ^ ξ =
      (φ₂ * α₀) * ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) ^ ξ := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
  refine (prod_one_sub_le_exp_neg_sum _ hle).trans ?_; rw [hmul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsum hp.le))).trans_eq
    (by congr 1; ring)

private lemma sum_polyStep_le {φ₂ α₀ h ξ : ℝ} {K₀ k : ℕ} (hφ₂ : 0 < φ₂) (hα₀ : 0 < α₀) (hh : 0 < h)
    (hξ : ξ ∈ Set.Ioo 0 1) (hh_th : (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)) ≤ h)
    (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h) ^ ξ) ≤
      (2 * α₀ / φ₂) / ((k : ℝ) + h) ^ ξ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2; rcases le_or_gt K₀ k with hk | hk
  · induction k, hk using Nat.le_induction with
    | base =>
      rw [Ico_self, sum_empty]
      exact div_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) ξ)
    | succ j hj₀ ih =>
      set x := (j : ℝ) + h; set x₁ := ((j + 1 : ℕ) : ℝ) + h
      have hx : 0 < x := by change 0 < (j : ℝ) + h; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hx₁ : 0 < x₁ := by change 0 < ((j + 1 : ℕ) : ℝ) + h; push_cast; linarith
      have hsplit : ∑ i ∈ Ico K₀ j, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ m₁ ∈ Ico (i + 1) (j + 1), (1 - φ₂ * α₀ / ((m₁ : ℝ) + h) ^ ξ) =
          (1 - φ₂ * α₀ / x ^ ξ) * ∑ i ∈ Ico K₀ j, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ m₁ ∈ Ico (i + 1) j, (1 - φ₂ * α₀ / ((m₁ : ℝ) + h) ^ ξ) := by
        rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
        rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_Ico.mp hi).2)]; ring
      change _ ≤ (2 * α₀ / φ₂) / x₁ ^ ξ
      rw [sum_Ico_succ_top hj₀, Ico_self, prod_empty, mul_one, hsplit]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih fun m hm => hle m (Ico_subset_Ico_right
        (Nat.le_succ j) hm)) (sub_nonneg.mpr (hle j (mem_Ico.mpr ⟨hj₀, Nat.lt_succ_self j⟩))))
        le_rfl).trans ?_
      have hratio : 1 - ξ / x ≤ (x / x₁) ^ ξ := by
        have hl := log_succ_sub_le hx
        rw [← Real.log_div (by positivity) hx.ne', ← neg_le_neg_iff, ← Real.log_inv, inv_div] at hl
        have hlog : -1 / x ≤ Real.log (x / x₁) := by
          simpa [x, x₁, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 h, neg_div] using hl
        rw [Real.rpow_def_of_pos (div_pos hx hx₁)]
        exact (by linarith [Real.add_one_le_exp (-(ξ / x))] : 1 - ξ / x ≤ Real.exp _).trans
          (Real.exp_le_exp.mpr ((show -(ξ / x) = (-1 / x) * ξ by ring).symm ▸
            mul_le_mul_of_nonneg_right hlog hξ.1.le))
      have hkey : ξ / x ≤ (φ₂ * α₀ / 2) / x ^ ξ := by
        have h0 : 0 ≤ 2 * ξ / (φ₂ * α₀) := by have := hξ.1; positivity
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hh_th h1ξ.le
        rw [← Real.rpow_mul h0, one_div_mul_cancel h1ξ.ne', Real.rpow_one] at hr
        have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hφ₂ hα₀)).mp
          (hr.trans (Real.rpow_le_rpow hh.le
            (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)) h1ξ.le)))
          (Real.rpow_nonneg hx.le ξ)
        rw [mul_assoc _ (φ₂ * α₀) _, mul_left_comm _ (φ₂ * α₀) _, ← Real.rpow_add hx,
          sub_add_cancel, Real.rpow_one, mul_comm] at hm
        rw [div_le_div_iff₀ hx (Real.rpow_pos_of_pos hx ξ)]; linarith
      have hne1 := (Real.rpow_pos_of_pos hx ξ).ne'; have hne2 := (Real.rpow_pos_of_pos hx₁ ξ).ne'
      rw [show (1 - φ₂ * α₀ / x ^ ξ) * ((2 * α₀ / φ₂) / x ^ ξ) + α₀ ^ 2 / x ^ (2 * ξ) =
          ((2 * α₀ / φ₂) / x ^ ξ) * (1 - (φ₂ * α₀ / 2) / x ^ ξ) by
        rw [mul_comm 2 ξ, Real.rpow_mul hx.le, Real.rpow_two]; field_simp [hφ₂.ne', hne1]; ring]
      refine (mul_le_mul_of_nonneg_left ((show 1 - (φ₂ * α₀ / 2) / x ^ ξ ≤ 1 - ξ / x by
        linarith).trans hratio) (div_nonneg (by positivity) (Real.rpow_nonneg hx.le _))).trans_eq
        ?_
      rw [Real.div_rpow hx.le hx₁.le]; field_simp [hφ₂.ne', hne1, hne2]
  · rw [Ico_eq_empty_of_le hk.le, sum_empty]
    exact div_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) ξ)

-- Common helper: for admissible `polyStep a h ξ`, `Kidx t` is attained and `φ₂ * α_j ≤ 1` for `j ≥ Kidx t`
private lemma phi2_lt_two_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    phi2 β ℓ u θ < 2 := by
  rw [phi2, phi1]
  have hlt : β ^ 2 < (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) := hsm.2.2.2.2.2
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hinv : (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) > 0 := by positivity
  have hmul : β ^ 2 * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) < 1 := by
    have h2 : (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) = 1 := by
      field_simp [(by positivity : 1 + θ * ℓ ^ 2 ≠ 0), (by positivity : 1 + θ * u ^ 2 ≠ 0)]
    nlinarith
  have hsq : (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hinv.le, one_pow]
    exact hmul
  have habs : |β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))| < 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  linarith [(abs_lt.mp habs).1]

private lemma Kidx_polyStep_props {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {φ₂ φ₃ A a ξ h : ℝ} (hφ₂ : 0 < φ₂) (hφ₂_le : φ₂ ≤ 2) (hA : 1 < A)
    (ha : 0 < a) (hh : 0 < h) (hξ : 0 < ξ)
    (hadm : Admissible P μ φ₂ φ₃ A a ξ h) :
    let t := stepMix P μ (polyStep a h ξ)
    (1 ≤ Kidx t) ∧
    (∀ j, Kidx t ≤ j → t j ≤ j) ∧
    (∀ j, Kidx t ≤ j → φ₂ * polyStep a h ξ j ≤ 1) ∧
    (∀ j, Kidx t ≤ j →
      polyStep a h ξ j * winSum (polyStep a h ξ) (j - t j) j ≤
        2 * (t j : ℝ) * (polyStep a h ξ j) ^ 2) := by
  intro t
  have hlogσ : 0 < Real.log (1 / σ) :=
    Real.log_pos (one_lt_one_div hchain.2.2.2.1 hchain.2.2.2.2.1)
  have hex_k : ∃ k : ℕ, t k ≤ k := by
    have ht1 : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + h) / (k : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-h) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := h)))).congr fun _ => by simp
    have hlim : Tendsto (fun k : ℕ => ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
        (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa using (ht1.const_mul (ξ / Real.log (1 / σ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨k, hlt1, hk1⟩ :=
      (((tendsto_order.mp hlim).2 1 zero_lt_one).and (eventually_ge_atTop 1)).exists
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkh_pos : 0 < (k : ℝ) + h := add_pos hk_pos hh
    have hbound := mixingTime_le_max_log hchain (polyStep_pos ha hh ξ k)
    have hlog_eq : (Real.log (1 / polyStep a h ξ k) + Real.log (C / σ)) / Real.log (1 / σ) =
        (k : ℝ) * (ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
          (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) := by
      rw [polyStep, one_div_div, Real.log_div (Real.rpow_pos_of_pos hkh_pos ξ).ne' ha.ne',
        Real.log_rpow hkh_pos]
      field_simp [hk_pos.ne', hlogσ.ne']; ring
    refine ⟨k, Nat.cast_le.mp ((hlog_eq ▸ hbound).trans (max_le hk_pos.le (by nlinarith)))⟩
  obtain ⟨k₀, hk₀⟩ := hex_k
  have hanti : Antitone (polyStep a h ξ) := polyStep_antitone ha.le hh hξ.le
  have hmono_t : Monotone t := fun i j hij =>
    mixingTime_antitone_on hchain (polyStep_pos ha hh ξ j) (hanti hij)
  have hne : {K₀ : ℕ | ∀ k, K₀ ≤ k → t k ≤ k}.Nonempty := by
    have ht1 : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + h) / (k : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-h) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := h)))).congr fun _ => by simp
    have hlim : Tendsto (fun k : ℕ => ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
        (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa using (ht1.const_mul (ξ / Real.log (1 / σ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (((tendsto_order.mp hlim).2 1 zero_lt_one).and (eventually_ge_atTop 1))
    refine ⟨K₀, fun k hk => ?_⟩
    obtain ⟨hlt1, hk1⟩ := hK₀ k hk
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkh_pos : 0 < (k : ℝ) + h := add_pos hk_pos hh
    have hbound := mixingTime_le_max_log hchain (polyStep_pos ha hh ξ k)
    have hlog_eq : (Real.log (1 / polyStep a h ξ k) + Real.log (C / σ)) / Real.log (1 / σ) =
        (k : ℝ) * (ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
          (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) := by
      rw [polyStep, one_div_div, Real.log_div (Real.rpow_pos_of_pos hkh_pos ξ).ne' ha.ne',
        Real.log_rpow hkh_pos]
      field_simp [hk_pos.ne', hlogσ.ne']; ring
    exact Nat.cast_le.mp ((hlog_eq ▸ hbound).trans (max_le hk_pos.le (by nlinarith)))
  have hK_mem : ∀ k, Kidx t ≤ k → t k ≤ k := Nat.sInf_mem hne
  have hK1 : 1 ≤ Kidx t := by
    by_contra! hlt
    have hK0 : Kidx t = 0 := Nat.lt_one_iff.mp hlt
    have ht0 : t 0 ≤ 0 := by
      have hm := hK_mem 0
      rw [hK0] at hm
      exact hm le_rfl
    have h1 := hadm.2.1 0
    change 1 ≤ t 0 at h1
    omega
  have hanti : Antitone (polyStep a h ξ) := polyStep_antitone ha.le hh hξ.le
  have hα_le : ∀ j, Kidx t ≤ j → polyStep a h ξ j ≤ 1 / 4 := fun j hj => by
    have hwinj := (hadm.1.2 j (hK_mem j hj)).trans (min_le_right _ _)
    have hle := le_winSum_of_antitone (fun m => (polyStep_pos ha hh ξ m).le) hanti
      (hadm.2.1 j) (hK_mem j hj)
    have h4 : 1 / (4 * A) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact hle.trans (hwinj.trans h4)
  have hφ₂_α : ∀ j, Kidx t ≤ j → φ₂ * polyStep a h ξ j ≤ 1 := fun j hj => by
    nlinarith [hα_le j hj, (polyStep_pos ha hh ξ j).le]
  have hwin_prod : ∀ j, Kidx t ≤ j →
      polyStep a h ξ j * winSum (polyStep a h ξ) (j - t j) j ≤
        2 * (t j : ℝ) * (polyStep a h ξ j) ^ 2 := fun j hj => by
    have htj := hK_mem j hj
    have hw1 := winSum_le_mul_of_antitone hanti htj
    have hw2 := hadm.2.2.1 j htj
    have hαj := (polyStep_pos ha hh ξ j).le
    have h1 : winSum (polyStep a h ξ) (j - t j) j ≤ 2 * (t j : ℝ) * polyStep a h ξ j :=
      hw1.trans ((mul_le_mul_of_nonneg_left hw2 (Nat.cast_nonneg _)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left h1 hαj).trans_eq (by ring)
  exact ⟨hK1, hK_mem, hφ₂_α, hwin_prod⟩

theorem lemma_A_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (hadm : Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h)
    (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (k : ℕ) (hk : Kidx (stepMix P μ (polyStep a h 1)) ≤ k) :
    (a < 1 / phi2 β ℓ u θ →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
          8 * phi3 L ℓ u θ * c₂ * a ^ 2 / (1 - phi2 β ℓ u θ * a) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h) ^ (phi2 β ℓ u θ * a))) ∧
    (a = 1 / phi2 β ℓ u θ →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) +
          8 * phi3 L ℓ u θ * c₂ * a ^ 2 * ((stepMix P μ (polyStep a h 1) k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
    (1 / phi2 β ℓ u θ < a →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
          8 * Real.exp 1 * phi3 L ℓ u θ * c₂ * a ^ 2 / (phi2 β ℓ u θ * a - 1) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h))) := by
  set φ₁ := phi1 ℓ u θ
  set φ₂ := phi2 β ℓ u θ
  set φ₃ := phi3 L ℓ u θ
  set t := stepMix P μ (polyStep a h 1)
  set K₀ := Kidx t
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hφ₂_pos : 0 < φ₂ := phi2_pos_of_smoothing hsm
  have hφ₂_le2 : φ₂ ≤ 2 := (phi2_lt_two_of_smoothing hsm).le
  have hφ₃_pos : 0 < φ₃ := phi3_pos_of_smoothing hsm
  have hφ₁_nn : 0 ≤ φ₁ := by dsimp [φ₁, phi1]; positivity
  have hA : 1 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  obtain ⟨hK1, _hK_mem, hφ₂_α, hwin_prod⟩ :=
    Kidx_polyStep_props hchain hφ₂_pos hφ₂_le2 hA ha hh zero_lt_one hadm
  have hKh : 1 ≤ (K₀ : ℝ) + h := by
    have : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK1
    linarith
  have hanti : Antitone (polyStep a h 1) := polyStep_antitone ha.le hh zero_le_one
  have hmono_t : Monotone t := fun i j hij =>
    mixingTime_antitone_on hchain (polyStep_pos ha hh 1 j) (hanti hij)
  have hle_j : ∀ j, K₀ ≤ j → φ₂ * a / ((j : ℝ) + h) ≤ 1 := fun j hj => by
    simpa [polyStep, Real.rpow_one, mul_div_assoc'] using hφ₂_α j hj
  have hprod_eq : ∀ s : Finset ℕ,
      ∏ j ∈ s, (1 - φ₂ * polyStep a h 1 j) = ∏ j ∈ s, (1 - φ₂ * a / ((j : ℝ) + h)) := fun s =>
    Finset.prod_congr rfl fun j _ => by simp [polyStep, Real.rpow_one, mul_div_assoc']
  have hsum_le :
      ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        2 * (t k : ℝ) * ∑ i ∈ Finset.Ico K₀ k, (a ^ 2 / ((i : ℝ) + h) ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * a / ((j : ℝ) + h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi0 : K₀ ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i ≤ k := (Finset.mem_Ico.mp hi).2.le
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) :=
      Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (hφ₂_α j (le_trans hi0 (Nat.le_of_succ_le (Finset.mem_Ico.mp hj).1)))
    have hwp := hwin_prod i hi0
    have hti_tk : (t i : ℝ) ≤ t k := Nat.cast_le.mpr (hmono_t hik)
    have h1 : polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i ≤
        2 * (t k : ℝ) * (a ^ 2 / ((i : ℝ) + h) ^ 2) := by
      have hsq : (polyStep a h 1 i) ^ 2 = a ^ 2 / ((i : ℝ) + h) ^ 2 := by
        simp [polyStep, Real.rpow_one, div_pow]
      rw [← hsq]
      exact hwp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hti_tk (by norm_num))
        (sq_nonneg _))
    rw [← hprod_eq (Finset.Ico (i + 1) k)]
    exact (mul_le_mul_of_nonneg_right h1 hprod_nn).trans_eq (by ring)
  have hp_ub : ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) ≤
      (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) := by
    rw [hprod_eq]
    exact prod_one_sub_linear_Ico_pos (zero_lt_one.trans_le hKh) (mul_pos hφ₂_pos ha) hk
      fun j hj => hle_j j (Finset.mem_Ico.mp hj).1
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hlt' : φ₂ * a < 1 := (lt_div_iff₀' hφ₂_pos).mp hlt
    have hs := sum_linearStep_lt_one_le hk hKh (mul_pos hφ₂_pos ha) hlt'
      fun j hj => hle_j j (le_trans (Nat.le_succ K₀) (Finset.mem_Ico.mp hj).1)
    have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        (8 * a ^ 2 / (1 - φ₂ * a)) * ((t k : ℝ) / ((k : ℝ) + h) ^ (φ₂ * a)) :=
      hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
    calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) +
          φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j)
        ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          φ₃ * c₂ * ((8 * a ^ 2 / (1 - φ₂ * a)) * ((t k : ℝ) / ((k : ℝ) + h) ^ (φ₂ * a))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ₁_nn hc₁))
            (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
      _ = φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          8 * φ₃ * c₂ * a ^ 2 / (1 - φ₂ * a) * ((t k : ℝ) / ((k : ℝ) + h) ^ (φ₂ * a)) := by ring
  · have heq' : φ₂ * a = 1 := by rw [heq, mul_one_div_cancel hφ₂_pos.ne']
    have hs := sum_linearStep_eq_one_le hk hKh heq'
    have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        8 * a ^ 2 * ((t k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h)) :=
      hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
    have hp_ub1 : ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) ≤
        ((K₀ : ℝ) + h) / ((k : ℝ) + h) := by
      simpa [heq', Real.rpow_one] using hp_ub
    calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) +
          φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j)
        ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
          φ₃ * c₂ * (8 * a ^ 2 * ((t k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_ub1 (mul_nonneg hφ₁_nn hc₁))
            (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
      _ = φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
          8 * φ₃ * c₂ * a ^ 2 * ((t k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h)) := by ring
  · have hgt' : 1 < φ₂ * a := (div_lt_iff₀' hφ₂_pos).mp hgt
    have hs := sum_linearStep_gt_one_le hk hKh hgt' (hle_j k hk)
      fun j hj => hle_j j (le_trans (Nat.le_succ K₀) (Finset.mem_Ico.mp hj).1)
    have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        (8 * Real.exp 1 * a ^ 2 / (φ₂ * a - 1)) * ((t k : ℝ) / ((k : ℝ) + h)) :=
      hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
    calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) +
          φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j)
        ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          φ₃ * c₂ * ((8 * Real.exp 1 * a ^ 2 / (φ₂ * a - 1)) * ((t k : ℝ) / ((k : ℝ) + h))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ₁_nn hc₁))
            (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
      _ = φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          8 * Real.exp 1 * φ₃ * c₂ * a ^ 2 / (φ₂ * a - 1) * ((t k : ℝ) / ((k : ℝ) + h)) := by ring

end MarkovSAGroup2

section
open MarkovSA

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (hadm : Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h)
    (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (k : ℕ) (hk : Kidx (stepMix P μ (polyStep a h 1)) ≤ k) :
    (a < 1 / phi2 β ℓ u θ →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
          8 * phi3 L ℓ u θ * c₂ * a ^ 2 / (1 - phi2 β ℓ u θ * a) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h) ^ (phi2 β ℓ u θ * a))) ∧
    (a = 1 / phi2 β ℓ u θ →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) +
          8 * phi3 L ℓ u θ * c₂ * a ^ 2 * ((stepMix P μ (polyStep a h 1) k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
    (1 / phi2 β ℓ u θ < a →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
          8 * Real.exp 1 * phi3 L ℓ u θ * c₂ * a ^ 2 / (phi2 β ℓ u θ * a - 1) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h))) :=
  MarkovSAGroup2.lemma_A_7 P μ C σ hchain β A₁ A₂ hA₁ hA₂ s L ℓ u θ hsm a h ha hh hadm c₁ c₂ hc₁ hc₂ k hk

end
