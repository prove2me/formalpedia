-- Prove2me | solution 1 for CtxBilateralTrade.theorem_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:17:37.491899+00:00
-- url     : https://prove2.me/submissions/18029452-8212-4ddc-af2d-73088fef06f0

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner
import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing

open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

variable {d : ℕ}

lemma inner_homothety (c v x : Euc d) (r : ℝ) :
    ⟪AffineMap.homothety c r v, x⟫ = ⟪c, x⟫ + r * (⟪v, x⟫ - ⟪c, x⟫) := by
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, inner_smul_left, inner_sub_left]
  simp; ring

lemma homothety_mem {M : Set (Euc d)} (hM : Convex ℝ M) {c v : Euc d} (hc : c ∈ M) (hv : v ∈ M)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : AffineMap.homothety c r v ∈ M := by
  rw [AffineMap.homothety_eq_lineMap]
  exact hM.lineMap_mem hc hv ⟨h0, h1⟩

lemma hyperplane_null {x : Euc d} (hx : x ≠ 0) (c : ℝ) :
    volume {v : Euc d | ⟪v, x⟫ = c} = 0 := by
  obtain ⟨v0, hv0⟩ : ∃ v0 : Euc d, ⟪v0, x⟫ = c := by
    refine ⟨(c / ⟪x, x⟫) • x, ?_⟩
    have : ⟪x, x⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; positivity
    rw [inner_smul_left]; simp; field_simp
  let s : AffineSubspace ℝ (Euc d) := AffineSubspace.mk' v0 (LinearMap.ker (innerSL ℝ x).toLinearMap)
  have hs : (s : Set (Euc d)) = {v | ⟪v, x⟫ = c} := by
    ext v
    simp only [s, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, Set.mem_ofPred_eq, vsub_eq_sub,
      inner_sub_right]
    have hv0' : ⟪x, v0⟫ = c := by rw [real_inner_comm]; exact hv0
    have hvv : ⟪x, v⟫ = ⟪v, x⟫ := real_inner_comm _ _
    rw [hv0']
    constructor <;> intro h <;> linarith
  rw [← hs]
  apply Measure.addHaar_affineSubspace
  intro htop
  have : x ∈ (s : Set (Euc d)) := by rw [htop]; trivial
  have h2 : (v0 + x) ∈ (s : Set (Euc d)) := by rw [htop]; trivial
  rw [hs] at h2
  simp only [Set.mem_ofPred_eq, inner_add_left, hv0] at h2
  have : ⟪x, x⟫ = 0 := by linarith
  exact hx (inner_self_eq_zero.mp this)


lemma homothety_image_eq_preimage (c : Euc d) {r : ℝ} (hr : r ≠ 0) (S : Set (Euc d)) :
    AffineMap.homothety c r '' S = AffineMap.homothety c r⁻¹ ⁻¹' S := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    show AffineMap.homothety c r⁻¹ (AffineMap.homothety c r u) ∈ S
    rw [← AffineMap.homothety_mul_apply, inv_mul_cancel₀ hr, AffineMap.homothety_one]
    exact hu
  · intro hv
    refine ⟨_, hv, ?_⟩
    show AffineMap.homothety c r (AffineMap.homothety c r⁻¹ v) = v
    rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ hr, AffineMap.homothety_one]
    rfl

lemma homothety_image_measurable {S : Set (Euc d)} (hS : MeasurableSet S) (c : Euc d) (r : ℝ) :
    MeasurableSet (AffineMap.homothety c r '' S) := by
  by_cases hr : r = 0
  · apply Set.Subsingleton.measurableSet
    intro u hu v hv
    obtain ⟨u', -, rfl⟩ := hu
    obtain ⟨v', -, rfl⟩ := hv
    simp [hr]
  · rw [homothety_image_eq_preimage c hr]
    exact (AffineMap.homothety_continuous c r⁻¹).measurable hS

lemma volume_homothety (c : Euc d) {r : ℝ} (hr : 0 ≤ r) (S : Set (Euc d)) :
    volume (AffineMap.homothety c r '' S) = ENNReal.ofReal (r ^ d) * volume S := by
  rw [Measure.addHaar_image_homothety, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_nonneg (pow_nonneg hr d)]

lemma measurableSet_slab (x : Euc d) (t s : ℝ) :
    MeasurableSet {v : Euc d | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ s} := by
  have hf : Measurable (fun v : Euc d => ⟪v, x⟫) := (continuous_id.inner continuous_const).measurable
  exact (measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const)

lemma measurableSet_le_level (x : Euc d) (s : ℝ) :
    MeasurableSet {v : Euc d | ⟪v, x⟫ ≤ s} := by
  have hf : Measurable (fun v : Euc d => ⟪v, x⟫) := (continuous_id.inner continuous_const).measurable
  exact measurableSet_le hf measurable_const

lemma measurableSet_lt_level (x : Euc d) (s : ℝ) :
    MeasurableSet {v : Euc d | s < ⟪v, x⟫} := by
  have hf : Measurable (fun v : Euc d => ⟪v, x⟫) := (continuous_id.inner continuous_const).measurable
  exact measurableSet_lt measurable_const hf

/-- Sum of volumes of a family of homothetic copies of `S` (centre `c`, ratios `ρ k ≥ 0`) whose
pairwise intersections lie in a null set. -/
lemma volume_iUnion_homothety {S : Set (Euc d)} (hS : MeasurableSet S) (c : Euc d)
    (ρ : ℕ → ℝ) (hρ : ∀ k, 0 ≤ ρ k) (N : Set (Euc d)) (hN : volume N = 0)
    (hdisj : ∀ j k, j ≠ k → AffineMap.homothety c (ρ j) '' S ∩ AffineMap.homothety c (ρ k) '' S ⊆ N) :
    volume (⋃ k, AffineMap.homothety c (ρ k) '' S) =
      ∑' k, ENNReal.ofReal ((ρ k) ^ d) * volume S := by
  rw [measure_iUnion₀]
  · congr 1; ext k; exact volume_homothety c (hρ k) S
  · intro j k hjk
    exact measure_mono_null (hdisj j k hjk) hN
  · intro k; exact (homothety_image_measurable hS c _).nullMeasurableSet

lemma bernoulli_aux {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) : 1 - n * (1 - q) ≤ q ^ n := by
  have := one_add_mul_le_pow (a := q - 1) (by linarith) n
  have e : 1 + (q - 1) = q := by ring
  rw [e] at this; linarith

/-- `(1 - q)⁻¹ ≥ A` in `ℝ≥0∞` from the real inequality `A (1 - q) ≤ 1`. -/
lemma ennreal_inv_one_sub_ge {q A : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : A * (1 - q) ≤ 1) :
    ENNReal.ofReal A ≤ (1 - ENNReal.ofReal q)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0,
    ← ENNReal.ofReal_mul' (by linarith)]
  exact ENNReal.ofReal_le_ofReal hA

/-- **Thin-slab lemma.** In a convex measurable set `M` containing points `uL`, `uR` at levels
`a = ⟨uL, x⟩ ≤ t` and `t + w ≤ b = ⟨uR, x⟩`, the slab `t < ⟨v, x⟩ ≤ t + w` has volume at most
`d w / (b - a + w - d w)` times `Vol(M)`. -/
lemma thin_slab_core (hd : 1 ≤ d) {M : Set (Euc d)} (hMc : Convex ℝ M) (hMm : MeasurableSet M)
    {x uL uR : Euc d} (huL : uL ∈ M) (huR : uR ∈ M) {t w : ℝ} (hw : 0 < w)
    (ha : ⟪uL, x⟫ ≤ t) (hb : t + w ≤ ⟪uR, x⟫) :
    volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w}) *
      ENNReal.ofReal ((⟪uR, x⟫ - ⟪uL, x⟫ + w - d * w) / (d * w)) ≤ volume M := by
  set a := ⟪uL, x⟫ with ha_def
  set b := ⟪uR, x⟫ with hb_def
  set S := M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w} with hS_def
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [inner_zero_right, a, b] at ha hb
    linarith
  have hSm : MeasurableSet S := hMm.inter (measurableSet_slab x t (t + w))
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set W := t + w - a with hW_def
  have hW : 0 < W := by linarith
  set lam := (t - a) / W with hlam_def
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hW.le
  have hlam1 : lam < 1 := by rw [div_lt_one hW]; linarith
  have hlamW : t - a = lam * W := by rw [hlam_def]; field_simp
  have hbt : 0 < b - t := by linarith
  set mu := (b - t - w) / (b - t) with hmu_def
  have hmu0 : 0 ≤ mu := div_nonneg (by linarith) hbt.le
  have hmu1 : mu < 1 := by rw [div_lt_one hbt]; linarith
  have hmuW : b - t - w = mu * (b - t) := by rw [hmu_def]; field_simp
  let L : ℕ → Set (Euc d) := fun k => AffineMap.homothety uL (lam ^ k) '' S
  let R : ℕ → Set (Euc d) := fun k => AffineMap.homothety uR (mu ^ (k + 1)) '' S
  -- level descriptions
  have hLlev : ∀ k, ∀ v ∈ L k, ∃ u ∈ S, ⟪v, x⟫ - a = lam ^ k * (⟪u, x⟫ - a) := by
    rintro k v ⟨u, hu, rfl⟩
    exact ⟨u, hu, by rw [inner_homothety]; ring⟩
  have hRlev : ∀ k, ∀ v ∈ R k, ∃ u ∈ S, b - ⟪v, x⟫ = mu ^ (k + 1) * (b - ⟪u, x⟫) := by
    rintro k v ⟨u, hu, rfl⟩
    exact ⟨u, hu, by rw [inner_homothety]; ring⟩
  have hLdisj : ∀ j k, j ≠ k → L j ∩ L k ⊆ {v | ⟪v, x⟫ = a} := by
    have key : ∀ j k, j < k → L j ∩ L k ⊆ {v | ⟪v, x⟫ = a} := by
      intro j k hjk v ⟨hvj, hvk⟩
      obtain ⟨u, hu, hu'⟩ := hLlev j v hvj
      obtain ⟨u', hu2, hu2'⟩ := hLlev k v hvk
      by_contra hne
      have hne' : ⟪v, x⟫ - a ≠ 0 := fun h => hne (by show ⟪v, x⟫ = a; linarith)
      have hlampos : 0 < lam := by
        rcases hlam0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hne'; rw [hu2', ← h, zero_pow (by omega), zero_mul]
      have h1 : t < ⟪u, x⟫ := hu.2.1
      have h2 : ⟪u', x⟫ ≤ t + w := hu2.2.2
      have hpj : 0 < lam ^ j := pow_pos hlampos j
      have hpk : lam ^ k ≤ lam ^ (j + 1) := pow_le_pow_of_le_one hlam0 hlam1.le (by omega)
      have e1 : lam ^ j * (t - a) < lam ^ j * (⟪u, x⟫ - a) := by
        apply mul_lt_mul_of_pos_left _ hpj; linarith
      have e2 : lam ^ k * (⟪u', x⟫ - a) ≤ lam ^ k * W := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlam0 k); linarith
      have e3 : lam ^ k * W ≤ lam ^ (j + 1) * W := mul_le_mul_of_nonneg_right hpk hW.le
      have e4 : lam ^ (j + 1) * W = lam ^ j * (t - a) := by rw [hlamW, pow_succ]; ring
      linarith
    intro j k hjk
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · rw [Set.inter_comm]; exact key k j h
  have hRdisj : ∀ j k, j ≠ k → R j ∩ R k ⊆ {v | ⟪v, x⟫ = b} := by
    have key : ∀ j k, j < k → R j ∩ R k ⊆ {v | ⟪v, x⟫ = b} := by
      intro j k hjk v ⟨hvj, hvk⟩
      obtain ⟨u, hu, hu'⟩ := hRlev j v hvj
      obtain ⟨u', hu2, hu2'⟩ := hRlev k v hvk
      by_contra hne
      have hne' : b - ⟪v, x⟫ ≠ 0 := fun h => hne (by show ⟪v, x⟫ = b; linarith)
      have hmupos : 0 < mu := by
        rcases hmu0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hne'; rw [hu2', ← h, zero_pow (by omega), zero_mul]
      have h1 : ⟪u, x⟫ ≤ t + w := hu.2.2
      have h2 : t < ⟪u', x⟫ := hu2.2.1
      have hpj : 0 < mu ^ (j + 1) := pow_pos hmupos _
      have hpk : mu ^ (k + 1) ≤ mu ^ (j + 2) := pow_le_pow_of_le_one hmu0 hmu1.le (by omega)
      have e1 : mu ^ (j + 1) * (b - t - w) ≤ mu ^ (j + 1) * (b - ⟪u, x⟫) := by
        apply mul_le_mul_of_nonneg_left _ hpj.le; linarith
      have e2 : mu ^ (k + 1) * (b - ⟪u', x⟫) < mu ^ (k + 1) * (b - t) := by
        apply mul_lt_mul_of_pos_left _ (pow_pos hmupos _); linarith
      have e3 : mu ^ (k + 1) * (b - t) ≤ mu ^ (j + 2) * (b - t) :=
        mul_le_mul_of_nonneg_right hpk hbt.le
      have e4 : mu ^ (j + 2) * (b - t) = mu ^ (j + 1) * (b - t - w) := by
        rw [hmuW, pow_succ]; ring
      linarith
    intro j k hjk
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · rw [Set.inter_comm]; exact key k j h
  -- containments
  have hLsub : (⋃ k, L k) ⊆ M ∩ {v | ⟪v, x⟫ ≤ t + w} := by
    intro v hv
    obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := hvk
    refine ⟨homothety_mem hMc huL hu.1 (pow_nonneg hlam0 k) (pow_le_one₀ hlam0 hlam1.le), ?_⟩
    show ⟪AffineMap.homothety uL (lam ^ k) u, x⟫ ≤ t + w
    rw [inner_homothety]
    have h1 : t < ⟪u, x⟫ := hu.2.1
    have h2 : ⟪u, x⟫ ≤ t + w := hu.2.2
    have : lam ^ k * (⟪u, x⟫ - a) ≤ 1 * (⟪u, x⟫ - a) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hlam0 hlam1.le) (by linarith)
    linarith
  have hRsub : (⋃ k, R k) ⊆ M ∩ {v | t + w ≤ ⟪v, x⟫} := by
    intro v hv
    obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := hvk
    refine ⟨homothety_mem hMc huR hu.1 (pow_nonneg hmu0 _) (pow_le_one₀ hmu0 hmu1.le), ?_⟩
    show t + w ≤ ⟪AffineMap.homothety uR (mu ^ (k + 1)) u, x⟫
    rw [inner_homothety]
    have h1 : t < ⟪u, x⟫ := hu.2.1
    have h2 : ⟪u, x⟫ ≤ t + w := hu.2.2
    have e1 : mu ^ (k + 1) * (b - ⟪u, x⟫) ≤ mu * (b - ⟪u, x⟫) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      calc mu ^ (k + 1) = mu ^ k * mu := pow_succ _ _
        _ ≤ 1 * mu := mul_le_mul_of_nonneg_right (pow_le_one₀ hmu0 hmu1.le) hmu0
        _ = mu := one_mul _
    have e2 : mu * (b - ⟪u, x⟫) ≤ mu * (b - t) := mul_le_mul_of_nonneg_left (by linarith) hmu0
    have : b + mu ^ (k + 1) * (⟪u, x⟫ - b) = b - mu ^ (k + 1) * (b - ⟪u, x⟫) := by ring
    linarith
  -- volumes of the families
  have hLvol : volume (⋃ k, L k) = volume S * (1 - ENNReal.ofReal (lam ^ d))⁻¹ := by
    rw [volume_iUnion_homothety hSm uL (fun k => lam ^ k) (fun k => pow_nonneg hlam0 k)
      {v | ⟪v, x⟫ = a} (hyperplane_null hx a) hLdisj]
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    congr 1; ext k
    rw [mul_comm, ← ENNReal.ofReal_pow (pow_nonneg hlam0 d), ← pow_mul, ← pow_mul, mul_comm d k]
  have hRvol : volume (⋃ k, R k) = volume S * (ENNReal.ofReal (mu ^ d) * (1 - ENNReal.ofReal (mu ^ d))⁻¹) := by
    rw [volume_iUnion_homothety hSm uR (fun k => mu ^ (k + 1)) (fun k => pow_nonneg hmu0 _)
      {v | ⟪v, x⟫ = b} (hyperplane_null hx b) hRdisj]
    rw [← ENNReal.tsum_geometric_add_one, ← ENNReal.tsum_mul_left]
    congr 1; ext k
    rw [mul_comm, ← ENNReal.ofReal_pow (pow_nonneg hmu0 d), ← pow_mul, ← pow_mul, mul_comm d (k+1)]
  -- split of M
  have hsplit : volume (M ∩ {v | ⟪v, x⟫ ≤ t + w}) + volume (M ∩ {v | t + w ≤ ⟪v, x⟫}) = volume M := by
    have h1 : volume (M ∩ {v | t + w ≤ ⟪v, x⟫}) = volume (M ∩ {v | t + w < ⟪v, x⟫}) := by
      apply le_antisymm
      · calc volume (M ∩ {v | t + w ≤ ⟪v, x⟫})
            ≤ volume (M ∩ {v | t + w < ⟪v, x⟫} ∪ {v | ⟪v, x⟫ = t + w}) := by
              apply measure_mono
              rintro v ⟨hvM, hv⟩
              rcases (show t + w ≤ ⟪v, x⟫ from hv).lt_or_eq with h | h
              · exact Or.inl ⟨hvM, h⟩
              · exact Or.inr h.symm
          _ ≤ volume (M ∩ {v | t + w < ⟪v, x⟫}) + volume {v : Euc d | ⟪v, x⟫ = t + w} :=
              measure_union_le _ _
          _ = _ := by rw [hyperplane_null hx, add_zero]
      · apply measure_mono
        rintro v ⟨hvM, hv⟩
        exact ⟨hvM, (show t + w < ⟪v, x⟫ from hv).le⟩
    rw [h1]
    have : M ∩ {v | t + w < ⟪v, x⟫} = M \ {v | ⟪v, x⟫ ≤ t + w} := by
      ext v; simp [not_le]
    rw [this, measure_inter_add_sdiff _ (measurableSet_le_level x (t + w))]
  -- the key real inequalities
  have hd0 : 0 < (d : ℝ) * w := by positivity
  have hA : ENNReal.ofReal (W / (d * w)) ≤ (1 - ENNReal.ofReal (lam ^ d))⁻¹ := by
    apply ennreal_inv_one_sub_ge (pow_nonneg hlam0 d) (pow_lt_one₀ hlam0 hlam1 (by omega))
    have hb := bernoulli_aux hlam0 hlam1.le d
    have h1l : 1 - lam = w / W := by rw [hlam_def]; field_simp; ring
    rw [div_mul_eq_mul_div, div_le_one hd0]
    have : W * (1 - lam ^ d) ≤ W * (d * (1 - lam)) :=
      mul_le_mul_of_nonneg_left (by linarith) hW.le
    calc W * (1 - lam ^ d) ≤ W * (d * (1 - lam)) := this
      _ = d * w := by rw [h1l]; field_simp
  have hB : ENNReal.ofReal ((b - t) / (d * w)) ≤ 1 + ENNReal.ofReal (mu ^ d) * (1 - ENNReal.ofReal (mu ^ d))⁻¹ := by
    have hq1 : mu ^ d < 1 := pow_lt_one₀ hmu0 hmu1 (by omega)
    have : (1 : ENNReal) + ENNReal.ofReal (mu ^ d) * (1 - ENNReal.ofReal (mu ^ d))⁻¹ =
        (1 - ENNReal.ofReal (mu ^ d))⁻¹ := by
      set r := ENNReal.ofReal (mu ^ d)
      calc (1 : ENNReal) + r * (1 - r)⁻¹ = r ^ 0 + ∑' n : ℕ, r ^ (n + 1) := by
            rw [ENNReal.tsum_geometric_add_one, pow_zero]
        _ = ∑' n : ℕ, r ^ n := (tsum_eq_zero_add' ENNReal.summable).symm
        _ = (1 - r)⁻¹ := ENNReal.tsum_geometric r
    rw [this]
    apply ennreal_inv_one_sub_ge (pow_nonneg hmu0 d) hq1
    have hb := bernoulli_aux hmu0 hmu1.le d
    have h1m : 1 - mu = w / (b - t) := by rw [hmu_def]; field_simp; ring
    rw [div_mul_eq_mul_div, div_le_one hd0]
    have : (b - t) * (1 - mu ^ d) ≤ (b - t) * (d * (1 - mu)) :=
      mul_le_mul_of_nonneg_left (by linarith) hbt.le
    calc (b - t) * (1 - mu ^ d) ≤ (b - t) * (d * (1 - mu)) := this
      _ = d * w := by rw [h1m]; field_simp
  -- assemble
  have hfam : volume S * (1 - ENNReal.ofReal (lam ^ d))⁻¹ +
      volume S * (ENNReal.ofReal (mu ^ d) * (1 - ENNReal.ofReal (mu ^ d))⁻¹) ≤ volume M := by
    rw [← hLvol, ← hRvol, ← hsplit]
    exact add_le_add (measure_mono hLsub) (measure_mono hRsub)
  set c := (b - a + w - d * w) / (d * w) with hc_def
  rcases lt_or_ge c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc.le, mul_zero]; exact zero_le
  by_cases hMtop : volume M = ⊤
  · rw [hMtop]; exact le_top
  have hStop : volume S ≠ ⊤ := ne_top_of_le_ne_top hMtop (measure_mono Set.inter_subset_left)
  have hc1 : c + 1 = W / (d * w) + (b - t) / (d * w) := by
    rw [hc_def, hW_def]; field_simp; ring
  have key : volume S * ENNReal.ofReal c + volume S ≤ volume M + volume S := by
    calc volume S * ENNReal.ofReal c + volume S = volume S * ENNReal.ofReal (c + 1) := by
          rw [ENNReal.ofReal_add hc zero_le_one, ENNReal.ofReal_one, mul_add, mul_one]
      _ = volume S * ENNReal.ofReal (W / (d * w)) + volume S * ENNReal.ofReal ((b - t) / (d * w)) := by
          rw [hc1, ENNReal.ofReal_add (div_nonneg hW.le hd0.le) (div_nonneg hbt.le hd0.le), mul_add]
      _ ≤ volume S * (1 - ENNReal.ofReal (lam ^ d))⁻¹ +
          volume S * (1 + ENNReal.ofReal (mu ^ d) * (1 - ENNReal.ofReal (mu ^ d))⁻¹) := by
          gcongr
      _ = (volume S * (1 - ENNReal.ofReal (lam ^ d))⁻¹ +
          volume S * (ENNReal.ofReal (mu ^ d) * (1 - ENNReal.ofReal (mu ^ d))⁻¹)) + volume S := by
          rw [mul_add, mul_one]; ring
      _ ≤ volume M + volume S := add_le_add_left hfam _
  exact (ENNReal.add_le_add_iff_right hStop).mp key

lemma ennreal_le_of_mul_le {X Y : ENNReal} {c : ℝ} (hc : 0 < c) (h : X * ENNReal.ofReal c ≤ Y) :
    X ≤ ENNReal.ofReal (1 / c) * Y := by
  calc X = X * ENNReal.ofReal c * ENNReal.ofReal (1 / c) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_one_div_cancel hc.ne', ENNReal.ofReal_one,
          mul_one]
    _ ≤ Y * ENNReal.ofReal (1 / c) := by gcongr
    _ = _ := mul_comm _ _

/-- Thin-slab lemma, clipped version: `M` convex measurable, `uL`, `uR` minimise/maximise the level
on `M`. -/
lemma thin_slab (hd : 1 ≤ d) {M : Set (Euc d)} (hMc : Convex ℝ M) (hMm : MeasurableSet M)
    {x uL uR : Euc d} (hx : x ≠ 0) (huL : uL ∈ M) (huR : uR ∈ M)
    (hmin : ∀ v ∈ M, ⟪uL, x⟫ ≤ ⟪v, x⟫) (hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ ⟪uR, x⟫) (t : ℝ) {w : ℝ}
    (hw : 0 < w) (hpos : 0 < ⟪uR, x⟫ - ⟪uL, x⟫ + w - d * w) :
    volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w}) ≤
      ENNReal.ofReal (d * w / (⟪uR, x⟫ - ⟪uL, x⟫ + w - d * w)) * volume M := by
  set a := ⟪uL, x⟫ with ha_def
  set b := ⟪uR, x⟫ with hb_def
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hab : a ≤ b := hmin uR huR
  set t' := max t a
  set e := min (t + w) b
  rcases le_or_gt e t' with hcase | hcase
  · apply le_trans _ (zero_le)
    apply le_of_eq
    apply measure_mono_null _ (hyperplane_null hx a)
    rintro v ⟨hvM, hv1, hv2⟩
    have h1 := hmin v hvM
    have h2 := hmax v hvM
    show ⟪v, x⟫ = a
    by_cases hta : t ≤ a
    · have : t' = a := max_eq_right hta
      have : ⟪v, x⟫ ≤ e := le_min hv2 h2
      linarith
    · have : t' = t := max_eq_left (by linarith)
      have : ⟪v, x⟫ ≤ e := le_min hv2 h2
      linarith
  · set w' := e - t' with hw'_def
    have hw' : 0 < w' := by linarith
    have hw'w : w' ≤ w := by
      have : e ≤ t + w := min_le_left _ _
      have : t ≤ t' := le_max_left _ _
      linarith
    have hat' : a ≤ t' := le_max_right _ _
    have hbt' : t' + w' ≤ b := by simp only [w']; linarith [min_le_right (t + w) b]
    have hcore := thin_slab_core hd hMc hMm huL huR hw' hat' hbt'
    have hpos' : 0 < b - a + w' - d * w' := by nlinarith
    have hc' : 0 < (b - a + w' - d * w') / (d * w') := by positivity
    have h1 := ennreal_le_of_mul_le hc' hcore
    have hsub : M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w} ⊆
        (M ∩ {v | t' < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t' + w'}) ∪ {v | ⟪v, x⟫ = a} := by
      rintro v ⟨hvM, hv1, hv2⟩
      have h1 := hmin v hvM
      have h2 := hmax v hvM
      by_cases hva : ⟪v, x⟫ = a
      · exact Or.inr hva
      · left
        refine ⟨hvM, ?_, ?_⟩
        · exact max_lt hv1 (lt_of_le_of_ne h1 (Ne.symm hva))
        · simp only [w']; linarith [le_min hv2 h2]
    calc volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w})
        ≤ volume (M ∩ {v | t' < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t' + w'}) + volume {v : Euc d | ⟪v, x⟫ = a} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = volume (M ∩ {v | t' < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t' + w'}) := by
          rw [hyperplane_null hx, add_zero]
      _ ≤ ENNReal.ofReal (1 / ((b - a + w' - d * w') / (d * w'))) * volume M := h1
      _ ≤ ENNReal.ofReal (d * w / (b - a + w - d * w)) * volume M := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (zero_le)
          rw [one_div_div, div_le_div_iff₀ hpos' hpos]
          have hd0 : 0 ≤ (d : ℝ) := by positivity
          have : (d : ℝ) * w' * (b - a) ≤ d * w * (b - a) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_left hw'w hd0
          nlinarith

/-- Subdivided slab bound: cut the slab into `n` thin slabs. -/
lemma slab_subdiv (hd : 1 ≤ d) {M : Set (Euc d)} (hMc : Convex ℝ M) (hMm : MeasurableSet M)
    {x uL uR : Euc d} (hx : x ≠ 0) (huL : uL ∈ M) (huR : uR ∈ M)
    (hmin : ∀ v ∈ M, ⟪uL, x⟫ ≤ ⟪v, x⟫) (hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ ⟪uR, x⟫) (t : ℝ) {w : ℝ}
    (hw : 0 < w) (n : ℕ) (hn : 0 < n)
    (hpos : 0 < ⟪uR, x⟫ - ⟪uL, x⟫ + w / n - d * (w / n)) :
    volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w}) ≤
      ENNReal.ofReal (n * (d * (w / n) / (⟪uR, x⟫ - ⟪uL, x⟫ + w / n - d * (w / n)))) * volume M := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hwn : 0 < w / n := div_pos hw hnR
  have hsub : M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w} ⊆
      ⋃ j ∈ Finset.range n, M ∩ {v | t + j * (w / n) < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + j * (w / n) + w / n} := by
    rintro v ⟨hvM, hv1, hv2⟩
    -- j = ⌈(f v - t)/(w/n)⌉ - 1
    set q := (⟪v, x⟫ - t) / (w / n) with hq
    have hq0 : 0 < q := div_pos (by linarith) hwn
    have hqn : q ≤ n := by rw [hq, div_le_iff₀ hwn]; field_simp; linarith
    set j := ⌈q⌉₊ - 1 with hj
    have hceil : 1 ≤ ⌈q⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hjn : j < n := by
      have : ⌈q⌉₊ ≤ n := Nat.ceil_le.mpr hqn
      omega
    have hjR : (j : ℝ) = (⌈q⌉₊ : ℝ) - 1 := by rw [hj, Nat.cast_sub hceil]; simp
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨j, hjn, hvM, ?_, ?_⟩
    · have : (⌈q⌉₊ : ℝ) - 1 < q := by linarith [Nat.ceil_lt_add_one hq0.le]
      have h2 : (j : ℝ) * (w / n) < q * (w / n) := by
        rw [hjR]; exact mul_lt_mul_of_pos_right this hwn
      rw [hq, div_mul_cancel₀ _ hwn.ne'] at h2
      linarith
    · have : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
      have h2 : q * (w / n) ≤ ((j : ℝ) + 1) * (w / n) := by
        rw [hjR]; apply mul_le_mul_of_nonneg_right _ hwn.le; linarith
      rw [hq, div_mul_cancel₀ _ hwn.ne'] at h2
      linarith
  calc volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w})
      ≤ ∑ j ∈ Finset.range n,
          volume (M ∩ {v | t + j * (w / n) < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + j * (w / n) + w / n}) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.range n,
          ENNReal.ofReal (d * (w / n) / (⟪uR, x⟫ - ⟪uL, x⟫ + w / n - d * (w / n))) * volume M := by
        apply Finset.sum_le_sum
        intro j _
        exact thin_slab hd hMc hMm hx huL huR hmin hmax _ hwn hpos
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_mul (by positivity)]
        simp

/-! ### Steiner sets -/

lemma continuous_level (x : Euc d) : Continuous fun v : Euc d => ⟪v, x⟫ :=
  continuous_id.inner continuous_const

lemma isCompact_unitBall_smul (z : ℝ) : IsCompact (z • unitBall d) := by
  rw [← Set.image_smul]
  exact (isCompact_closedBall (0 : Euc d) 1).image (continuous_const_smul z)

lemma isCompact_steinerSet {K : Set (Euc d)} (hK : IsCompact K) (z : ℝ) :
    IsCompact (K + z • unitBall d) := hK.add (isCompact_unitBall_smul z)

lemma convex_steinerSet {K : Set (Euc d)} (hK : Convex ℝ K) (z : ℝ) :
    Convex ℝ (K + z • unitBall d) := hK.add ((convex_closedBall (0 : Euc d) 1).smul z)

lemma measurableSet_steinerSet {K : Set (Euc d)} (hK : IsCompact K) (z : ℝ) :
    MeasurableSet (K + z • unitBall d) := (isCompact_steinerSet hK z).isClosed.measurableSet

lemma mem_unitBall_smul {z : ℝ} {u : Euc d} (hu : u ∈ z • unitBall d) (hz : 0 ≤ z) : ‖u‖ ≤ z := by
  obtain ⟨u', hu', rfl⟩ := hu
  have : ‖u'‖ ≤ 1 := by simpa [unitBall] using hu'
  rw [norm_smul, Real.norm_of_nonneg hz]
  nlinarith [norm_nonneg u']

lemma inner_le_of_mem_smul {z : ℝ} {u x : Euc d} (hu : u ∈ z • unitBall d) (hz : 0 ≤ z) :
    |⟪u, x⟫| ≤ z * ‖x‖ :=
  (abs_real_inner_le_norm u x).trans (mul_le_mul_of_nonneg_right (mem_unitBall_smul hu hz) (norm_nonneg x))

lemma bddBelow_proj {K : Set (Euc d)} (hK : IsCompact K) (x : Euc d) : BddBelow (proj K x) :=
  (hK.image (continuous_level x)).bddBelow

lemma bddAbove_proj {K : Set (Euc d)} (hK : IsCompact K) (x : Euc d) : BddAbove (proj K x) :=
  (hK.image (continuous_level x)).bddAbove

lemma projLow_le {K : Set (Euc d)} (hK : IsCompact K) (x : Euc d) {k : Euc d} (hk : k ∈ K) :
    projLow K x ≤ ⟪k, x⟫ := csInf_le (bddBelow_proj hK x) ⟨k, hk, rfl⟩

lemma le_projHigh {K : Set (Euc d)} (hK : IsCompact K) (x : Euc d) {k : Euc d} (hk : k ∈ K) :
    ⟪k, x⟫ ≤ projHigh K x := le_csSup (bddAbove_proj hK x) ⟨k, hk, rfl⟩

lemma exists_projLow {K : Set (Euc d)} (hK : IsCompact K) (hne : K.Nonempty) (x : Euc d) :
    ∃ k ∈ K, ⟪k, x⟫ = projLow K x := by
  have h := (hK.image (continuous_level x)).sInf_mem (hne.image _)
  obtain ⟨k, hk, hk'⟩ := h
  exact ⟨k, hk, hk'⟩

lemma exists_projHigh {K : Set (Euc d)} (hK : IsCompact K) (hne : K.Nonempty) (x : Euc d) :
    ∃ k ∈ K, ⟪k, x⟫ = projHigh K x := by
  have h := (hK.image (continuous_level x)).sSup_mem (hne.image _)
  obtain ⟨k, hk, hk'⟩ := h
  exact ⟨k, hk, hk'⟩

lemma width_nonneg {K : Set (Euc d)} (hK : IsCompact K) (hne : K.Nonempty) (x : Euc d) :
    0 ≤ width K x := by
  obtain ⟨k, hk⟩ := hne
  have := projLow_le hK x hk
  have := le_projHigh hK x hk
  unfold width; linarith

/-- Level bounds on the Steiner set. -/
lemma steinerSet_level {K : Set (Euc d)} (hK : IsCompact K) (x : Euc d) {z : ℝ} (hz : 0 ≤ z)
    {v : Euc d} (hv : v ∈ K + z • unitBall d) :
    projLow K x - z * ‖x‖ ≤ ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ projHigh K x + z * ‖x‖ := by
  obtain ⟨k, hk, u, hu, rfl⟩ := hv
  have h1 := projLow_le hK x hk
  have h2 := le_projHigh hK x hk
  have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
  rw [inner_add_left]
  constructor <;> linarith [h3.1, h3.2]

lemma steinerSet_extremes {K : Set (Euc d)} (hK : IsCompact K) (hne : K.Nonempty) {x : Euc d}
    (hx : x ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    ∃ uL ∈ K + z • unitBall d, ∃ uR ∈ K + z • unitBall d,
      ⟪uL, x⟫ = projLow K x - z * ‖x‖ ∧ ⟪uR, x⟫ = projHigh K x + z * ‖x‖ := by
  obtain ⟨kL, hkL, hkL'⟩ := exists_projLow hK hne x
  obtain ⟨kR, hkR, hkR'⟩ := exists_projHigh hK hne x
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmem : ∀ σ : ℝ, |σ| = 1 → (z * σ / ‖x‖) • x ∈ z • unitBall d := by
    intro σ hσ
    refine ⟨(σ / ‖x‖) • x, ?_, ?_⟩
    · simp only [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_div, hσ, abs_norm]
      rw [div_mul_cancel₀ _ hxn.ne']
    · simp only [smul_smul]; congr 1; ring
  refine ⟨kL + (z * (-1) / ‖x‖) • x, Set.add_mem_add hkL (hmem (-1) (by simp)),
    kR + (z * 1 / ‖x‖) • x, Set.add_mem_add hkR (hmem 1 (by simp)), ?_, ?_⟩
  · rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hkL']
    simp only [conj_trivial]; field_simp; ring
  · rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hkR']
    simp only [conj_trivial]; field_simp

lemma vol_split (M : Set (Euc d)) (x : Euc d) (p : ℝ) :
    volume (M ∩ {v | ⟪v, x⟫ ≤ p}) + volume (M ∩ {v | p < ⟪v, x⟫}) = volume M := by
  have : M ∩ {v | p < ⟪v, x⟫} = M \ {v | ⟪v, x⟫ ≤ p} := by ext v; simp [not_le]
  rw [this, measure_inter_add_sdiff _ (measurableSet_le_level x p)]

/-- The update after an accepted (lower) cut lies in the lower part plus a slab of width `z‖x‖`. -/
lemma steiner_lowerCut_le {K : Set (Euc d)} (x : Euc d) {z : ℝ} (hz : 0 ≤ z) (p : ℝ) :
    steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ p} z ≤
      volume ((K + z • unitBall d) ∩ {v | ⟪v, x⟫ ≤ p}) +
      volume ((K + z • unitBall d) ∩ {v | p < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ p + z * ‖x‖}) := by
  unfold steiner
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro v ⟨k, ⟨hk, hkp⟩, u, hu, rfl⟩
  have hvM : k + u ∈ K + z • unitBall d := Set.add_mem_add hk hu
  have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
  by_cases h : ⟪k + u, x⟫ ≤ p
  · exact Or.inl ⟨hvM, h⟩
  · refine Or.inr ⟨hvM, lt_of_not_ge h, ?_⟩
    rw [inner_add_left]; linarith [h3.2]

lemma steiner_upperCut_le {K : Set (Euc d)} {x : Euc d} (hx : x ≠ 0) {z : ℝ} (hz : 0 ≤ z) (p : ℝ) :
    steiner {v | v ∈ K ∧ p ≤ ⟪v, x⟫} z ≤
      volume ((K + z • unitBall d) ∩ {v | p < ⟪v, x⟫}) +
      volume ((K + z • unitBall d) ∩ {v | p - z * ‖x‖ < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ p - z * ‖x‖ + z * ‖x‖}) := by
  unfold steiner
  have hsub : {v | v ∈ K ∧ p ≤ ⟪v, x⟫} + z • unitBall d ⊆
      ((K + z • unitBall d) ∩ {v | p < ⟪v, x⟫} ∪
      (K + z • unitBall d) ∩ {v | p - z * ‖x‖ < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ p - z * ‖x‖ + z * ‖x‖}) ∪
        {v | ⟪v, x⟫ = p - z * ‖x‖} := by
    rintro v ⟨k, ⟨hk, hkp⟩, u, hu, rfl⟩
    have hvM : k + u ∈ K + z • unitBall d := Set.add_mem_add hk hu
    have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
    have hl : p - z * ‖x‖ ≤ ⟪k + u, x⟫ := by rw [inner_add_left]; linarith [h3.1]
    by_cases h : p < ⟪k + u, x⟫
    · exact Or.inl (Or.inl ⟨hvM, h⟩)
    · rcases hl.lt_or_eq with h' | h'
      · exact Or.inl (Or.inr ⟨hvM, h', by linarith⟩)
      · exact Or.inr h'.symm
  calc volume ({v | v ∈ K ∧ p ≤ ⟪v, x⟫} + z • unitBall d)
      ≤ volume ((K + z • unitBall d) ∩ {v | p < ⟪v, x⟫} ∪
      (K + z • unitBall d) ∩ {v | p - z * ‖x‖ < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ p - z * ‖x‖ + z * ‖x‖}) +
        volume {v : Euc d | ⟪v, x⟫ = p - z * ‖x‖} := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by rw [hyperplane_null hx, add_zero]; exact measure_union_le _ _

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

variable {d : ℕ}

lemma d_pos_of_ne_zero' {x : Euc d} (hx : x ≠ 0) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; exfalso; apply hx; ext i; exact i.elim0
  · exact h

lemma steiner_ne_top' {K : Set (Euc d)} (hK : IsCompact K) (z : ℝ) : steiner K z ≠ ⊤ :=
  (isCompact_steinerSet hK z).measure_lt_top.ne

/-- Volume of the part of a set below level `p`, as a real function of `p`. -/
noncomputable def lowerVol (M : Set (Euc d)) (x : Euc d) (p : ℝ) : ℝ :=
  (volume (M ∩ {v | ⟪v, x⟫ ≤ p})).toReal

lemma lowerVol_slab {M : Set (Euc d)} (hMm : MeasurableSet M) (hMf : volume M ≠ ⊤) (x : Euc d)
    {p q : ℝ} (hpq : p ≤ q) :
    lowerVol M x q = lowerVol M x p + (volume (M ∩ {v | p < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ q})).toReal := by
  unfold lowerVol
  have hdisj : Disjoint (M ∩ {v | ⟪v, x⟫ ≤ p}) (M ∩ {v | p < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ q}) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h1⟩ ⟨-, h2, -⟩
    exact absurd h1 (not_le.mpr h2)
  have hunion : M ∩ {v | ⟪v, x⟫ ≤ q} =
      (M ∩ {v | ⟪v, x⟫ ≤ p}) ∪ (M ∩ {v | p < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ q}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hq⟩
      by_cases h : ⟪v, x⟫ ≤ p
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, lt_of_not_ge h, hq⟩
    · rintro (⟨hv, h⟩ | ⟨hv, -, h⟩)
      · exact ⟨hv, h.trans hpq⟩
      · exact ⟨hv, h⟩
  rw [hunion, measure_union hdisj (hMm.inter (measurableSet_slab x p q))]
  exact ENNReal.toReal_add (ne_top_of_le_ne_top hMf (measure_mono Set.inter_subset_left))
    (ne_top_of_le_ne_top hMf (measure_mono Set.inter_subset_left))

/-- Slab bound valid for every thickness: `Vol(slab) ≤ (2 d w / L) Vol(M)`. -/
lemma slab_lipschitz (hd : 1 ≤ d) {M : Set (Euc d)} (hMc : Convex ℝ M) (hMm : MeasurableSet M)
    (hMf : volume M ≠ ⊤) {x uL uR : Euc d} (hx : x ≠ 0) (huL : uL ∈ M) (huR : uR ∈ M)
    (hmin : ∀ v ∈ M, ⟪uL, x⟫ ≤ ⟪v, x⟫) (hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ ⟪uR, x⟫)
    (hL : 0 < ⟪uR, x⟫ - ⟪uL, x⟫) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w})).toReal ≤
      2 * d * w / (⟪uR, x⟫ - ⟪uL, x⟫) * (volume M).toReal := by
  set L := ⟪uR, x⟫ - ⟪uL, x⟫ with hL_def
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases hw.lt_or_eq with hw | hw
  · by_cases hsmall : d * w ≤ L / 2
    · have hpos : 0 < L + w - d * w := by linarith
      have h := thin_slab hd hMc hMm hx huL huR hmin hmax t hw hpos
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMf) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
      rw [div_le_div_iff₀ hpos hL]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ d) hw.le)
        (by linarith : (0:ℝ) ≤ L - 2 * d * w + 2 * w)]
    · have h1 : (volume (M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w})).toReal ≤ (volume M).toReal :=
        ENNReal.toReal_mono hMf (measure_mono Set.inter_subset_left)
      refine h1.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg ?_)
      rw [le_div_iff₀ hL]; linarith
  · subst hw
    have : M ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + 0} = ∅ := by
      ext v; simp only [add_zero, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _ h1 h2; linarith
    rw [this]; simp

/-- **Intermediate value for cut volumes.** For a compact convex nonempty `K`, `z > 0`, `x ≠ 0`
and `θ ∈ [0,1]`, some level `p` cuts off exactly the fraction `θ` of `Vol(K + z𝔹)` below. -/
lemma exists_lower_frac {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) {x : Euc d} (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ∃ p, volume ((K + z • unitBall d) ∩ {v | ⟪v, x⟫ ≤ p}) = ENNReal.ofReal θ * steiner K z := by
  have hd := d_pos_of_ne_zero' hx
  set M := K + z • unitBall d with hM
  have hMc := convex_steinerSet hKcv z
  have hMm := measurableSet_steinerSet hKc z
  have hMf : volume M ≠ ⊤ := steiner_ne_top' hKc z
  obtain ⟨uL, huL, uR, huR, hL, hR⟩ := steinerSet_extremes hKc hKne hx hz.le
  have hmin : ∀ v ∈ M, ⟪uL, x⟫ ≤ ⟪v, x⟫ := by
    intro v hv; rw [hL]; exact (steinerSet_level hKc x hz.le hv).1
  have hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ ⟪uR, x⟫ := by
    intro v hv; rw [hR]; exact (steinerSet_level hKc x hz.le hv).2
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hLpos : 0 < ⟪uR, x⟫ - ⟪uL, x⟫ := by
    rw [hL, hR]; have := width_nonneg hKc hKne x; unfold width at this
    nlinarith [mul_pos hz hxn]
  set C := 2 * d / (⟪uR, x⟫ - ⟪uL, x⟫) * (volume M).toReal with hC
  have hC0 : 0 ≤ C := by positivity
  have hlip : ∀ p q, |lowerVol M x q - lowerVol M x p| ≤ C * |q - p| := by
    have key : ∀ p q, p ≤ q → |lowerVol M x q - lowerVol M x p| ≤ C * |q - p| := by
      intro p q hpq
      rw [lowerVol_slab hMm hMf x hpq, add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (by linarith)]
      have := slab_lipschitz hd hMc hMm hMf hx huL huR hmin hmax hLpos p (w := q - p) (by linarith)
      rw [add_sub_cancel] at this
      calc _ ≤ _ := this
        _ = C * (q - p) := by rw [hC]; ring
    intro p q
    rcases le_total p q with h | h
    · exact key p q h
    · rw [abs_sub_comm, abs_sub_comm q p]; exact key q p h
  have hcont : Continuous (lowerVol M x) := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨C, hC0⟩) _).continuous
    intro p q
    simp only [Real.dist_eq]
    have := hlip q p
    exact this
  -- endpoints
  have hlow : lowerVol M x (⟪uL, x⟫ - 1) = 0 := by
    unfold lowerVol
    have : M ∩ {v | ⟪v, x⟫ ≤ ⟪uL, x⟫ - 1} = ∅ := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro hv; have := hmin v hv; linarith
    rw [this]; simp
  have hhigh : lowerVol M x ⟪uR, x⟫ = (volume M).toReal := by
    unfold lowerVol
    congr 2
    ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact hmax v
  have hab : ⟪uL, x⟫ - 1 ≤ ⟪uR, x⟫ := by have := hmin uR huR; linarith
  have hθV : θ * (volume M).toReal ∈ Set.Icc (lowerVol M x (⟪uL, x⟫ - 1)) (lowerVol M x ⟪uR, x⟫) := by
    rw [hlow, hhigh]
    exact ⟨by positivity, mul_le_of_le_one_left ENNReal.toReal_nonneg hθ1⟩
  obtain ⟨p, -, hp⟩ := intermediate_value_Icc hab hcont.continuousOn hθV
  refine ⟨p, ?_⟩
  unfold lowerVol at hp
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hMf (measure_mono Set.inter_subset_left)), hp,
    ENNReal.ofReal_mul hθ0, ENNReal.ofReal_toReal hMf]
  rfl

/-! ### Volume bounds and the logarithmic potential -/

lemma steiner_mono {K K' : Set (Euc d)} (h : K ⊆ K') (z : ℝ) : steiner K z ≤ steiner K' z :=
  measure_mono (Set.add_subset_add_right h)

lemma closedBall_subset_steinerSet {K : Set (Euc d)} {k : Euc d} (hk : k ∈ K) {z : ℝ} (hz : 0 < z) :
    Metric.closedBall k z ⊆ K + z • unitBall d := by
  intro v hv
  refine ⟨k, hk, v - k, ⟨z⁻¹ • (v - k), ?_, ?_⟩, by abel⟩
  · simp only [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hz]
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    rw [inv_mul_le_iff₀ hz]; linarith
  · simp only [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

lemma steinerSet_subset_ball {K : Set (Euc d)} (hK : K ⊆ unitBall d) {z : ℝ} (hz : 0 ≤ z) :
    K + z • unitBall d ⊆ Metric.closedBall 0 (1 + z) := by
  rintro v ⟨k, hk, u, hu, rfl⟩
  have h1 : ‖k‖ ≤ 1 := by simpa [unitBall] using hK hk
  have h2 := mem_unitBall_smul hu hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le _ _).trans (by linarith)

lemma volume_closedBall_eq (c : Euc d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ d) * volume (unitBall d) := by
  rw [Measure.addHaar_closedBall' _ _ hr, finrank_euclideanSpace, Fintype.card_fin]; rfl

lemma unitBall_vol_pos : 0 < volume (unitBall d) :=
  Metric.measure_closedBall_pos _ _ one_pos

lemma unitBall_vol_ne_top : volume (unitBall d) ≠ ⊤ :=
  (isCompact_closedBall (0 : Euc d) 1).measure_lt_top.ne

lemma steiner_ge {K : Set (Euc d)} (hne : K.Nonempty) {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (z ^ d) * volume (unitBall d) ≤ steiner K z := by
  obtain ⟨k, hk⟩ := hne
  rw [← volume_closedBall_eq k hz.le]
  exact measure_mono (closedBall_subset_steinerSet hk hz)

lemma steiner_le {K : Set (Euc d)} (hK : K ⊆ unitBall d) {z : ℝ} (hz : 0 ≤ z) :
    steiner K z ≤ ENNReal.ofReal ((1 + z) ^ d) * volume (unitBall d) := by
  rw [← volume_closedBall_eq 0 (by linarith)]
  exact measure_mono (steinerSet_subset_ball hK hz)

/-- `ω_d = Vol(𝔹)` as a real number. -/
noncomputable def omega (d : ℕ) : ℝ := (volume (unitBall d)).toReal

lemma omega_pos : 0 < omega d := ENNReal.toReal_pos unitBall_vol_pos.ne' unitBall_vol_ne_top

/-- The logarithmic Steiner potential `ψ(K, z) = log(Vol(K + z𝔹) / Vol(z𝔹))`. -/
noncomputable def psi (K : Set (Euc d)) (z : ℝ) : ℝ :=
  Real.log ((steiner K z).toReal / (z ^ d * omega d))

lemma steiner_toReal_ge {K : Set (Euc d)} (hKc : IsCompact K) (hne : K.Nonempty) {z : ℝ}
    (hz : 0 < z) : z ^ d * omega d ≤ (steiner K z).toReal := by
  have h := ENNReal.toReal_mono (steiner_ne_top' hKc z) (steiner_ge hne hz)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

lemma steiner_toReal_le {K : Set (Euc d)} (hK : K ⊆ unitBall d) {z : ℝ} (hz : 0 ≤ z) :
    (steiner K z).toReal ≤ (1 + z) ^ d * omega d := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBall_vol_ne_top)
    (steiner_le hK hz)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

lemma psi_nonneg {K : Set (Euc d)} (hKc : IsCompact K) (hne : K.Nonempty) {z : ℝ} (hz : 0 < z) :
    0 ≤ psi K z := by
  unfold psi
  apply Real.log_nonneg
  rw [le_div_iff₀ (by have := omega_pos (d := d); positivity), one_mul]
  exact steiner_toReal_ge hKc hne hz

lemma psi_le {K : Set (Euc d)} (hK : K ⊆ unitBall d) {z : ℝ} (hz : 0 < z) :
    psi K z ≤ d * Real.log ((1 + z) / z) := by
  have hω := omega_pos (d := d)
  unfold psi
  rw [← Real.log_pow]
  rcases (ENNReal.toReal_nonneg (a := steiner K z)).lt_or_eq with h | h
  · apply Real.log_le_log (by positivity)
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := steiner_toReal_le hK hz.le
    nlinarith [pow_pos hz d]
  · rw [← h, zero_div, Real.log_zero]; exact Real.log_nonneg (by
      rw [div_pow, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hz.le (by linarith) d)

lemma psi_mono {K K' : Set (Euc d)} (h : K ⊆ K') (hKc : IsCompact K) (hK'c : IsCompact K')
    (hne : K.Nonempty) {z : ℝ} (hz : 0 < z) : psi K z ≤ psi K' z := by
  have hω := omega_pos (d := d)
  unfold psi
  apply Real.log_le_log
  · have := steiner_toReal_ge hKc hne hz
    exact div_pos (lt_of_lt_of_le (by positivity) this) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact ENNReal.toReal_mono (steiner_ne_top' hK'c z) (steiner_mono h z)

lemma psi_cut {K K' : Set (Euc d)} (hKc : IsCompact K) (hK'c : IsCompact K')
    (hne : K'.Nonempty) {z : ℝ} (hz : 0 < z) {c : ℝ} (hc : 0 < c)
    (h : steiner K' z ≤ ENNReal.ofReal c * steiner K z) : psi K' z ≤ psi K z + Real.log c := by
  have hω := omega_pos (d := d)
  have hpos' := steiner_toReal_ge hK'c hne hz
  have hne' : K.Nonempty := by
    by_contra hK
    rw [Set.not_nonempty_iff_eq_empty] at hK
    subst hK
    have : steiner (∅ : Set (Euc d)) z = 0 := by simp [steiner]
    rw [this, mul_zero, nonpos_iff_eq_zero] at h
    rw [h] at hpos'; simp at hpos'
    have := pow_pos hz d; nlinarith
  have hpos := steiner_toReal_ge hKc hne' hz
  have hp1 : 0 < (steiner K z).toReal / (z ^ d * omega d) :=
    div_pos (lt_of_lt_of_le (by positivity) hpos) (by positivity)
  have hp2 : 0 < (steiner K' z).toReal / (z ^ d * omega d) :=
    div_pos (lt_of_lt_of_le (by positivity) hpos') (by positivity)
  unfold psi
  rw [add_comm, ← Real.log_mul hc.ne' hp1.ne']
  apply Real.log_le_log hp2
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (steiner_ne_top' hKc z)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h2

end CtxBilateralTrade.Work

namespace CtxBilateralTrade.Work
variable {d : ℕ}

lemma half_add_half' (V : ENNReal) : ENNReal.ofReal (1 / 2) * V + ENNReal.ofReal (1 / 2) * V = V := by
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma vol_upper_eq' (M : Set (Euc d)) {x : Euc d} (hx : x ≠ 0) (p : ℝ) :
    volume (M ∩ {v | p ≤ ⟪v, x⟫}) = volume (M ∩ {v | p < ⟪v, x⟫}) := by
  apply le_antisymm
  · calc volume (M ∩ {v | p ≤ ⟪v, x⟫})
        ≤ volume (M ∩ {v | p < ⟪v, x⟫} ∪ {v | ⟪v, x⟫ = p}) := by
          apply measure_mono
          rintro v ⟨hvM, hv⟩
          rcases (show p ≤ ⟪v, x⟫ from hv).lt_or_eq with h | h
          · exact Or.inl ⟨hvM, h⟩
          · exact Or.inr h.symm
      _ ≤ volume (M ∩ {v | p < ⟪v, x⟫}) + volume {v : Euc d | ⟪v, x⟫ = p} := measure_union_le _ _
      _ = _ := by rw [hyperplane_null hx, add_zero]
  · apply measure_mono
    rintro v ⟨hvM, hv⟩
    exact ⟨hvM, (show p < ⟪v, x⟫ from hv).le⟩

/-- Upper-fraction version of the intermediate value lemma. -/
lemma exists_upper_frac {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) {x : Euc d} (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ∃ p, volume ((K + z • unitBall d) ∩ {v | p ≤ ⟪v, x⟫}) = ENNReal.ofReal θ * steiner K z := by
  obtain ⟨p, hp⟩ := exists_lower_frac hKc hKcv hKne hx hz (θ := 1 - θ) (by linarith) (by linarith)
  refine ⟨p, ?_⟩
  have hsplit := vol_split (K + z • unitBall d) x p
  change _ = steiner K z at hsplit
  rw [vol_upper_eq' _ hx]
  have hV := steiner_ne_top' hKc z
  have e : ENNReal.ofReal (1 - θ) * steiner K z + ENNReal.ofReal θ * steiner K z = steiner K z := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hθ0]; simp
  rw [hp] at hsplit
  have h2 : ENNReal.ofReal (1 - θ) * steiner K z + volume ((K + z • unitBall d) ∩ {v | p < ⟪v, x⟫}) =
      ENNReal.ofReal (1 - θ) * steiner K z + ENNReal.ofReal θ * steiner K z := by
    rw [e]; exact hsplit
  exact (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)).mp h2

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace

namespace CtxBilateralTrade.Work

/-- A deterministic policy with internal state `σ`: initial state, action (prices) as a function
of the state and the current context, and state update from the context and the feedback. -/
structure Policy (d : ℕ) (σ F : Type) where
  init : σ
  act : σ → Euc d → ℝ × ℝ
  upd : σ → Euc d → F → σ

variable {d : ℕ} {σ F : Type}

/-- The state reconstructed from the observable history. -/
def Policy.state (π : Policy d σ F) : (t : ℕ) → (Fin t → Euc d) → (Fin t → F) → σ
  | 0, _, _ => π.init
  | t + 1, xs, fs =>
      π.upd (π.state t (Fin.init xs) (Fin.init fs)) (xs (Fin.last t)) (fs (Fin.last t))

/-- The deterministic algorithm induced by a policy. -/
def Policy.alg (π : Policy d σ F) : DetAlgorithm d F :=
  fun t xs fs => π.act (π.state t (Fin.init xs) fs) (xs (Fin.last t))

/-- The state of the run of `π` on `I` before round `t`. -/
noncomputable def Policy.run (π : Policy d σ F) (fb : FeedbackModel F) (I : Instance d) (t : ℕ) : σ :=
  π.state t (fun i => I.x i) (history fb π.alg I t)

lemma Policy.prices_eq (π : Policy d σ F) (fb : FeedbackModel F) (I : Instance d) (t : ℕ) :
    prices fb π.alg I t = π.act (π.run fb I t) (I.x t) := rfl

lemma Policy.run_zero (π : Policy d σ F) (fb : FeedbackModel F) (I : Instance d) :
    π.run fb I 0 = π.init := rfl

lemma Policy.run_succ (π : Policy d σ F) (fb : FeedbackModel F) (I : Instance d) (t : ℕ) :
    π.run fb I (t + 1) =
      π.upd (π.run fb I t) (I.x t) (fb (I.sv t) (I.bv t) (π.act (π.run fb I t) (I.x t))) := by
  unfold Policy.run
  rw [history]
  simp only [Policy.state, Fin.init_snoc, Fin.snoc_last]
  rfl

/-- Telescoping. -/
lemma sum_le_of_potential (T : ℕ) (loss Φ : ℕ → ℝ) (h : ∀ t < T, loss t ≤ Φ t - Φ (t + 1))
    (hT : 0 ≤ Φ T) : ∑ t ∈ Finset.range T, loss t ≤ Φ 0 := by
  have : ∀ n ≤ T, ∑ t ∈ Finset.range n, loss t ≤ Φ 0 - Φ n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have := h n (by omega)
      linarith
  have := this T le_rfl
  linarith

lemma gftRegret_eq (fb : FeedbackModel F) (A : DetAlgorithm d F) (I : Instance d) (T : ℕ) :
    gftRegret fb A I T = ∑ t ∈ Finset.range T,
      (max (I.bv t - I.sv t) 0 - gft I t (prices fb A I t)) := by
  unfold gftRegret benchmark; rw [Finset.sum_sub_distrib]

lemma profitRegret_eq (fb : FeedbackModel F) (A : DetAlgorithm d F) (I : Instance d) (T : ℕ) :
    profitRegret fb A I T = ∑ t ∈ Finset.range T,
      (max (I.bv t - I.sv t) 0 - profit I t (prices fb A I t)) := by
  unfold profitRegret benchmark; rw [Finset.sum_sub_distrib]

lemma inner_b_sub_s (I : Instance d) (t : ℕ) : ⟪I.b - I.s, I.x t⟫ = I.bv t - I.sv t := by
  rw [inner_sub_left]; rfl

lemma gft_eq (I : Instance d) (t : ℕ) (pq : ℝ × ℝ) :
    gft I t pq = if I.sv t ≤ pq.1 ∧ pq.2 ≤ I.bv t then I.bv t - I.sv t else 0 := by
  unfold gft Trades; rw [inner_b_sub_s]
  by_cases h : I.sv t ≤ pq.1 ∧ pq.2 ≤ I.bv t <;> simp only [h, if_true, if_false]

lemma profit_eq (I : Instance d) (t : ℕ) (pq : ℝ × ℝ) :
    profit I t pq = if I.sv t ≤ pq.1 ∧ pq.2 ≤ I.bv t then pq.2 - pq.1 else 0 := by
  unfold profit Trades
  by_cases h : I.sv t ≤ pq.1 ∧ pq.2 ≤ I.bv t <;> simp only [h, if_true, if_false]

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

noncomputable section

variable {d : ℕ}

/-! ### Dyadic index -/

/-- The integer `i` with `2^{-(i+1)} < w ≤ 2^{-i}`. -/
def idx (w : ℝ) : ℤ := ⌊-Real.logb 2 w⌋

lemma idx_spec {w : ℝ} (hw : 0 < w) :
    w ≤ (2 : ℝ) ^ (-idx w) ∧ (2 : ℝ) ^ (-(idx w + 1)) < w := by
  set y := -Real.logb 2 w with hy
  have h1 : (idx w : ℝ) ≤ y := Int.floor_le y
  have h2 : y < idx w + 1 := Int.lt_floor_add_one y
  have hw' : w = (2 : ℝ) ^ (-y) := by
    rw [hy, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hw]
  constructor
  · calc w = (2 : ℝ) ^ (-y) := hw'
      _ ≤ (2 : ℝ) ^ (((-idx w : ℤ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = (2 : ℝ) ^ (-idx w) := Real.rpow_intCast _ _
  · calc (2 : ℝ) ^ (-(idx w + 1)) = (2 : ℝ) ^ (((-(idx w + 1) : ℤ)) : ℝ) := (Real.rpow_intCast _ _).symm
      _ < (2 : ℝ) ^ (-y) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
      _ = w := hw'.symm

lemma idx_ge_neg_one {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 2) : -1 ≤ idx w := by
  have h := (idx_spec hw).2
  by_contra hlt
  push Not at hlt
  have : -(idx w + 1) ≥ 1 := by omega
  have h3 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (-(idx w + 1)) :=
    zpow_le_zpow_right₀ (by norm_num) this
  rw [zpow_one] at h3
  linarith

/-! ### Half-space cuts and the invariant -/

def cutLe (K : Set (Euc d)) (x : Euc d) (p : ℝ) : Set (Euc d) := {v | v ∈ K ∧ ⟪v, x⟫ ≤ p}
def cutGe (K : Set (Euc d)) (x : Euc d) (p : ℝ) : Set (Euc d) := {v | v ∈ K ∧ p ≤ ⟪v, x⟫}

lemma cutLe_subset (K : Set (Euc d)) (x : Euc d) (p : ℝ) : cutLe K x p ⊆ K := fun _ h => h.1
lemma cutGe_subset (K : Set (Euc d)) (x : Euc d) (p : ℝ) : cutGe K x p ⊆ K := fun _ h => h.1

/-- Invariant of a confidence region containing the true vector `u`. -/
structure Good (K : Set (Euc d)) (u : Euc d) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  sub : K ⊆ unitBall d
  mem : u ∈ K

lemma Good.nonempty {K : Set (Euc d)} {u : Euc d} (h : Good K u) : K.Nonempty := ⟨u, h.mem⟩

lemma good_ball {u : Euc d} (hu : u ∈ unitBall d) : Good (unitBall d) u :=
  ⟨isCompact_closedBall _ _, convex_closedBall _ _, le_rfl, hu⟩

lemma Good.cutLe {K : Set (Euc d)} {u : Euc d} (h : Good K u) (x : Euc d) (p : ℝ)
    (hu : ⟪u, x⟫ ≤ p) : Good (cutLe K x p) u where
  compact := h.compact.inter_right (isClosed_le (continuous_level x) continuous_const)
  convex := by
    intro a ha b hb s t hs ht hst
    refine ⟨h.convex ha.1 hb.1 hs ht hst, ?_⟩
    show ⟪s • a + t • b, x⟫ ≤ p
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have h1 := mul_le_mul_of_nonneg_left (show ⟪a, x⟫ ≤ p from ha.2) hs
    have h2 := mul_le_mul_of_nonneg_left (show ⟪b, x⟫ ≤ p from hb.2) ht
    have : s * p + t * p = p := by rw [← add_mul, hst, one_mul]
    linarith
  sub := (cutLe_subset K x p).trans h.sub
  mem := ⟨h.mem, hu⟩

lemma Good.cutGe {K : Set (Euc d)} {u : Euc d} (h : Good K u) (x : Euc d) (p : ℝ)
    (hu : p ≤ ⟪u, x⟫) : Good (cutGe K x p) u where
  compact := h.compact.inter_right (isClosed_le continuous_const (continuous_level x))
  convex := by
    intro a ha b hb s t hs ht hst
    refine ⟨h.convex ha.1 hb.1 hs ht hst, ?_⟩
    show p ≤ ⟪s • a + t • b, x⟫
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have h1 := mul_le_mul_of_nonneg_left (show p ≤ ⟪a, x⟫ from ha.2) hs
    have h2 := mul_le_mul_of_nonneg_left (show p ≤ ⟪b, x⟫ from hb.2) ht
    have : s * p + t * p = p := by rw [← add_mul, hst, one_mul]
    linarith
  sub := (cutGe_subset K x p).trans h.sub
  mem := ⟨h.mem, hu⟩

lemma inner_le_one_of_mem {v x : Euc d} (hv : v ∈ unitBall d) (hx : x ∈ unitBall d) :
    |⟪v, x⟫| ≤ 1 := by
  have h1 : ‖v‖ ≤ 1 := by simpa [unitBall] using hv
  have h2 : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  calc |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma Good.projLow_le {K : Set (Euc d)} {u : Euc d} (h : Good K u) (x : Euc d) :
    projLow K x ≤ ⟪u, x⟫ := Work.projLow_le h.compact x h.mem

lemma Good.le_projHigh {K : Set (Euc d)} {u : Euc d} (h : Good K u) (x : Euc d) :
    ⟪u, x⟫ ≤ projHigh K x := Work.le_projHigh h.compact x h.mem

lemma Good.projHigh_le_one {K : Set (Euc d)} {u : Euc d} (h : Good K u) {x : Euc d}
    (hx : x ∈ unitBall d) : projHigh K x ≤ 1 := by
  apply csSup_le (h.nonempty.image _)
  rintro _ ⟨v, hv, rfl⟩
  exact (abs_le.mp (inner_le_one_of_mem (h.sub hv) hx)).2

lemma Good.neg_one_le_projLow {K : Set (Euc d)} {u : Euc d} (h : Good K u) {x : Euc d}
    (hx : x ∈ unitBall d) : -1 ≤ projLow K x := by
  apply le_csInf (h.nonempty.image _)
  rintro _ ⟨v, hv, rfl⟩
  exact (abs_le.mp (inner_le_one_of_mem (h.sub hv) hx)).1

lemma Good.width_le_two {K : Set (Euc d)} {u : Euc d} (h : Good K u) {x : Euc d}
    (hx : x ∈ unitBall d) : width K x ≤ 2 := by
  have := h.projHigh_le_one hx; have := h.neg_one_le_projLow hx; unfold width; linarith

lemma Good.width_nonneg {K : Set (Euc d)} {u : Euc d} (h : Good K u) (x : Euc d) :
    0 ≤ width K x := Work.width_nonneg h.compact h.nonempty x

lemma width_zero_of_x_zero {K : Set (Euc d)} {u : Euc d} (h : Good K u) : width K 0 = 0 := by
  unfold width projHigh projLow proj
  have : (fun v : Euc d => ⟪v, (0 : Euc d)⟫) '' K = {0} := by
    ext r; simp only [inner_zero_right, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨u, h.mem, rfl⟩
  rw [this]; simp

lemma ne_zero_of_width_pos {K : Set (Euc d)} {u : Euc d} (h : Good K u) {x : Euc d}
    (hw : 0 < width K x) : x ≠ 0 := by
  rintro rfl; rw [width_zero_of_x_zero h] at hw; exact lt_irrefl _ hw

/-! ### Balanced prices -/

/-- Seller-balanced price: half of `Vol(K + z𝔹)` lies below it. -/
def balLow (K : Set (Euc d)) (x : Euc d) (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ p} =
      ENNReal.ofReal (1 / 2) * steiner K z then h.choose else 0

/-- Buyer-balanced price: half of `Vol(K + z𝔹)` lies above it. -/
def balHigh (K : Set (Euc d)) (x : Euc d) (z : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ p ≤ ⟪v, x⟫} =
      ENNReal.ofReal (1 / 2) * steiner K z then h.choose else 0

lemma balLow_spec {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) :
    volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ balLow K x z} =
      ENNReal.ofReal (1 / 2) * steiner K z := by
  have h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ p} =
      ENNReal.ofReal (1 / 2) * steiner K z :=
    exists_lower_frac hKc hKcv hKne hx hz (by norm_num) (by norm_num)
  unfold balLow; rw [dif_pos h]; exact h.choose_spec

lemma balHigh_spec {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) :
    volume {v | v ∈ K + z • unitBall d ∧ balHigh K x z ≤ ⟪v, x⟫} =
      ENNReal.ofReal (1 / 2) * steiner K z := by
  have h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ p ≤ ⟪v, x⟫} =
      ENNReal.ofReal (1 / 2) * steiner K z :=
    exists_upper_frac hKc hKcv hKne hx hz (by norm_num) (by norm_num)
  unfold balHigh; rw [dif_pos h]; exact h.choose_spec

/-! ### Sums -/

lemma sum_geom_half (n : ℕ) : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have : ∀ n, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j + 2 * (1 / 2 : ℝ) ^ n = 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have := this n; have : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma sum_j_geom_half (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
  have : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) * (1 / 2 : ℝ) ^ j + 2 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n = 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; push_cast; linarith
  have := this n; have : 0 ≤ 2 * ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma nat_mul_half_pow_le_one (T : ℕ) : (T : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 := by
  have h : (T : ℝ) < 2 ^ T := by exact_mod_cast Nat.lt_two_pow_self
  rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; linarith

lemma log_four_thirds : 1 / 4 ≤ Real.log (4 / 3) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have e : Real.log (4 / 3) = -Real.log (3 / 4) := by
    rw [← Real.log_inv]; norm_num
  linarith

end

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

variable {d : ℕ}

/-- Cap lemma (lower cap): shrinking `M` towards a point `uL` by `β` stays in `M` and below level
`⟨uL,x⟩ + β (b - ⟨uL,x⟩)`. -/
lemma cap_lower {M : Set (Euc d)} (hMc : Convex ℝ M) {x uL : Euc d} (huL : uL ∈ M) {b : ℝ}
    (hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ b) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ENNReal.ofReal (β ^ d) * volume M ≤
      volume (M ∩ {v | ⟪v, x⟫ ≤ ⟪uL, x⟫ + β * (b - ⟪uL, x⟫)}) := by
  rw [← volume_homothety uL h0 M]
  apply measure_mono
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨homothety_mem hMc huL hv h0 h1, ?_⟩
  show ⟪AffineMap.homothety uL β v, x⟫ ≤ _
  rw [inner_homothety]
  have := hmax v hv
  have : β * (⟪v, x⟫ - ⟪uL, x⟫) ≤ β * (b - ⟪uL, x⟫) := mul_le_mul_of_nonneg_left (by linarith) h0
  linarith

lemma cap_upper {M : Set (Euc d)} (hMc : Convex ℝ M) {x uR : Euc d} (huR : uR ∈ M) {a : ℝ}
    (hmin : ∀ v ∈ M, a ≤ ⟪v, x⟫) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ENNReal.ofReal (β ^ d) * volume M ≤
      volume (M ∩ {v | ⟪uR, x⟫ - β * (⟪uR, x⟫ - a) ≤ ⟪v, x⟫}) := by
  rw [← volume_homothety uR h0 M]
  apply measure_mono
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨homothety_mem hMc huR hv h0 h1, ?_⟩
  show _ ≤ ⟪AffineMap.homothety uR β v, x⟫
  rw [inner_homothety]
  have := hmin v hv
  have : β * (⟪v, x⟫ - ⟪uR, x⟫) ≥ β * (a - ⟪uR, x⟫) := mul_le_mul_of_nonneg_left (by linarith) h0
  linarith

lemma ennreal_one_sub_mul {V X : ENNReal} (hV : V ≠ ⊤) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {Y : ENNReal} (hsum : X + Y = V) (hX : ENNReal.ofReal q * V ≤ X) :
    Y ≤ ENNReal.ofReal (1 - q) * V := by
  have hXf : X ≠ ⊤ := ne_top_of_le_ne_top hV (hsum ▸ le_self_add)
  have hY : Y = V - X := by
    rw [← hsum, ENNReal.add_sub_cancel_left hXf]
  rw [hY]
  calc V - X ≤ V - ENNReal.ofReal q * V := tsub_le_tsub_left hX V
    _ = ENNReal.ofReal (1 - q) * V := by
      rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one, ENNReal.sub_mul (fun _ _ => hV), one_mul]

/-- **Lemma 4.5 (compact convex, closed half-spaces), upper cut.** If `c` is at least an `α` fraction
of the projection above its minimum and `0 ≤ z ≤ α · width`, cutting `K` to `{⟨v,x⟩ ≥ c}` lowers
the Steiner potential by the factor `1 - (α/(1+2α))^d`. -/
lemma steiner_cutGe_cap {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) {x : Euc d} (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1) {α z c : ℝ} (hα : 0 ≤ α)
    (hz0 : 0 ≤ z) (hz : z ≤ α * width K x) (hc : projLow K x + α * width K x ≤ c) :
    steiner {v | v ∈ K ∧ c ≤ ⟪v, x⟫} z ≤
      ENNReal.ofReal (1 - (α / (1 + 2 * α)) ^ d) * steiner K z := by
  set M := K + z • unitBall d
  set β := α / (1 + 2 * α) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by linarith)]; linarith
  obtain ⟨uL, huL, uR, huR, hL, hR⟩ := steinerSet_extremes hKc hKne hx0 hz0
  have hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ ⟪uR, x⟫ := by
    intro v hv; rw [hR]; exact (steinerSet_level hKc x hz0 hv).2
  have hcap := cap_lower (convex_steinerSet hKcv z) huL hmax hβ0 hβ1
  set c' := c - z * ‖x‖
  have hzx : z * ‖x‖ ≤ α * width K x := (mul_le_of_le_one_right hz0 hx1).trans hz
  have hwid := width_nonneg hKc hKne x
  have hlev : ⟪uL, x⟫ + β * (⟪uR, x⟫ - ⟪uL, x⟫) ≤ c' := by
    rw [hL, hR]
    have e : projHigh K x + z * ‖x‖ - (projLow K x - z * ‖x‖) = width K x + 2 * (z * ‖x‖) := by
      unfold width; ring
    rw [e]
    have h1 : β * (width K x + 2 * (z * ‖x‖)) ≤ β * (width K x + 2 * (α * width K x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    have h2 : β * (width K x + 2 * (α * width K x)) = α * width K x := by
      rw [hβ]; field_simp
    simp only [c']; linarith
  have hlow : ENNReal.ofReal (β ^ d) * steiner K z ≤ volume (M ∩ {v | ⟪v, x⟫ ≤ c'}) :=
    hcap.trans (measure_mono (fun v hv => ⟨hv.1, (show _ ≤ _ from hv.2).trans hlev⟩))
  have hsplit := vol_split M x c'
  have hup : volume (M ∩ {v | c' < ⟪v, x⟫}) ≤ ENNReal.ofReal (1 - β ^ d) * steiner K z :=
    ennreal_one_sub_mul (steiner_ne_top' hKc z) (pow_nonneg hβ0 d) (pow_le_one₀ hβ0 hβ1) hsplit hlow
  calc steiner {v | v ∈ K ∧ c ≤ ⟪v, x⟫} z ≤ volume (M ∩ {v | c' ≤ ⟪v, x⟫}) := by
        apply measure_mono
        rintro _ ⟨k, ⟨hk, hkc⟩, u, hu, rfl⟩
        refine ⟨Set.add_mem_add hk hu, ?_⟩
        have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz0)
        show c - z * ‖x‖ ≤ ⟪k + u, x⟫
        rw [inner_add_left]; linarith [h3.1]
    _ = volume (M ∩ {v | c' < ⟪v, x⟫}) := vol_upper_eq' M hx0 c'
    _ ≤ _ := hup

/-- Lower-cut version of the cap bound. -/
lemma steiner_cutLe_cap {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) {x : Euc d} (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1) {α z c : ℝ} (hα : 0 ≤ α)
    (hz0 : 0 ≤ z) (hz : z ≤ α * width K x) (hc : c ≤ projHigh K x - α * width K x) :
    steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ c} z ≤
      ENNReal.ofReal (1 - (α / (1 + 2 * α)) ^ d) * steiner K z := by
  set M := K + z • unitBall d
  set β := α / (1 + 2 * α) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by linarith)]; linarith
  obtain ⟨uL, huL, uR, huR, hL, hR⟩ := steinerSet_extremes hKc hKne hx0 hz0
  have hmin : ∀ v ∈ M, ⟪uL, x⟫ ≤ ⟪v, x⟫ := by
    intro v hv; rw [hL]; exact (steinerSet_level hKc x hz0 hv).1
  have hcap := cap_upper (convex_steinerSet hKcv z) huR hmin hβ0 hβ1
  set c' := c + z * ‖x‖
  have hzx : z * ‖x‖ ≤ α * width K x := (mul_le_of_le_one_right hz0 hx1).trans hz
  have hwid := width_nonneg hKc hKne x
  have hlev : c' ≤ ⟪uR, x⟫ - β * (⟪uR, x⟫ - ⟪uL, x⟫) := by
    rw [hL, hR]
    have e : projHigh K x + z * ‖x‖ - (projLow K x - z * ‖x‖) = width K x + 2 * (z * ‖x‖) := by
      unfold width; ring
    rw [e]
    have h1 : β * (width K x + 2 * (z * ‖x‖)) ≤ β * (width K x + 2 * (α * width K x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    have h2 : β * (width K x + 2 * (α * width K x)) = α * width K x := by
      rw [hβ]; field_simp
    simp only [c']; linarith
  have hhigh : ENNReal.ofReal (β ^ d) * steiner K z ≤ volume (M ∩ {v | c' < ⟪v, x⟫}) := by
    calc ENNReal.ofReal (β ^ d) * steiner K z
        ≤ volume (M ∩ {v | ⟪uR, x⟫ - β * (⟪uR, x⟫ - ⟪uL, x⟫) ≤ ⟪v, x⟫}) := hcap
      _ ≤ volume (M ∩ {v | c' ≤ ⟪v, x⟫}) :=
          measure_mono (fun v hv => ⟨hv.1, hlev.trans (show _ ≤ _ from hv.2)⟩)
      _ = volume (M ∩ {v | c' < ⟪v, x⟫}) := vol_upper_eq' M hx0 c'
  have hsplit := vol_split M x c'
  rw [add_comm] at hsplit
  have hlo : volume (M ∩ {v | ⟪v, x⟫ ≤ c'}) ≤ ENNReal.ofReal (1 - β ^ d) * steiner K z :=
    ennreal_one_sub_mul (steiner_ne_top' hKc z) (pow_nonneg hβ0 d) (pow_le_one₀ hβ0 hβ1) hsplit hhigh
  calc steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ c} z ≤ volume (M ∩ {v | ⟪v, x⟫ ≤ c'}) := by
        apply measure_mono
        rintro _ ⟨k, ⟨hk, hkc⟩, u, hu, rfl⟩
        refine ⟨Set.add_mem_add hk hu, ?_⟩
        have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz0)
        show ⟪k + u, x⟫ ≤ c + z * ‖x‖
        rw [inner_add_left]; linarith [h3.2]
    _ ≤ _ := hlo

/-- Lemma 4.6 (weak overlap, middle price). -/
theorem lemma_4_6' {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hKne : K.Nonempty) (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ width K x / 2) :
    steiner {v | v ∈ K ∧ ⟪v, x⟫ ≤ (projLow K x + projHigh K x) / 2} z ≤
        ENNReal.ofReal (1 - (1 / 4 : ℝ) ^ d) * steiner K z ∧
      steiner {v | v ∈ K ∧ (projLow K x + projHigh K x) / 2 ≤ ⟪v, x⟫} z ≤
        ENNReal.ofReal (1 - (1 / 4 : ℝ) ^ d) * steiner K z := by
  have hx1' : ‖x‖ ≤ 1 := by simpa [unitBall] using hx1
  have e : (1 / 2 : ℝ) / (1 + 2 * (1 / 2)) = 1 / 4 := by norm_num
  constructor
  · have := steiner_cutLe_cap hKc hKcv hKne hx0 hx1' (α := 1 / 2) (by norm_num) hz0
      (by linarith) (c := (projLow K x + projHigh K x) / 2) (by unfold width; linarith)
    rwa [e] at this
  · have := steiner_cutGe_cap hKc hKcv hKne hx0 hx1' (α := 1 / 2) (by norm_num) hz0
      (by linarith) (c := (projLow K x + projHigh K x) / 2) (by unfold width; linarith)
    rwa [e] at this

/-- Lemma 4.7 (strong overlap). -/
theorem lemma_4_7' {S B : Set (Euc d)} (hSc : IsCompact S) (hScv : Convex ℝ S)
    (hSne : S.Nonempty) (hBc : IsCompact B) (hBcv : Convex ℝ B) (hBne : B.Nonempty)
    (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (hnotweakS : ¬ (width B x ≤ width S x ∧
      (projLow S x + projHigh S x) / 2 ≤ projLow B x))
    (hnotweakB : ¬ (width S x ≤ width B x ∧
      projHigh S x ≤ (projLow B x + projHigh B x) / 2))
    (p : ℝ) :
    (∀ z : ℝ, 0 ≤ z → z ≤ width S x / 4 →
      steiner {v | v ∈ S ∧ ⟪v, x⟫ ≤ p} z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S z) ∨
    (∀ z : ℝ, 0 ≤ z → z ≤ width B x / 4 →
      steiner {v | v ∈ B ∧ p ≤ ⟪v, x⟫} z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B z) := by
  have hx1' : ‖x‖ ≤ 1 := by simpa [unitBall] using hx1
  have e : (1 / 4 : ℝ) / (1 + 2 * (1 / 4)) = 1 / 6 := by norm_num
  have key : p ≤ projHigh S x - 1 / 4 * width S x ∨ projLow B x + 1 / 4 * width B x ≤ p := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rcases le_total (width B x) (width S x) with hw | hw
    · apply hnotweakS; refine ⟨hw, ?_⟩; unfold width at *; linarith
    · apply hnotweakB; refine ⟨hw, ?_⟩; unfold width at *; linarith
  rcases key with h | h
  · left; intro z hz0 hz
    have := steiner_cutLe_cap hSc hScv hSne hx0 hx1' (α := 1 / 4) (by norm_num) hz0
      (by linarith) h
    rwa [e] at this
  · right; intro z hz0 hz
    have := steiner_cutGe_cap hBc hBcv hBne hx0 hx1' (α := 1 / 4) (by norm_num) hz0
      (by linarith) h
    rwa [e] at this

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace
open MeasureTheory

namespace CtxBilateralTrade.Work

variable {d : ℕ} {σ F : Type}

/-! ### Finite seed spaces and the averaging identity -/

lemma sum_update_eq {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (i : ι) (G : (ι → β) → ℝ) :
    ∑ ω : ι → β, ∑ k : β, G (Function.update ω i k) = (Fintype.card β) * ∑ ω : ι → β, G ω := by
  set e := Equiv.funSplitAt i β
  have hu : ∀ a k (r : {j // j ≠ i} → β), Function.update (e.symm (a, r)) i k = e.symm (k, r) := by
    intro a k r; funext j
    by_cases h : j = i
    · subst h; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hu]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]

/-- Supermartingale-type bound over a finite product seed space. -/
lemma avg_potential {T N : ℕ} (hN : 0 < N) (L Φ : (Fin T → Fin N) → ℕ → ℝ) (P0 : ℝ)
    (hstep : ∀ t (ht : t < T) (ω : Fin T → Fin N),
      ∑ k : Fin N, (L (Function.update ω ⟨t, ht⟩ k) t + Φ (Function.update ω ⟨t, ht⟩ k) (t + 1))
        ≤ N * Φ ω t)
    (hT : ∀ ω, 0 ≤ Φ ω T) (h0 : ∀ ω, Φ ω 0 ≤ P0) :
    ∑ ω, ∑ t ∈ Finset.range T, L ω t ≤ (Fintype.card (Fin T → Fin N)) * P0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ t < T, ∑ ω, L ω t ≤ (∑ ω, Φ ω t) - ∑ ω, Φ ω (t + 1) := by
    intro t ht
    have h1 := sum_update_eq (β := Fin N) ⟨t, ht⟩ (fun ω => L ω t + Φ ω (t + 1))
    simp only [Fintype.card_fin] at h1
    have h2 : ∑ ω : Fin T → Fin N, ∑ k : Fin N,
        (L (Function.update ω ⟨t, ht⟩ k) t + Φ (Function.update ω ⟨t, ht⟩ k) (t + 1)) ≤
        ∑ ω, (N : ℝ) * Φ ω t := Finset.sum_le_sum (fun ω _ => hstep t ht ω)
    rw [h1, ← Finset.mul_sum] at h2
    have h3 := le_of_mul_le_mul_left h2 hNr
    rw [Finset.sum_add_distrib] at h3
    linarith
  rw [Finset.sum_comm]
  have := sum_le_of_potential T (fun t => ∑ ω, L ω t) (fun t => ∑ ω, Φ ω t) key
    (Finset.sum_nonneg (fun ω _ => hT ω))
  refine this.trans ?_
  calc ∑ ω, Φ ω 0 ≤ ∑ _ω : Fin T → Fin N, P0 := Finset.sum_le_sum (fun ω _ => h0 ω)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Randomized policies -/

/-- A randomized policy: the action and the update may use the round's random number. -/
structure RPolicy (d : ℕ) (σ F : Type) where
  init : σ
  act : σ → Euc d → ℕ → ℝ × ℝ
  upd : σ → Euc d → ℕ → F → σ

/-- The deterministic policy obtained by fixing the random numbers `r t` (state carries the round). -/
def RPolicy.pol (π : RPolicy d σ F) (r : ℕ → ℕ) : Policy d (σ × ℕ) F where
  init := (π.init, 0)
  act st x := π.act st.1 x (r st.2)
  upd st x f := (π.upd st.1 x (r st.2) f, st.2 + 1)

/-- The state of the run with random numbers `r`. -/
noncomputable def RPolicy.rrun (π : RPolicy d σ F) (fb : FeedbackModel F) (I : Instance d)
    (r : ℕ → ℕ) : ℕ → σ
  | 0 => π.init
  | t + 1 => π.upd (π.rrun fb I r t) (I.x t) (r t)
      (fb (I.sv t) (I.bv t) (π.act (π.rrun fb I r t) (I.x t) (r t)))

lemma RPolicy.run_eq (π : RPolicy d σ F) (fb : FeedbackModel F) (I : Instance d) (r : ℕ → ℕ)
    (t : ℕ) : (π.pol r).run fb I t = (π.rrun fb I r t, t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Policy.run_succ, ih]
    rfl

lemma RPolicy.prices_eq (π : RPolicy d σ F) (fb : FeedbackModel F) (I : Instance d)
    (r : ℕ → ℕ) (t : ℕ) :
    prices fb (π.pol r).alg I t = π.act (π.rrun fb I r t) (I.x t) (r t) := by
  rw [Policy.prices_eq, RPolicy.run_eq]; rfl

lemma RPolicy.rrun_congr (π : RPolicy d σ F) (fb : FeedbackModel F) (I : Instance d)
    (r r' : ℕ → ℕ) (t : ℕ) (h : ∀ n < t, r n = r' n) : π.rrun fb I r t = π.rrun fb I r' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [RPolicy.rrun]
    rw [ih (fun n hn => h n (by omega)), h t (by omega)]

/-- Random numbers read from a seed. -/
def seedVal {T N : ℕ} (ω : Fin T → Fin N) (t : ℕ) : ℕ := if h : t < T then (ω ⟨t, h⟩ : ℕ) else 0

lemma seedVal_update_lt {T N : ℕ} (ω : Fin T → Fin N) (t : ℕ) (ht : t < T) (k : Fin N) (n : ℕ)
    (hn : n < t) : seedVal (Function.update ω ⟨t, ht⟩ k) n = seedVal ω n := by
  unfold seedVal
  split_ifs with h
  · rw [Function.update_of_ne]; intro e; simp [Fin.ext_iff] at e; omega
  · rfl

lemma seedVal_update_eq {T N : ℕ} (ω : Fin T → Fin N) (t : ℕ) (ht : t < T) (k : Fin N) :
    seedVal (Function.update ω ⟨t, ht⟩ k) t = k := by
  unfold seedVal; rw [dif_pos ht]; simp

/-- The randomized algorithm with uniform seeds in `Fin T → Fin N`. -/
noncomputable def mkRand (T N : ℕ) [NeZero N] (π : RPolicy d σ F) : RandAlgorithm d F where
  Ω := Fin T → Fin N
  mΩ := ⊤
  P := @ProbabilityTheory.uniformOn _ ⊤ Set.univ
  isProb := @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ _ ⊤ _ _
  alg ω := (π.pol (seedVal ω)).alg
  measurable_alg _ _ _ := measurable_from_top

lemma mkRand_integral (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (f : (Fin T → Fin N) → ℝ) :
    (letI := (mkRand (d := d) T N π).mΩ; ∫ ω, f ω ∂(mkRand (d := d) T N π).P) =
      (∑ ω, f ω) / Fintype.card (Fin T → Fin N) := by
  letI : MeasurableSpace (Fin T → Fin N) := ⊤
  haveI hms : MeasurableSingletonClass (Fin T → Fin N) := ⟨fun _ => trivial⟩
  show ∫ ω, f ω ∂(ProbabilityTheory.uniformOn Set.univ) = _
  rw [integral_fintype Integrable.of_finite]
  have hc : (0 : ℝ) < Fintype.card (Fin T → Fin N) := by exact_mod_cast Fintype.card_pos
  have : ∀ ω : Fin T → Fin N,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T → Fin N))).real {ω} =
        1 / Fintype.card (Fin T → Fin N) := by
    intro ω
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
    simp
  simp_rw [this, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma mkRand_integrable (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (f : (Fin T → Fin N) → ℝ) :
    (letI := (mkRand (d := d) T N π).mΩ; Integrable f (mkRand (d := d) T N π).P) := by
  letI : MeasurableSpace (Fin T → Fin N) := ⊤
  haveI hms : MeasurableSingletonClass (Fin T → Fin N) := ⟨fun _ => trivial⟩
  show Integrable f (ProbabilityTheory.uniformOn Set.univ)
  exact Integrable.of_finite

lemma mkRand_expProfit (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (fb : FeedbackModel F)
    (I : Instance d) (T' : ℕ) :
    (mkRand T N π).expProfitRegret fb I T' =
      (∑ ω : Fin T → Fin N, profitRegret fb (π.pol (seedVal ω)).alg I T') /
        Fintype.card (Fin T → Fin N) :=
  mkRand_integral T N π (fun ω => profitRegret fb (π.pol (seedVal ω)).alg I T')

lemma mkRand_expGft (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (fb : FeedbackModel F)
    (I : Instance d) (T' : ℕ) :
    (mkRand T N π).expGftRegret fb I T' =
      (∑ ω : Fin T → Fin N, gftRegret fb (π.pol (seedVal ω)).alg I T') /
        Fintype.card (Fin T → Fin N) :=
  mkRand_integral T N π (fun ω => gftRegret fb (π.pol (seedVal ω)).alg I T')

lemma mkRand_profitIntegrable (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (fb : FeedbackModel F)
    (I : Instance d) (T' : ℕ) : (mkRand T N π).ProfitIntegrable fb I T' :=
  mkRand_integrable T N π _

lemma mkRand_gftIntegrable (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (fb : FeedbackModel F)
    (I : Instance d) (T' : ℕ) : (mkRand T N π).GftIntegrable fb I T' :=
  mkRand_integrable T N π _

lemma mkRand_alg (T N : ℕ) [NeZero N] (π : RPolicy d σ F) (ω : Fin T → Fin N) :
    (mkRand T N π).alg ω = (π.pol (seedVal ω)).alg := rfl

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

noncomputable section

variable {d : ℕ}

/-! ### Grid prices and counting -/

/-- The `k`-th of `N` equally spaced grid points in `[-1, 1]` (midpoints of `N` cells). -/
def grid (N k : ℕ) : ℝ := -1 + (2 * k + 1) / N

lemma grid_count (N : ℕ) (hN : 0 < N) (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) :
    (N : ℝ) * (b - a) / 2 - 1 ≤
      ((Finset.univ.filter (fun k : Fin N => a ≤ grid N k ∧ grid N k ≤ b)).card : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set L := (N : ℝ) * (a + 1) / 2 - 1 / 2 with hL
  set U := (N : ℝ) * (b + 1) / 2 - 1 / 2 with hU
  have hUL : U - L - 1 = (N : ℝ) * (b - a) / 2 - 1 := by rw [hL, hU]; ring
  rw [← hUL]
  by_cases hU0 : U < 0
  · have : L ≥ -1 / 2 := by rw [hL]; nlinarith
    have : (0 : ℝ) ≤ _ := Nat.cast_nonneg ((Finset.univ.filter
      (fun k : Fin N => a ≤ grid N k ∧ grid N k ≤ b)).card)
    linarith
  push Not at hU0
  have hmem : ∀ k : ℕ, ⌈L⌉₊ ≤ k → k ≤ ⌊U⌋₊ → k < N ∧ a ≤ grid N k ∧ grid N k ≤ b := by
    intro k h1 h2
    have e1 : L ≤ k := (Nat.le_ceil L).trans (by exact_mod_cast h1)
    have e2 : (k : ℝ) ≤ U := (show (k : ℝ) ≤ ⌊U⌋₊ by exact_mod_cast h2).trans (Nat.floor_le hU0)
    have hgk : grid N k = -1 + (2 * k + 1) / N := rfl
    refine ⟨?_, ?_, ?_⟩
    · have : (k : ℝ) < N := by rw [hU] at e2; nlinarith
      exact_mod_cast this
    · rw [hgk, le_neg_add_iff_add_le, le_div_iff₀ hNr]; rw [hL] at e1; nlinarith
    · rw [hgk, neg_add_le_iff_le_add, div_le_iff₀ hNr]; rw [hU] at e2; nlinarith
  have hsub : (Finset.Icc ⌈L⌉₊ ⌊U⌋₊).map ⟨fun k => k, fun _ _ h => h⟩ ⊆
      (Finset.univ.filter (fun k : Fin N => a ≤ grid N k ∧ grid N k ≤ b)).map
        ⟨fun k : Fin N => (k : ℕ), Fin.val_injective⟩ := by
    intro k hk
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk] at hk
    obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := hk
    obtain ⟨hk, hk1, hk2⟩ := hmem k h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨⟨k, hk⟩, ⟨hk1, hk2⟩, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_map, Nat.card_Icc] at hc
  have hc' : ((⌊U⌋₊ + 1 - ⌈L⌉₊ : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun k : Fin N => a ≤ grid N k ∧ grid N k ≤ b)).card : ℝ) := by
    exact_mod_cast hc
  have hfl : U < (⌊U⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one U
  have hce : (⌈L⌉₊ : ℝ) ≤ L + 1 := by
    rcases le_or_gt 0 L with h | h
    · exact (Nat.ceil_lt_add_one h).le
    · rw [Nat.ceil_eq_zero.mpr h.le]; simp; rw [hL]; nlinarith
  have hsubR : ((⌊U⌋₊ : ℝ) + 1 - ⌈L⌉₊) ≤ ((⌊U⌋₊ + 1 - ⌈L⌉₊ : ℕ) : ℝ) := by
    rcases le_total ⌈L⌉₊ (⌊U⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]; push_cast; rfl
    · have : ((⌊U⌋₊ : ℝ) + 1) ≤ ⌈L⌉₊ := by exact_mod_cast h
      have := Nat.cast_nonneg (α := ℝ) (⌊U⌋₊ + 1 - ⌈L⌉₊)
      linarith
  linarith

/-! ### The potential -/

def z56 (T : ℕ) : ℝ := 1 / (16 * T)

def Pot56 (T : ℕ) (S B : Set (Euc d)) : ℝ := 2 * 6 ^ d * (psi S (z56 T) + psi B (z56 T))

lemma z56_pos {T : ℕ} (hT : 1 ≤ T) : 0 < z56 T := by
  unfold z56; have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  positivity

/-- A cut by a factor `1 - q` with `6^d q ≥ 1` lowers `6^d ψ` by at least one. -/
lemma psi_cut_drop {K K' : Set (Euc d)} (hKc : IsCompact K) (hK'c : IsCompact K')
    (hne : K'.Nonempty) {z : ℝ} (hz : 0 < z) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq : 1 ≤ 6 ^ d * q)
    (h : steiner K' z ≤ ENNReal.ofReal (1 - q) * steiner K z) :
    6 ^ d * psi K' z + 1 ≤ 6 ^ d * psi K z := by
  have h1 := psi_cut hKc hK'c hne hz (by linarith) h
  have h2 : Real.log (1 - q) ≤ -q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - q by linarith); linarith
  have h6 : (0 : ℝ) < 6 ^ d := by positivity
  have : 6 ^ d * psi K' z ≤ 6 ^ d * psi K z + 6 ^ d * (-q) :=
    by nlinarith
  linarith

lemma Pot56_mono {T : ℕ} (hT : 1 ≤ T) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) : Pot56 T S' B' ≤ Pot56 T S B := by
  unfold Pot56
  have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty (z56_pos hT)
  have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty (z56_pos hT)
  have : (0 : ℝ) < 6 ^ d := by positivity
  nlinarith

lemma Pot56_nonneg {T : ℕ} (hT : 1 ≤ T) {S B : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) : 0 ≤ Pot56 T S B := by
  unfold Pot56
  have e1 := psi_nonneg hS.compact hS.nonempty (z56_pos hT)
  have e2 := psi_nonneg hB.compact hB.nonempty (z56_pos hT)
  positivity

lemma Pot56_dropS {T : ℕ} (hT : 1 ≤ T) {S B S' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq : 1 ≤ 6 ^ d * q)
    (h : steiner S' (z56 T) ≤ ENNReal.ofReal (1 - q) * steiner S (z56 T)) :
    Pot56 T S' B + 2 ≤ Pot56 T S B := by
  have := psi_cut_drop hS.compact hS'.compact hS'.nonempty (z56_pos hT) hq0 hq1 hq h
  unfold Pot56; nlinarith

lemma Pot56_dropB {T : ℕ} (hT : 1 ≤ T) {S B B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hB' : Good B' b) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq : 1 ≤ 6 ^ d * q)
    (h : steiner B' (z56 T) ≤ ENNReal.ofReal (1 - q) * steiner B (z56 T)) :
    Pot56 T S B' + 2 ≤ Pot56 T S B := by
  have := psi_cut_drop hB.compact hB'.compact hB'.nonempty (z56_pos hT) hq0 hq1 hq h
  unfold Pot56; nlinarith

lemma quarter_pow (hd : 1 ≤ d) : (1 / 4 : ℝ) ^ d < 1 ∧ 1 ≤ 6 ^ d * (1 / 4 : ℝ) ^ d := by
  constructor
  · exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  · rw [← mul_pow]; exact one_le_pow₀ (by norm_num)

lemma sixth_pow (hd : 1 ≤ d) : (1 / 6 : ℝ) ^ d < 1 ∧ 1 ≤ 6 ^ d * (1 / 6 : ℝ) ^ d := by
  constructor
  · exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  · rw [← mul_pow]; norm_num

/-! ### Algorithm 4 -/

def WeakS (S B : Set (Euc d)) (x : Euc d) : Prop :=
  width B x ≤ width S x ∧ (projLow S x + projHigh S x) / 2 ≤ projLow B x

def WeakB (S B : Set (Euc d)) (x : Euc d) : Prop :=
  width S x ≤ width B x ∧ projHigh S x ≤ (projLow B x + projHigh B x) / 2

def Small (T : ℕ) (S B : Set (Euc d)) (x : Euc d) : Prop := max (width S x) (width B x) ≤ 1 / T

def mid (K : Set (Euc d)) (x : Euc d) : ℝ := (projLow K x + projHigh K x) / 2

def act56 (T : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (k : ℕ) : ℝ × ℝ := by
  classical
  exact if Small T st.1 st.2 x then (projHigh st.1 x, max (projHigh st.1 x) (projLow st.2 x))
    else if WeakS st.1 st.2 x then (mid st.1 x, mid st.1 x)
    else if WeakB st.1 st.2 x then (mid st.2 x, mid st.2 x)
    else (grid (T + 1) k, grid (T + 1) k)

def upd56 (T : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (k : ℕ) (f : Bool) :
    Set (Euc d) × Set (Euc d) := by
  classical
  exact if Small T st.1 st.2 x then st
    else if WeakS st.1 st.2 x then
      (if f then cutLe st.1 x (mid st.1 x) else cutGe st.1 x (mid st.1 x), st.2)
    else if WeakB st.1 st.2 x then
      (st.1, if f then cutGe st.2 x (mid st.2 x) else cutLe st.2 x (mid st.2 x))
    else if f then (cutLe st.1 x (grid (T + 1) k), cutGe st.2 x (grid (T + 1) k)) else st

def rpol56 (d T : ℕ) : RPolicy d (Set (Euc d) × Set (Euc d)) Bool where
  init := (unitBall d, unitBall d)
  act := act56 T
  upd := upd56 T

lemma act56_bb (T : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (k : ℕ) :
    (act56 T st x k).1 ≤ (act56 T st x k).2 := by
  unfold act56; split_ifs <;> simp

/-- Strong overlap with an accepted price: one of the two cuts shrinks the Steiner volume. -/
lemma strong_cut (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d)
    (hns : ¬ Small T S B x) (hws : ¬ WeakS S B x) (hwb : ¬ WeakB S B x) (g : ℝ)
    (hsg : ⟪s, x⟫ ≤ g) (hgb : g ≤ ⟪b, x⟫) :
    steiner (cutLe S x g) (z56 T) ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S (z56 T) ∨
    steiner (cutGe B x g) (z56 T) ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B (z56 T) := by
  have hxn : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  have e : (1 / 4 : ℝ) / (1 + 2 * (1 / 4)) = 1 / 6 := by norm_num
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hz0 := (z56_pos hT).le
  have hz : 4 * z56 T < 1 / T := by
    rw [show 4 * z56 T = (1 / T) / 4 by unfold z56; field_simp; ring]
    have : (0 : ℝ) < 1 / T := by positivity
    linarith
  have hz' : 16 * z56 T = 1 / T := by unfold z56; field_simp
  unfold Small at hns; unfold WeakS at hws; unfold WeakB at hwb
  push Not at hns
  rw [lt_max_iff] at hns
  unfold width at *
  -- the two cuts
  have cutS : g ≤ projHigh S x - 1 / 4 * width S x → z56 T ≤ 1 / 4 * width S x →
      steiner (cutLe S x g) (z56 T) ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S (z56 T) := by
    intro h1 h2
    have hwpos : 0 < width S x := by have := z56_pos hT; linarith
    have := steiner_cutLe_cap hS.compact hS.convex hS.nonempty (ne_zero_of_width_pos hS hwpos)
      hxn (α := 1 / 4) (by norm_num) hz0 h2 h1
    rwa [e] at this
  have cutB : projLow B x + 1 / 4 * width B x ≤ g → z56 T ≤ 1 / 4 * width B x →
      steiner (cutGe B x g) (z56 T) ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B (z56 T) := by
    intro h1 h2
    have hwpos : 0 < width B x := by have := z56_pos hT; linarith
    have := steiner_cutGe_cap hB.compact hB.convex hB.nonempty (ne_zero_of_width_pos hB hwpos)
      hxn (α := 1 / 4) (by norm_num) hz0 h2 h1
    rwa [e] at this
  unfold width at cutS cutB
  rcases le_total (projHigh B x - projLow B x) (projHigh S x - projLow S x) with hw | hw
  · have hwS : 1 / T < projHigh S x - projLow S x := by rcases hns with h | h <;> linarith
    have hmid : projLow B x < (projLow S x + projHigh S x) / 2 := lt_of_not_ge (fun hc => hws ⟨hw, hc⟩)
    by_cases h1 : g ≤ projHigh S x - 1 / 4 * (projHigh S x - projLow S x)
    · left; exact cutS h1 (by linarith)
    · right
      push Not at h1
      have hwB : projHigh S x - projLow S x ≤ 4 * (projHigh B x - projLow B x) := by
        by_contra hc; push Not at hc; linarith
      apply cutB
      · by_contra hc; push Not at hc
        by_cases hw' : projHigh S x - projLow S x ≤ projHigh B x - projLow B x
        · exact hwb ⟨hw', by linarith⟩
        · linarith
      · linarith
  · have hwB : 1 / T < projHigh B x - projLow B x := by rcases hns with h | h <;> linarith
    have hmid : (projLow B x + projHigh B x) / 2 < projHigh S x := lt_of_not_ge (fun hc => hwb ⟨hw, hc⟩)
    by_cases h1 : projLow B x + 1 / 4 * (projHigh B x - projLow B x) ≤ g
    · right; exact cutB h1 (by linarith)
    · left
      push Not at h1
      have hwS : projHigh B x - projLow B x ≤ 4 * (projHigh S x - projLow S x) := by
        by_contra hc; push Not at hc; linarith
      apply cutS
      · by_contra hc; push Not at hc
        by_cases hw' : projHigh B x - projLow B x ≤ projHigh S x - projLow S x
        · exact hws ⟨hw', by linarith⟩
        · linarith
      · linarith

lemma small_loss (sv bv sl sh bl bh W : ℝ) (h1 : sl ≤ sv) (h2 : sv ≤ sh) (h3 : bl ≤ bv)
    (h4 : bv ≤ bh) (h5 : sh - sl ≤ W) (h6 : bh - bl ≤ W) :
    max (bv - sv) 0 - (if sv ≤ sh ∧ max sh bl ≤ bv then max sh bl - sh else 0) ≤ 2 * W := by
  have hW : 0 ≤ W := by linarith
  split_ifs with h
  · rcases le_total sh bl with h' | h'
    · rw [max_eq_right h']
      rcases le_total (bv - sv) 0 with h'' | h''
      · rw [max_eq_right h'']; linarith
      · rw [max_eq_left h'']; linarith
    · rw [max_eq_left h']
      rcases le_total (bv - sv) 0 with h'' | h''
      · rw [max_eq_right h'']; linarith
      · rw [max_eq_left h'']; linarith
  · have hb : bv < sh := by
      by_contra hc; push Not at hc
      exact h ⟨h2, max_le hc h3⟩
    rcases le_total (bv - sv) 0 with h'' | h''
    · rw [max_eq_right h'']; linarith
    · rw [max_eq_left h'']; linarith

lemma mid_mem {K : Set (Euc d)} {u : Euc d} (h : Good K u) (x : Euc d) :
    projLow K x ≤ mid K x ∧ mid K x ≤ projHigh K x := by
  have := h.projLow_le x; have := h.le_projHigh x; unfold mid; constructor <;> linarith

/-- One round of Algorithm 4: invariants. -/
lemma round56_good (T : ℕ) (k : ℕ) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) :
    let pq := act56 T (S, B) x k
    let st' := upd56 T (S, B) x k (decide (⟪s, x⟫ ≤ pq.1 ∧ pq.2 ≤ ⟪b, x⟫))
    Good st'.1 s ∧ Good st'.2 b ∧ st'.1 ⊆ S ∧ st'.2 ⊆ B := by
  intro pq st'
  have hbl := hB.projLow_le x
  have hsh := hS.le_projHigh x
  by_cases h0 : Small T S B x
  · have : st' = (S, B) := by simp only [st', upd56, if_pos h0]
    rw [this]; exact ⟨hS, hB, le_rfl, le_rfl⟩
  by_cases h1 : WeakS S B x
  · have hpq : pq = (mid S x, mid S x) := by simp only [pq, act56, if_neg h0, if_pos h1]
    have hm : mid S x ≤ ⟪b, x⟫ := h1.2.trans hbl
    have : st' = (if ⟪s, x⟫ ≤ mid S x then cutLe S x (mid S x) else cutGe S x (mid S x), B) := by
      simp only [st', upd56, if_neg h0, if_pos h1, hpq, hm, and_true, decide_eq_true_eq]
    rw [this]
    refine ⟨?_, hB, ?_, le_rfl⟩
    · split_ifs with h
      · exact hS.cutLe x _ h
      · exact hS.cutGe x _ (le_of_lt (not_le.mp h))
    · split_ifs
      · exact cutLe_subset _ _ _
      · exact cutGe_subset _ _ _
  by_cases h2 : WeakB S B x
  · have hpq : pq = (mid B x, mid B x) := by simp only [pq, act56, if_neg h0, if_neg h1, if_pos h2]
    have hm : ⟪s, x⟫ ≤ mid B x := hsh.trans h2.2
    have : st' = (S, if mid B x ≤ ⟪b, x⟫ then cutGe B x (mid B x) else cutLe B x (mid B x)) := by
      simp only [st', upd56, if_neg h0, if_neg h1, if_pos h2, hpq, hm, true_and, decide_eq_true_eq]
    rw [this]
    refine ⟨hS, ?_, le_rfl, ?_⟩
    · split_ifs with h
      · exact hB.cutGe x _ h
      · exact hB.cutLe x _ (le_of_lt (not_le.mp h))
    · split_ifs
      · exact cutGe_subset _ _ _
      · exact cutLe_subset _ _ _
  · have hpq : pq = (grid (T + 1) k, grid (T + 1) k) := by
      simp only [pq, act56, if_neg h0, if_neg h1, if_neg h2]
    by_cases ht : ⟪s, x⟫ ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ ⟪b, x⟫
    · have : st' = (cutLe S x (grid (T + 1) k), cutGe B x (grid (T + 1) k)) := by
        simp only [st', upd56, if_neg h0, if_neg h1, if_neg h2, hpq, ht, and_self,
          decide_true, if_true]
      rw [this]
      exact ⟨hS.cutLe x _ ht.1, hB.cutGe x _ ht.2, cutLe_subset _ _ _, cutGe_subset _ _ _⟩
    · have : st' = (S, B) := by
        simp only [st', upd56, if_neg h0, if_neg h1, if_neg h2, hpq, ht, decide_false,
          Bool.false_eq_true, if_false]
      rw [this]; exact ⟨hS, hB, le_rfl, le_rfl⟩

/-- The loss of a round (profit regret contribution). -/
def loss56 (sv bv : ℝ) (pq : ℝ × ℝ) : ℝ :=
  max (bv - sv) 0 - (if sv ≤ pq.1 ∧ pq.2 ≤ bv then pq.2 - pq.1 else 0)

/-- One round of Algorithm 4, averaged over the `T + 1` grid seeds. -/
lemma round56_sum (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d) :
    ∑ k : Fin (T + 1), (loss56 ⟪s, x⟫ ⟪b, x⟫ (act56 T (S, B) x k) +
      Pot56 T (upd56 T (S, B) x k (decide (⟪s, x⟫ ≤ (act56 T (S, B) x k).1 ∧
          (act56 T (S, B) x k).2 ≤ ⟪b, x⟫))).1
        (upd56 T (S, B) x k (decide (⟪s, x⟫ ≤ (act56 T (S, B) x k).1 ∧
          (act56 T (S, B) x k).2 ≤ ⟪b, x⟫))).2) ≤
      (T + 1) * (Pot56 T S B + 2 / T) := by
  set sv := ⟪s, x⟫
  set bv := ⟪b, x⟫
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  have hsv := abs_le.mp (inner_le_one_of_mem (hS.sub hS.mem) hx)
  have hbv := abs_le.mp (inner_le_one_of_mem (hB.sub hB.mem) hx)
  have hxn : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < 2 / T := by positivity
  have hz' : 16 * z56 T = 1 / T := by unfold z56; field_simp
  have hz0 := z56_pos hT
  have hP := Pot56_nonneg hT hS hB
  have hcard : ∑ _k : Fin (T + 1), (Pot56 T S B + 2 / T) = (T + 1) * (Pot56 T S B + 2 / T) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hmax2 : max (bv - sv) 0 ≤ 2 := max_le (by linarith) (by norm_num)
  by_cases h0 : Small T S B x
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    have hpq : act56 T (S, B) x k = (projHigh S x, max (projHigh S x) (projLow B x)) := by
      simp only [act56, if_pos h0]
    have hst : ∀ f, upd56 T (S, B) x k f = (S, B) := by intro f; simp only [upd56, if_pos h0]
    rw [hst, hpq]
    have hw := h0; unfold Small at hw; rw [max_le_iff] at hw; unfold width at hw
    have := small_loss sv bv _ _ _ _ (1 / T) hsl hsh hbl hbh hw.1 hw.2
    unfold loss56; dsimp only
    have e : 2 * (1 / (T : ℝ)) = 2 / T := by ring
    linarith
  have hwmax : 1 / (T : ℝ) < max (width S x) (width B x) := lt_of_not_ge h0
  by_cases h1 : WeakS S B x
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    have hpq : act56 T (S, B) x k = (mid S x, mid S x) := by simp only [act56, if_neg h0, if_pos h1]
    have hwS : 1 / (T : ℝ) < width S x := by rwa [max_eq_left h1.1] at hwmax
    have hwpos : 0 < width S x := lt_trans (by positivity) hwS
    have hx0 := ne_zero_of_width_pos hS hwpos
    have hc := lemma_4_6' hS.compact hS.convex hS.nonempty x hx0 hx (z56 T) hz0.le (by linarith)
    have hgood := round56_good T k (x := x) hS hB
    rw [hpq] at hgood ⊢
    dsimp only at hgood ⊢
    have hm : mid S x ≤ bv := h1.2.trans hbl
    have hst : upd56 T (S, B) x k (decide (sv ≤ mid S x ∧ mid S x ≤ bv)) =
        (if sv ≤ mid S x then cutLe S x (mid S x) else cutGe S x (mid S x), B) := by
      simp only [upd56, if_neg h0, if_pos h1, hm, and_true, decide_eq_true_eq]
    rw [hst] at hgood ⊢
    dsimp only at hgood ⊢
    have hq := quarter_pow hd
    have hdrop : Pot56 T (if sv ≤ mid S x then cutLe S x (mid S x) else cutGe S x (mid S x)) B + 2
        ≤ Pot56 T S B := by
      apply Pot56_dropS hT hS hB hgood.1 (by positivity) hq.1 hq.2
      split_ifs
      · exact hc.1
      · exact hc.2
    unfold loss56; dsimp only
    have : (if sv ≤ mid S x ∧ mid S x ≤ bv then mid S x - mid S x else 0) = 0 := by simp
    rw [this]; linarith
  by_cases h2 : WeakB S B x
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    have hpq : act56 T (S, B) x k = (mid B x, mid B x) := by
      simp only [act56, if_neg h0, if_neg h1, if_pos h2]
    have hwB : 1 / (T : ℝ) < width B x := by rwa [max_eq_right h2.1] at hwmax
    have hwpos : 0 < width B x := lt_trans (by positivity) hwB
    have hx0 := ne_zero_of_width_pos hB hwpos
    have hc := lemma_4_6' hB.compact hB.convex hB.nonempty x hx0 hx (z56 T) hz0.le (by linarith)
    have hgood := round56_good T k (x := x) hS hB
    rw [hpq] at hgood ⊢
    dsimp only at hgood ⊢
    have hm : sv ≤ mid B x := hsh.trans h2.2
    have hst : upd56 T (S, B) x k (decide (sv ≤ mid B x ∧ mid B x ≤ bv)) =
        (S, if mid B x ≤ bv then cutGe B x (mid B x) else cutLe B x (mid B x)) := by
      simp only [upd56, if_neg h0, if_neg h1, if_pos h2, hm, true_and, decide_eq_true_eq]
    rw [hst] at hgood ⊢
    dsimp only at hgood ⊢
    have hq := quarter_pow hd
    have hdrop : Pot56 T S (if mid B x ≤ bv then cutGe B x (mid B x) else cutLe B x (mid B x)) + 2
        ≤ Pot56 T S B := by
      apply Pot56_dropB hT hS hB hgood.2.1 (by positivity) hq.1 hq.2
      split_ifs
      · exact hc.2
      · exact hc.1
    unfold loss56; dsimp only
    have : (if sv ≤ mid B x ∧ mid B x ≤ bv then mid B x - mid B x else 0) = 0 := by simp
    rw [this]; linarith
  -- strong overlap
  have hterm : ∀ k : Fin (T + 1),
      loss56 sv bv (act56 T (S, B) x k) +
        Pot56 T (upd56 T (S, B) x k (decide (sv ≤ (act56 T (S, B) x k).1 ∧
          (act56 T (S, B) x k).2 ≤ bv))).1
          (upd56 T (S, B) x k (decide (sv ≤ (act56 T (S, B) x k).1 ∧
          (act56 T (S, B) x k).2 ≤ bv))).2 ≤
      Pot56 T S B + max (bv - sv) 0 -
        2 * (if sv ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ bv then 1 else 0) := by
    intro k
    have hpq : act56 T (S, B) x k = (grid (T + 1) k, grid (T + 1) k) := by
      simp only [act56, if_neg h0, if_neg h1, if_neg h2]
    rw [hpq]; dsimp only
    unfold loss56; dsimp only
    have e0 : (if sv ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ bv then
        grid (T + 1) k - grid (T + 1) k else 0) = 0 := by simp
    rw [e0]
    by_cases ht : sv ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ bv
    · have hst : upd56 T (S, B) x k (decide (sv ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ bv)) =
          (cutLe S x (grid (T + 1) k), cutGe B x (grid (T + 1) k)) := by
        simp only [upd56, if_neg h0, if_neg h1, if_neg h2, ht, and_self, decide_true, if_true]
      rw [hst, if_pos ht]; dsimp only
      have hGS := hS.cutLe x _ ht.1
      have hGB := hB.cutGe x _ ht.2
      have hs6 := sixth_pow hd
      rcases strong_cut hd hT hS hB hx h0 h1 h2 _ ht.1 ht.2 with hc | hc
      · have := Pot56_dropS hT hS hB hGS (by positivity) hs6.1 hs6.2 hc (B := B)
        have := Pot56_mono hT hGS hB hGS hGB le_rfl (cutGe_subset _ _ _)
        linarith
      · have := Pot56_dropB hT hS hB hGB (by positivity) hs6.1 hs6.2 hc (S := S)
        have := Pot56_mono hT hS hGB hGS hGB (cutLe_subset _ _ _) le_rfl
        linarith
    · have hst : upd56 T (S, B) x k (decide (sv ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ bv)) =
          (S, B) := by
        simp only [upd56, if_neg h0, if_neg h1, if_neg h2, ht, decide_false,
          Bool.false_eq_true, if_false]
      rw [hst, if_neg ht]; dsimp only; linarith
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcount := grid_count (T + 1) (by omega) sv bv hsv.1 hbv.2
  have hN : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
  rw [hN] at hcount ⊢
  have h2T : 2 ≤ ((T : ℝ) + 1) * (2 / T) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  rcases le_total (bv - sv) 0 with hm | hm
  · rw [max_eq_right hm]
    have : (0 : ℝ) ≤ ((Finset.univ.filter
      (fun k : Fin (T + 1) => sv ≤ grid (T + 1) k ∧ grid (T + 1) k ≤ bv)).card : ℝ) := by positivity
    nlinarith
  · rw [max_eq_left hm]
    nlinarith

lemma rrun56_good (T : ℕ) (I : Instance d) (r : ℕ → ℕ) (t : ℕ) :
    Good ((rpol56 d T).rrun oneBit I r t).1 I.s ∧ Good ((rpol56 d T).rrun oneBit I r t).2 I.b := by
  induction t with
  | zero => exact ⟨good_ball I.s_mem, good_ball I.b_mem⟩
  | succ t ih =>
    have h := round56_good T (r t) (x := I.x t) ih.1 ih.2
    simp only [Prod.mk.eta] at h
    exact ⟨h.1, h.2.1⟩

lemma Pot56_init_le (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T) :
    Pot56 T (unitBall d) (unitBall d) ≤ 4 * 6 ^ d * d * Real.log (1 + 16 * T) := by
  have h := psi_le (le_refl (unitBall d)) (z56_pos hT)
  have e : (1 + z56 T) / z56 T = 1 + 16 * T := by
    unfold z56; have : (0 : ℝ) < T := by exact_mod_cast hT
    field_simp; ring
  rw [e] at h
  unfold Pot56
  have : (0 : ℝ) < 6 ^ d := by positivity
  nlinarith

lemma log_bound (T : ℕ) (hT : 2 ≤ T) : Real.log (1 + 16 * T) ≤ 6 * Real.log T := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rw [show 6 * Real.log T = Real.log ((T : ℝ) ^ 6) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by positivity)
  have h5 : (32 : ℝ) ≤ (T : ℝ) ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ (T : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hTr 5
  have : (T : ℝ) ^ 6 = T * T ^ 5 := by ring
  rw [this]; nlinarith

lemma sum_shift {n : ℕ} (A P : Fin n → ℝ) (c : ℝ) :
    ∑ k, (A k + (P k + c)) = ∑ k, (A k + P k) + n * c := by
  simp only [← add_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem thm56 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ T : ℕ, 2 ≤ T →
      ∃ A : RandAlgorithm d Bool, ∀ I : Instance d,
        (∀ ω, BudgetBalanced oneBit (A.alg ω) I T) ∧
          A.ProfitIntegrable oneBit I T ∧
          A.expProfitRegret oneBit I T ≤ C * (d : ℝ) * (6 : ℝ) ^ d * Real.log T := by
  refine ⟨40, by norm_num, fun d hd T hT => ⟨mkRand T (T + 1) (rpol56 d T), fun I => ⟨?_, ?_, ?_⟩⟩⟩
  · intro ω t _
    show (prices oneBit ((rpol56 d T).pol (seedVal ω)).alg I t).1 ≤
      (prices oneBit ((rpol56 d T).pol (seedVal ω)).alg I t).2
    rw [RPolicy.prices_eq]; exact act56_bb _ _ _ _
  · exact mkRand_profitIntegrable T (T + 1) (rpol56 d T) _ _ _
  · have hT1 : 1 ≤ T := by omega
    have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
    rw [mkRand_expProfit]
    have hc : (0 : ℝ) < Fintype.card (Fin T → Fin (T + 1)) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hc]
    set π := rpol56 d T
    let L : (Fin T → Fin (T + 1)) → ℕ → ℝ := fun ω t =>
      loss56 (I.sv t) (I.bv t) (act56 T (π.rrun oneBit I (seedVal ω) t) (I.x t) (seedVal ω t))
    let Φ : (Fin T → Fin (T + 1)) → ℕ → ℝ := fun ω t =>
      Pot56 T (π.rrun oneBit I (seedVal ω) t).1 (π.rrun oneBit I (seedVal ω) t).2 +
        2 * ((T : ℝ) - t) / T
    have hreg : ∀ ω : Fin T → Fin (T + 1),
        profitRegret oneBit (π.pol (seedVal ω)).alg I T = ∑ t ∈ Finset.range T, L ω t := by
      intro ω
      rw [profitRegret_eq]
      apply Finset.sum_congr rfl; intro t _
      rw [profit_eq, RPolicy.prices_eq]; rfl
    simp_rw [hreg]
    have hP0 : 4 * 6 ^ d * d * Real.log (1 + 16 * T) + 2 ≤ 40 * (d : ℝ) * 6 ^ d * Real.log T := by
      have h1 := log_bound T hT
      have hl2 : (1 / 2 : ℝ) ≤ Real.log T := by
        have := Real.log_le_log (by norm_num) hTr
        have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        linarith
      have hd6 : (1 : ℝ) ≤ d * 6 ^ d := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ 6 ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      have : (0 : ℝ) < 6 ^ d := by positivity
      have : (0 : ℝ) ≤ d := by positivity
      have h3 : 4 * 6 ^ d * d * Real.log (1 + 16 * T) ≤ 4 * 6 ^ d * d * (6 * Real.log T) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith
    have := avg_potential (N := T + 1) (by omega) L Φ
      (4 * 6 ^ d * d * Real.log (1 + 16 * T) + 2) ?_ ?_ ?_
    · rw [mul_comm] at this
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right hP0 hc.le
    · intro t ht ω
      have hcg : ∀ k : Fin (T + 1), π.rrun oneBit I (seedVal (Function.update ω ⟨t, ht⟩ k)) t =
          π.rrun oneBit I (seedVal ω) t := fun k =>
        π.rrun_congr oneBit I _ _ t (fun n hn => seedVal_update_lt ω t ht k n hn)
      have hsv : ∀ k : Fin (T + 1), seedVal (Function.update ω ⟨t, ht⟩ k) t = k :=
        fun k => seedVal_update_eq ω t ht k
      simp only [L, Φ, RPolicy.rrun]
      simp_rw [hcg, hsv]
      set st := π.rrun oneBit I (seedVal ω) t
      have hg := rrun56_good T I (seedVal ω) t
      have key := round56_sum hd hT1 hg.1 hg.2 (I.x_mem t)
      simp only [Prod.mk.eta] at key
      rw [sum_shift]
      calc _ ≤ ((T : ℝ) + 1) * (Pot56 T st.1 st.2 + 2 / T) +
            ((T + 1 : ℕ) : ℝ) * (2 * ((T : ℝ) - ((t + 1 : ℕ) : ℝ)) / T) := add_le_add key le_rfl
        _ = _ := by push_cast; field_simp; ring
    · intro ω
      have hg := rrun56_good T I (seedVal ω) T
      have := Pot56_nonneg hT1 hg.1 hg.2
      simp only [Φ, sub_self, mul_zero, zero_div, add_zero]; exact this
    · intro ω
      simp only [Φ, RPolicy.rrun, π, rpol56, Nat.cast_zero, sub_zero]
      have := Pot56_init_le hd hT1
      have e : 2 * (T : ℝ) / T = 2 := by field_simp
      rw [e]; linarith

end

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

noncomputable section

variable {d : ℕ}

/-! ### Multi-scale potential for Theorem 4.8 -/

def Pot48 (J : ℕ) (S B : Set (Euc d)) : ℝ :=
  64 * 6 ^ d * ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i *
    (psi S ((1 / 2 : ℝ) ^ i) + psi B ((1 / 2 : ℝ) ^ i))

lemma Pot48_term_nonneg (J : ℕ) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) (i : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ i * (psi S ((1 / 2 : ℝ) ^ i) + psi B ((1 / 2 : ℝ) ^ i)) -
      (1 / 2 : ℝ) ^ i * (psi S' ((1 / 2 : ℝ) ^ i) + psi B' ((1 / 2 : ℝ) ^ i)) := by
  have hz : (0 : ℝ) < (1 / 2) ^ i := by positivity
  have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty hz
  have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty hz
  rw [← mul_sub]; apply mul_nonneg hz.le; linarith

lemma Pot48_nonneg (J : ℕ) {S B : Set (Euc d)} {s b : Euc d} (hS : Good S s) (hB : Good B b) :
    0 ≤ Pot48 J S B := by
  unfold Pot48
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro i _
  have hz : (0 : ℝ) < (1 / 2) ^ i := by positivity
  have := psi_nonneg hS.compact hS.nonempty hz
  have := psi_nonneg hB.compact hB.nonempty hz
  positivity

lemma Pot48_mono (J : ℕ) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) : Pot48 J S' B' ≤ Pot48 J S B := by
  unfold Pot48
  have : ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i * (psi S' ((1 / 2 : ℝ) ^ i) + psi B' ((1 / 2 : ℝ) ^ i))
      ≤ ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i * (psi S ((1 / 2 : ℝ) ^ i) + psi B ((1 / 2 : ℝ) ^ i)) :=
    Finset.sum_le_sum (fun i _ => by
      have := Pot48_term_nonneg J hS hB hS' hB' h1 h2 i; linarith)
  have : (0 : ℝ) ≤ 64 * 6 ^ d := by positivity
  nlinarith

/-- A volume cut at scale `j < J` lowers the potential by `64 · 2^{-j}`. -/
lemma Pot48_drop (J : ℕ) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) {j : ℕ} (hj : j < J) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hq : 1 ≤ 6 ^ d * q)
    (hc : steiner S' ((1 / 2 : ℝ) ^ j) ≤ ENNReal.ofReal (1 - q) * steiner S ((1 / 2 : ℝ) ^ j) ∨
      steiner B' ((1 / 2 : ℝ) ^ j) ≤ ENNReal.ofReal (1 - q) * steiner B ((1 / 2 : ℝ) ^ j)) :
    Pot48 J S' B' + 64 * (1 / 2 : ℝ) ^ j ≤ Pot48 J S B := by
  have hz : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hterm : 6 ^ d * ((1 / 2 : ℝ) ^ j * (psi S' ((1 / 2 : ℝ) ^ j) + psi B' ((1 / 2 : ℝ) ^ j))) +
      (1 / 2 : ℝ) ^ j ≤
      6 ^ d * ((1 / 2 : ℝ) ^ j * (psi S ((1 / 2 : ℝ) ^ j) + psi B ((1 / 2 : ℝ) ^ j))) := by
    have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty hz
    have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty hz
    have h6 : (0 : ℝ) < 6 ^ d := by positivity
    rcases hc with hc | hc
    · have := psi_cut_drop hS.compact hS'.compact hS'.nonempty hz hq0 hq1 hq hc
      have : 6 ^ d * psi B' ((1 / 2 : ℝ) ^ j) ≤ 6 ^ d * psi B ((1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left e2 h6.le
      nlinarith
    · have := psi_cut_drop hB.compact hB'.compact hB'.nonempty hz hq0 hq1 hq hc
      have : 6 ^ d * psi S' ((1 / 2 : ℝ) ^ j) ≤ 6 ^ d * psi S ((1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left e1 h6.le
      nlinarith
  unfold Pot48
  have hsplit : ∀ (P : ℕ → ℝ), ∑ i ∈ Finset.range J, P i =
      P j + ∑ i ∈ (Finset.range J).erase j, P i := by
    intro P; rw [Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)]
  rw [hsplit, hsplit (fun i => (1 / 2 : ℝ) ^ i * (psi S ((1 / 2 : ℝ) ^ i) + psi B ((1 / 2 : ℝ) ^ i)))]
  have hrest : ∑ i ∈ (Finset.range J).erase j,
      (1 / 2 : ℝ) ^ i * (psi S' ((1 / 2 : ℝ) ^ i) + psi B' ((1 / 2 : ℝ) ^ i)) ≤
      ∑ i ∈ (Finset.range J).erase j,
      (1 / 2 : ℝ) ^ i * (psi S ((1 / 2 : ℝ) ^ i) + psi B ((1 / 2 : ℝ) ^ i)) :=
    Finset.sum_le_sum (fun i _ => by
      have := Pot48_term_nonneg J hS hB hS' hB' h1 h2 i; linarith)
  have : (0 : ℝ) ≤ 64 * 6 ^ d := by positivity
  nlinarith

lemma Pot48_init_le (hd : 1 ≤ d) (J : ℕ) :
    Pot48 J (unitBall d) (unitBall d) ≤ 512 * d * 6 ^ d := by
  unfold Pot48
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * (psi (unitBall d) ((1 / 2 : ℝ) ^ i) +
      psi (unitBall d) ((1 / 2 : ℝ) ^ i)) ≤ 2 * d * ((1 / 2 : ℝ) ^ i + (i : ℝ) * (1 / 2) ^ i) := by
    intro i
    have hz : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have h := psi_le (le_refl (unitBall d)) hz
    have e : (1 + (1 / 2 : ℝ) ^ i) / (1 / 2) ^ i = 1 + 2 ^ i := by
      rw [one_div_pow]; field_simp; ring
    rw [e] at h
    have hl : Real.log (1 + 2 ^ i) ≤ (i : ℝ) + 1 := by
      have h2 : (1 : ℝ) + 2 ^ i ≤ 2 ^ (i + 1) := by
        rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num); linarith
      calc Real.log (1 + 2 ^ i) ≤ Real.log (2 ^ (i + 1)) := Real.log_le_log (by positivity) h2
        _ = (i + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (i + 1) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := Real.log_two_lt_d9; linarith
        _ = i + 1 := by ring
    have : psi (unitBall d) ((1 / 2 : ℝ) ^ i) ≤ d * ((i : ℝ) + 1) :=
      h.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range J) => hb i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have g1 := sum_geom_half J
  have g2 := sum_j_geom_half J
  have : ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i *
      (psi (unitBall d) ((1 / 2 : ℝ) ^ i) + psi (unitBall d) ((1 / 2 : ℝ) ^ i)) ≤ 8 * d := by
    nlinarith
  have h6 : (0 : ℝ) < 6 ^ d := by positivity
  nlinarith

/-- Choice of scale: `w/32 ≤ 2^{-j} ≤ w/16`, and `j ≤ 16 T` when `w > 1/T`. -/
lemma scale_exists {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 2) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ j ≤ w / 16 ∧ w / 32 ≤ (1 / 2 : ℝ) ^ j ∧
      ∀ T : ℕ, 1 ≤ T → 1 / (T : ℝ) < w → j < 16 * T + 1 := by
  have hex : ∃ j : ℕ, (1 / 2 : ℝ) ^ j ≤ w / 16 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < w / 16 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨n, hn.le⟩
  classical
  set j := Nat.find hex with hj
  have hj1 : (1 / 2 : ℝ) ^ j ≤ w / 16 := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h; rw [h, pow_zero] at hj1; linarith
  obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ (1 / 2 : ℝ) ^ m ≤ w / 16 := Nat.find_min hex (by omega)
  push Not at hmin
  refine ⟨j, hj1, ?_, ?_⟩
  · rw [hm, pow_succ]; linarith
  · intro T hTpos hT
    have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
    have h1 : 1 / (16 * (T : ℝ)) < (1 / 2) ^ m := by
      have : 1 / (16 * (T : ℝ)) = (1 / T) / 16 := by field_simp
      rw [this]; linarith
    have h2 : (2 : ℝ) ^ m < 16 * T := by
      rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at h1; linarith
    have h3 : m < 2 ^ m := Nat.lt_two_pow_self
    have h4 : (2 ^ m : ℕ) < 16 * T := by exact_mod_cast h2
    omega

/-- Strong overlap with an accepted price, any scale `z ≤ w/16`. -/
lemma strong_cut_gen (hd : 1 ≤ d) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d) {z : ℝ} (hz0 : 0 < z)
    (hzw : 16 * z ≤ max (width S x) (width B x)) (hws : ¬ WeakS S B x) (hwb : ¬ WeakB S B x)
    (g : ℝ) (hsg : ⟪s, x⟫ ≤ g) (hgb : g ≤ ⟪b, x⟫) :
    steiner (cutLe S x g) z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S z ∨
    steiner (cutGe B x g) z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B z := by
  have hxn : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  have e : (1 / 4 : ℝ) / (1 + 2 * (1 / 4)) = 1 / 6 := by norm_num
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  unfold WeakS at hws; unfold WeakB at hwb
  have cutS : g ≤ projHigh S x - 1 / 4 * width S x → z ≤ 1 / 4 * width S x →
      steiner (cutLe S x g) z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S z := by
    intro h1 h2
    have hwpos : 0 < width S x := by linarith
    have := steiner_cutLe_cap hS.compact hS.convex hS.nonempty (ne_zero_of_width_pos hS hwpos)
      hxn (α := 1 / 4) (by norm_num) hz0.le h2 h1
    rwa [e] at this
  have cutB : projLow B x + 1 / 4 * width B x ≤ g → z ≤ 1 / 4 * width B x →
      steiner (cutGe B x g) z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B z := by
    intro h1 h2
    have hwpos : 0 < width B x := by linarith
    have := steiner_cutGe_cap hB.compact hB.convex hB.nonempty (ne_zero_of_width_pos hB hwpos)
      hxn (α := 1 / 4) (by norm_num) hz0.le h2 h1
    rwa [e] at this
  unfold width at *
  rcases le_total (projHigh B x - projLow B x) (projHigh S x - projLow S x) with hw | hw
  · have hwS : 16 * z ≤ projHigh S x - projLow S x := by rwa [max_eq_left hw] at hzw
    have hmid : projLow B x < (projLow S x + projHigh S x) / 2 :=
      lt_of_not_ge (fun hc => hws ⟨hw, hc⟩)
    by_cases h1 : g ≤ projHigh S x - 1 / 4 * (projHigh S x - projLow S x)
    · left; exact cutS h1 (by linarith)
    · right
      push Not at h1
      have hwB : projHigh S x - projLow S x ≤ 4 * (projHigh B x - projLow B x) := by
        by_contra hc; push Not at hc; linarith
      apply cutB
      · by_contra hc; push Not at hc
        by_cases hw' : projHigh S x - projLow S x ≤ projHigh B x - projLow B x
        · exact hwb ⟨hw', by linarith⟩
        · linarith
      · linarith
  · have hwB : 16 * z ≤ projHigh B x - projLow B x := by rwa [max_eq_right hw] at hzw
    have hmid : (projLow B x + projHigh B x) / 2 < projHigh S x :=
      lt_of_not_ge (fun hc => hwb ⟨hw, hc⟩)
    by_cases h1 : projLow B x + 1 / 4 * (projHigh B x - projLow B x) ≤ g
    · right; exact cutB h1 (by linarith)
    · left
      push Not at h1
      have hwS : projHigh B x - projLow B x ≤ 4 * (projHigh S x - projLow S x) := by
        by_contra hc; push Not at hc; linarith
      apply cutS
      · by_contra hc; push Not at hc
        by_cases hw' : projHigh B x - projLow B x ≤ projHigh S x - projLow S x
        · exact hws ⟨hw', by linarith⟩
        · linarith
      · linarith

/-- Grid on the hull `[lo, hi]`. -/
def g48 (N : ℕ) (lo hi : ℝ) (k : ℕ) : ℝ := lo + (hi - lo) * (grid N k + 1) / 2

lemma g48_count (N : ℕ) (hN : 0 < N) {lo hi sv bv : ℝ} (hlo : lo ≤ sv) (hhi : bv ≤ hi)
    (hlh : lo < hi) :
    (N : ℝ) * (bv - sv) / (hi - lo) - 1 ≤
      ((Finset.univ.filter (fun k : Fin N => sv ≤ g48 N lo hi k ∧ g48 N lo hi k ≤ bv)).card : ℝ) := by
  have hL : 0 < hi - lo := by linarith
  set a := 2 * (sv - lo) / (hi - lo) - 1
  set b := 2 * (bv - lo) / (hi - lo) - 1
  have ha : -1 ≤ a := by
    have : 0 ≤ 2 * (sv - lo) / (hi - lo) := div_nonneg (by linarith) hL.le
    linarith
  have hb : b ≤ 1 := by
    have : 2 * (bv - lo) / (hi - lo) ≤ 2 := by rw [div_le_iff₀ hL]; linarith
    linarith
  have hc := grid_count N hN a b ha hb
  have e : (N : ℝ) * (b - a) / 2 = (N : ℝ) * (bv - sv) / (hi - lo) := by
    simp only [a, b]; field_simp; ring
  rw [e] at hc
  refine hc.trans ?_
  exact_mod_cast Finset.card_le_card (fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨h1, h2⟩ := hk
    have ea : lo + (hi - lo) * (a + 1) / 2 = sv := by simp only [a]; field_simp; ring
    have eb : lo + (hi - lo) * (b + 1) / 2 = bv := by simp only [b]; field_simp; ring
    unfold g48
    constructor
    · rw [← ea]; have := mul_le_mul_of_nonneg_left (show a + 1 ≤ grid N k + 1 by linarith) hL.le
      linarith
    · rw [← eb]; have := mul_le_mul_of_nonneg_left (show grid N k + 1 ≤ b + 1 by linarith) hL.le
      linarith)

/-! ### Algorithm 2 -/

def Sep (S B : Set (Euc d)) (x : Euc d) : Prop := projHigh S x ≤ projLow B x

def hullLo (S B : Set (Euc d)) (x : Euc d) : ℝ := min (projLow S x) (projLow B x)
def hullHi (S B : Set (Euc d)) (x : Euc d) : ℝ := max (projHigh S x) (projHigh B x)

def act48 (N : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (k : ℕ) : ℝ × ℝ := by
  classical
  exact if Sep st.1 st.2 x then (projHigh st.1 x, projHigh st.1 x)
    else if WeakS st.1 st.2 x then (mid st.1 x, mid st.1 x)
    else if WeakB st.1 st.2 x then (mid st.2 x, mid st.2 x)
    else (g48 N (hullLo st.1 st.2 x) (hullHi st.1 st.2 x) k,
      g48 N (hullLo st.1 st.2 x) (hullHi st.1 st.2 x) k)

def upd48 (N : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (k : ℕ) (f : Bool) :
    Set (Euc d) × Set (Euc d) := by
  classical
  exact if Sep st.1 st.2 x then st
    else if WeakS st.1 st.2 x then
      (if f then cutLe st.1 x (mid st.1 x) else cutGe st.1 x (mid st.1 x), st.2)
    else if WeakB st.1 st.2 x then
      (st.1, if f then cutGe st.2 x (mid st.2 x) else cutLe st.2 x (mid st.2 x))
    else if f then (cutLe st.1 x (g48 N (hullLo st.1 st.2 x) (hullHi st.1 st.2 x) k),
      cutGe st.2 x (g48 N (hullLo st.1 st.2 x) (hullHi st.1 st.2 x) k)) else st

def rpol48 (d N : ℕ) : RPolicy d (Set (Euc d) × Set (Euc d)) Bool where
  init := (unitBall d, unitBall d)
  act := act48 N
  upd := upd48 N

lemma act48_bb (N : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (k : ℕ) :
    (act48 N st x k).1 ≤ (act48 N st x k).2 := by
  unfold act48; split_ifs <;> simp

lemma round48_good (N : ℕ) (k : ℕ) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) :
    let pq := act48 N (S, B) x k
    let st' := upd48 N (S, B) x k (decide (⟪s, x⟫ ≤ pq.1 ∧ pq.2 ≤ ⟪b, x⟫))
    Good st'.1 s ∧ Good st'.2 b ∧ st'.1 ⊆ S ∧ st'.2 ⊆ B := by
  intro pq st'
  have hbl := hB.projLow_le x
  have hsh := hS.le_projHigh x
  set g := g48 N (hullLo S B x) (hullHi S B x) k
  by_cases h0 : Sep S B x
  · have : st' = (S, B) := by simp only [st', upd48, if_pos h0]
    rw [this]; exact ⟨hS, hB, le_rfl, le_rfl⟩
  by_cases h1 : WeakS S B x
  · have hpq : pq = (mid S x, mid S x) := by simp only [pq, act48, if_neg h0, if_pos h1]
    have hm : mid S x ≤ ⟪b, x⟫ := h1.2.trans hbl
    have : st' = (if ⟪s, x⟫ ≤ mid S x then cutLe S x (mid S x) else cutGe S x (mid S x), B) := by
      simp only [st', upd48, if_neg h0, if_pos h1, hpq, hm, and_true, decide_eq_true_eq]
    rw [this]
    refine ⟨?_, hB, ?_, le_rfl⟩
    · split_ifs with h
      · exact hS.cutLe x _ h
      · exact hS.cutGe x _ (le_of_lt (not_le.mp h))
    · split_ifs
      · exact cutLe_subset _ _ _
      · exact cutGe_subset _ _ _
  by_cases h2 : WeakB S B x
  · have hpq : pq = (mid B x, mid B x) := by simp only [pq, act48, if_neg h0, if_neg h1, if_pos h2]
    have hm : ⟪s, x⟫ ≤ mid B x := hsh.trans h2.2
    have : st' = (S, if mid B x ≤ ⟪b, x⟫ then cutGe B x (mid B x) else cutLe B x (mid B x)) := by
      simp only [st', upd48, if_neg h0, if_neg h1, if_pos h2, hpq, hm, true_and, decide_eq_true_eq]
    rw [this]
    refine ⟨hS, ?_, le_rfl, ?_⟩
    · split_ifs with h
      · exact hB.cutGe x _ h
      · exact hB.cutLe x _ (le_of_lt (not_le.mp h))
    · split_ifs
      · exact cutGe_subset _ _ _
      · exact cutLe_subset _ _ _
  · have hpq : pq = (g, g) := by
      simp only [pq, act48, if_neg h0, if_neg h1, if_neg h2, g]
    by_cases ht : ⟪s, x⟫ ≤ g ∧ g ≤ ⟪b, x⟫
    · have : st' = (cutLe S x g, cutGe B x g) := by
        simp only [st', upd48, if_neg h0, if_neg h1, if_neg h2, hpq, ht, and_self,
          decide_true, if_true, g]
      rw [this]
      exact ⟨hS.cutLe x _ ht.1, hB.cutGe x _ ht.2, cutLe_subset _ _ _, cutGe_subset _ _ _⟩
    · have : st' = (S, B) := by
        simp only [st', upd48, if_neg h0, if_neg h1, if_neg h2, hpq, ht, decide_false,
          Bool.false_eq_true, if_false]
      rw [this]; exact ⟨hS, hB, le_rfl, le_rfl⟩

/-- The gain-from-trade loss of a round. -/
def lossG (sv bv : ℝ) (pq : ℝ × ℝ) : ℝ :=
  max (bv - sv) 0 - (if sv ≤ pq.1 ∧ pq.2 ≤ bv then bv - sv else 0)

lemma lossG_le_max (sv bv : ℝ) (pq : ℝ × ℝ) (hpq : pq.1 ≤ pq.2) :
    lossG sv bv pq ≤ max (bv - sv) 0 := by
  unfold lossG; split_ifs with h
  · have : sv ≤ bv := by linarith [h.1, h.2]
    linarith [le_max_left (bv - sv) 0]
  · simp

lemma lossG_trade (sv bv : ℝ) (pq : ℝ × ℝ) (hpq : pq.1 = pq.2) (h : sv ≤ pq.1 ∧ pq.2 ≤ bv) :
    lossG sv bv pq ≤ 0 := by
  unfold lossG; rw [if_pos h]
  have : sv ≤ bv := by linarith [h.1, h.2]
  rw [max_eq_left (by linarith)]; simp

/-- One round of Algorithm 2, averaged over the `T + 1` grid seeds. -/
lemma round48_sum (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d) :
    ∑ k : Fin (T + 1), (lossG ⟪s, x⟫ ⟪b, x⟫ (act48 (T + 1) (S, B) x k) +
      Pot48 (16 * T + 1) (upd48 (T + 1) (S, B) x k (decide (⟪s, x⟫ ≤ (act48 (T + 1) (S, B) x k).1 ∧
          (act48 (T + 1) (S, B) x k).2 ≤ ⟪b, x⟫))).1
        (upd48 (T + 1) (S, B) x k (decide (⟪s, x⟫ ≤ (act48 (T + 1) (S, B) x k).1 ∧
          (act48 (T + 1) (S, B) x k).2 ≤ ⟪b, x⟫))).2) ≤
      (T + 1) * (Pot48 (16 * T + 1) S B + 4 / T) := by
  set J := 16 * T + 1
  set N := T + 1
  set sv := ⟪s, x⟫
  set bv := ⟪b, x⟫
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < 4 / T := by positivity
  have hP := Pot48_nonneg J hS hB
  have hcard : ∑ _k : Fin N, (Pot48 J S B + 4 / T) = (T + 1) * (Pot48 J S B + 4 / T) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp only [N]; push_cast; ring
  -- generic per-seed facts
  have hgen : ∀ k : Fin N,
      lossG sv bv (act48 N (S, B) x k) ≤ max (bv - sv) 0 ∧
      Pot48 J (upd48 N (S, B) x k (decide (sv ≤ (act48 N (S, B) x k).1 ∧
          (act48 N (S, B) x k).2 ≤ bv))).1
        (upd48 N (S, B) x k (decide (sv ≤ (act48 N (S, B) x k).1 ∧
          (act48 N (S, B) x k).2 ≤ bv))).2 ≤ Pot48 J S B := by
    intro k
    refine ⟨lossG_le_max _ _ _ (act48_bb _ _ _ _), ?_⟩
    have hg := round48_good N k (x := x) hS hB
    exact Pot48_mono J hS hB hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  by_cases h0 : Sep S B x
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    have hpq : act48 N (S, B) x k = (projHigh S x, projHigh S x) := by
      simp only [act48, if_pos h0]
    have hl : lossG sv bv (act48 N (S, B) x k) ≤ 0 := by
      rw [hpq]; exact lossG_trade _ _ _ rfl ⟨hsh, h0.trans hbl⟩
    have := (hgen k).2
    linarith
  have hns : projLow B x < projHigh S x := lt_of_not_ge h0
  have hW : max (bv - sv) 0 ≤ width S x + width B x := by
    unfold width
    apply max_le
    · linarith
    · have := hS.width_nonneg x; have := hB.width_nonneg x; unfold width at *; linarith
  by_cases hsmall : max (width S x) (width B x) ≤ 1 / T
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    obtain ⟨h1, h2⟩ := hgen k
    rw [max_le_iff] at hsmall
    have : 4 / (T : ℝ) = 2 * (1 / T) + 2 * (1 / T) := by ring
    linarith
  have hwmax : 1 / (T : ℝ) < max (width S x) (width B x) := lt_of_not_ge hsmall
  have hw2 : max (width S x) (width B x) ≤ 2 := max_le (hS.width_le_two hx) (hB.width_le_two hx)
  have hwpos : 0 < max (width S x) (width B x) := lt_trans (by positivity) hwmax
  obtain ⟨j, hj1, hj2, hj3⟩ := scale_exists hwpos hw2
  have hjJ : j < J := hj3 T hT hwmax
  have hzj : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have hWw : width S x + width B x ≤ 2 * max (width S x) (width B x) := by
    have := le_max_left (width S x) (width B x); have := le_max_right (width S x) (width B x)
    linarith
  by_cases h1 : WeakS S B x
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    have hpq : act48 N (S, B) x k = (mid S x, mid S x) := by simp only [act48, if_neg h0, if_pos h1]
    have hwS : max (width S x) (width B x) = width S x := max_eq_left h1.1
    have hwSpos : 0 < width S x := by rw [← hwS]; exact hwpos
    have hx0 := ne_zero_of_width_pos hS hwSpos
    have hc := lemma_4_6' hS.compact hS.convex hS.nonempty x hx0 hx ((1 / 2) ^ j) hzj.le
      (by rw [hwS] at hj1; linarith)
    have hgood := round48_good N k (x := x) hS hB
    have hl := (hgen k).1
    rw [hpq] at hgood hl ⊢
    dsimp only at hgood ⊢
    have hm : mid S x ≤ bv := h1.2.trans hbl
    have hst : upd48 N (S, B) x k (decide (sv ≤ mid S x ∧ mid S x ≤ bv)) =
        (if sv ≤ mid S x then cutLe S x (mid S x) else cutGe S x (mid S x), B) := by
      simp only [upd48, if_neg h0, if_pos h1, hm, and_true, decide_eq_true_eq]
    rw [hst] at hgood ⊢
    dsimp only at hgood ⊢
    have hq := quarter_pow hd
    have hdrop := Pot48_drop J hS hB hgood.1 hB hgood.2.2.1 le_rfl hjJ (by positivity) hq.1 hq.2
      (Or.inl (by split_ifs; exacts [hc.1, hc.2]))
    rw [hwS] at hj2 hWw
    linarith
  by_cases h2 : WeakB S B x
  · rw [← hcard]
    apply Finset.sum_le_sum; intro k _
    have hpq : act48 N (S, B) x k = (mid B x, mid B x) := by
      simp only [act48, if_neg h0, if_neg h1, if_pos h2]
    have hwB : max (width S x) (width B x) = width B x := max_eq_right h2.1
    have hwBpos : 0 < width B x := by rw [← hwB]; exact hwpos
    have hx0 := ne_zero_of_width_pos hB hwBpos
    have hc := lemma_4_6' hB.compact hB.convex hB.nonempty x hx0 hx ((1 / 2) ^ j) hzj.le
      (by rw [hwB] at hj1; linarith)
    have hgood := round48_good N k (x := x) hS hB
    have hl := (hgen k).1
    rw [hpq] at hgood hl ⊢
    dsimp only at hgood ⊢
    have hm : sv ≤ mid B x := hsh.trans h2.2
    have hst : upd48 N (S, B) x k (decide (sv ≤ mid B x ∧ mid B x ≤ bv)) =
        (S, if mid B x ≤ bv then cutGe B x (mid B x) else cutLe B x (mid B x)) := by
      simp only [upd48, if_neg h0, if_neg h1, if_pos h2, hm, true_and, decide_eq_true_eq]
    rw [hst] at hgood ⊢
    dsimp only at hgood ⊢
    have hq := quarter_pow hd
    have hdrop := Pot48_drop J hS hB hS hgood.2.1 le_rfl hgood.2.2.2 hjJ (by positivity) hq.1 hq.2
      (Or.inr (by split_ifs; exacts [hc.2, hc.1]))
    rw [hwB] at hj2 hWw
    linarith
  -- strong overlap
  set w := max (width S x) (width B x)
  set g : ℕ → ℝ := fun k => g48 N (hullLo S B x) (hullHi S B x) k
  have hterm : ∀ k : Fin N,
      lossG sv bv (act48 N (S, B) x k) +
        Pot48 J (upd48 N (S, B) x k (decide (sv ≤ (act48 N (S, B) x k).1 ∧
          (act48 N (S, B) x k).2 ≤ bv))).1
          (upd48 N (S, B) x k (decide (sv ≤ (act48 N (S, B) x k).1 ∧
          (act48 N (S, B) x k).2 ≤ bv))).2 ≤
      Pot48 J S B + max (bv - sv) 0 - 2 * w * (if sv ≤ g k ∧ g k ≤ bv then 1 else 0) := by
    intro k
    obtain ⟨hl, hp⟩ := hgen k
    have hpq : act48 N (S, B) x k = (g k, g k) := by
      simp only [act48, if_neg h0, if_neg h1, if_neg h2, g]
    by_cases ht : sv ≤ g k ∧ g k ≤ bv
    · rw [if_pos ht]
      have hl0 : lossG sv bv (act48 N (S, B) x k) ≤ 0 := by
        rw [hpq]; exact lossG_trade _ _ _ rfl ht
      have hst : upd48 N (S, B) x k (decide (sv ≤ (act48 N (S, B) x k).1 ∧
          (act48 N (S, B) x k).2 ≤ bv)) = (cutLe S x (g k), cutGe B x (g k)) := by
        rw [hpq]; dsimp only
        simp only [upd48, if_neg h0, if_neg h1, if_neg h2, ht, and_self, decide_true, if_true, g]
      rw [hst]
      have hGS := hS.cutLe x _ ht.1
      have hGB := hB.cutGe x _ ht.2
      have hs6 := sixth_pow hd
      have hc := strong_cut_gen hd hS hB hx hzj (by linarith) h1 h2 (g k) ht.1 ht.2
      have := Pot48_drop J hS hB hGS hGB (cutLe_subset _ _ _) (cutGe_subset _ _ _) hjJ
        (by positivity) hs6.1 hs6.2 hc
      have := le_max_right (bv - sv) 0
      linarith
    · rw [if_neg ht]; linarith
  refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : ((N : ℕ) : ℝ) = (T : ℝ) + 1 := by simp only [N]; push_cast; ring
  rw [hN]
  have h4T : 4 ≤ ((T : ℝ) + 1) * (4 / T) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  rcases le_total (bv - sv) 0 with hm | hm
  · rw [max_eq_right hm]
    have : (0 : ℝ) ≤ ((Finset.univ.filter (fun k : Fin N => sv ≤ g k ∧ g k ≤ bv)).card : ℝ) := by
      positivity
    have : 0 ≤ w := hwpos.le
    nlinarith
  · rw [max_eq_left hm]
    have hlo : hullLo S B x ≤ sv := (min_le_left _ _).trans hsl
    have hhi : bv ≤ hullHi S B x := hbh.trans (le_max_right _ _)
    have hlh : hullLo S B x < hullHi S B x :=
      lt_of_le_of_lt (min_le_right _ _) (hns.trans_le (le_max_left _ _))
    have hcount := g48_count N (by omega) hlo hhi hlh
    rw [hN] at hcount
    have hlen : hullHi S B x - hullLo S B x ≤ 2 * w := by
      have : hullHi S B x - hullLo S B x ≤ width S x + width B x := by
        unfold hullHi hullLo width
        rcases le_total (projHigh S x) (projHigh B x) with a | a <;>
        rcases le_total (projLow S x) (projLow B x) with c | c <;>
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, a, c] <;> linarith
      linarith
    set L := hullHi S B x - hullLo S B x
    have hLpos : 0 < L := by linarith
    set cnt := ((Finset.univ.filter (fun k : Fin N => sv ≤ g k ∧ g k ≤ bv)).card : ℝ)
    have key : ((T : ℝ) + 1) * (bv - sv) ≤ 2 * w * (cnt + 1) := by
      have h1' : ((T : ℝ) + 1) * (bv - sv) / L ≤ cnt + 1 := by linarith
      rw [div_le_iff₀ hLpos] at h1'
      have : 0 ≤ cnt + 1 := by positivity
      nlinarith
    nlinarith

lemma rrun48_good (N : ℕ) (I : Instance d) (r : ℕ → ℕ) (t : ℕ) :
    Good ((rpol48 d N).rrun oneBit I r t).1 I.s ∧ Good ((rpol48 d N).rrun oneBit I r t).2 I.b := by
  induction t with
  | zero => exact ⟨good_ball I.s_mem, good_ball I.b_mem⟩
  | succ t ih =>
    have h := round48_good N (r t) (x := I.x t) ih.1 ih.2
    simp only [Prod.mk.eta] at h
    exact ⟨h.1, h.2.1⟩

theorem thm48 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ T : ℕ,
      ∃ A : RandAlgorithm d Bool, ∀ I : Instance d,
        (∀ ω, BudgetBalanced oneBit (A.alg ω) I T) ∧
          A.GftIntegrable oneBit I T ∧
          A.expGftRegret oneBit I T ≤ C * (d : ℝ) * (6 : ℝ) ^ d := by
  refine ⟨520, by norm_num, fun d hd T => ⟨mkRand T (T + 1) (rpol48 d (T + 1)), fun I => ⟨?_, ?_, ?_⟩⟩⟩
  · intro ω t _
    show (prices oneBit ((rpol48 d (T + 1)).pol (seedVal ω)).alg I t).1 ≤
      (prices oneBit ((rpol48 d (T + 1)).pol (seedVal ω)).alg I t).2
    rw [RPolicy.prices_eq]; exact act48_bb _ _ _ _
  · exact mkRand_gftIntegrable T (T + 1) (rpol48 d (T + 1)) _ _ _
  · rw [mkRand_expGft]
    have hc : (0 : ℝ) < Fintype.card (Fin T → Fin (T + 1)) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hc]
    set π := rpol48 d (T + 1)
    set J := 16 * T + 1
    let L : (Fin T → Fin (T + 1)) → ℕ → ℝ := fun ω t =>
      lossG (I.sv t) (I.bv t) (act48 (T + 1) (π.rrun oneBit I (seedVal ω) t) (I.x t) (seedVal ω t))
    let Φ : (Fin T → Fin (T + 1)) → ℕ → ℝ := fun ω t =>
      Pot48 J (π.rrun oneBit I (seedVal ω) t).1 (π.rrun oneBit I (seedVal ω) t).2 +
        4 * ((T : ℝ) - t) / T
    have hreg : ∀ ω : Fin T → Fin (T + 1),
        gftRegret oneBit (π.pol (seedVal ω)).alg I T = ∑ t ∈ Finset.range T, L ω t := by
      intro ω
      rw [gftRegret_eq]
      apply Finset.sum_congr rfl; intro t _
      rw [gft_eq, RPolicy.prices_eq]; rfl
    simp_rw [hreg]
    have hP0 : 512 * (d : ℝ) * 6 ^ d + 4 ≤ 520 * (d : ℝ) * 6 ^ d := by
      have hd6 : (1 : ℝ) ≤ d * 6 ^ d := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ 6 ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith
    have := avg_potential (N := T + 1) (by omega) L Φ (512 * (d : ℝ) * 6 ^ d + 4) ?_ ?_ ?_
    · rw [mul_comm] at this
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right hP0 hc.le
    · intro t ht ω
      have hT1 : 1 ≤ T := by omega
      have hcg : ∀ k : Fin (T + 1), π.rrun oneBit I (seedVal (Function.update ω ⟨t, ht⟩ k)) t =
          π.rrun oneBit I (seedVal ω) t := fun k =>
        π.rrun_congr oneBit I _ _ t (fun n hn => seedVal_update_lt ω t ht k n hn)
      have hsv : ∀ k : Fin (T + 1), seedVal (Function.update ω ⟨t, ht⟩ k) t = k :=
        fun k => seedVal_update_eq ω t ht k
      simp only [L, Φ, RPolicy.rrun]
      simp_rw [hcg, hsv]
      set st := π.rrun oneBit I (seedVal ω) t
      have hg := rrun48_good (T + 1) I (seedVal ω) t
      have key := round48_sum hd hT1 hg.1 hg.2 (I.x_mem t)
      simp only [Prod.mk.eta] at key
      rw [sum_shift]
      calc _ ≤ ((T : ℝ) + 1) * (Pot48 J st.1 st.2 + 4 / T) +
            ((T + 1 : ℕ) : ℝ) * (4 * ((T : ℝ) - ((t + 1 : ℕ) : ℝ)) / T) := add_le_add key le_rfl
        _ = _ := by
            have hT1r : (1 : ℝ) ≤ T := by exact_mod_cast hT1
            have : (T : ℝ) ≠ 0 := by positivity
            push_cast; field_simp; ring
    · intro ω
      have hg := rrun48_good (T + 1) I (seedVal ω) T
      have := Pot48_nonneg J hg.1 hg.2
      simp only [Φ, sub_self, mul_zero, zero_div, add_zero]; exact this
    · intro ω
      simp only [Φ, RPolicy.rrun, π, rpol48, Nat.cast_zero, sub_zero]
      have := Pot48_init_le hd J
      have e : 4 * (T : ℝ) / T ≤ 4 := by
        rcases Nat.eq_zero_or_pos T with h | h
        · subst h; simp
        · have : (0 : ℝ) < T := by exact_mod_cast h
          rw [mul_div_assoc, div_self this.ne']; norm_num
      linarith

end

end CtxBilateralTrade.Work


open CtxBilateralTrade

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ T : ℕ,
      ∃ A : RandAlgorithm d Bool, ∀ I : Instance d,
        (∀ ω, BudgetBalanced oneBit (A.alg ω) I T) ∧
          A.GftIntegrable oneBit I T ∧
          A.expGftRegret oneBit I T ≤ C * (d : ℝ) * (6 : ℝ) ^ d :=
  CtxBilateralTrade.Work.thm48
