-- Prove2me | solution 1 for CtxBilateralTrade.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:31:04.695+00:00
-- url     : https://prove2.me/submissions/0a1bfd1c-9d2a-4614-9da5-dff5d9424560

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

noncomputable section

variable {d : ℕ}

/-! ### Unbalanced prices (Lemmas 5.1 and 5.2, geometric form) -/

/-- Thin slab of the Steiner set, relative to the width. -/
lemma steiner_slab {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) {z : ℝ} (hz : 0 ≤ z) (hw : 0 < width K x) (t : ℝ) {w : ℝ}
    (hw0 : 0 ≤ w) :
    (volume ((K + z • unitBall d) ∩ {v | t < ⟪v, x⟫ ∧ ⟪v, x⟫ ≤ t + w})).toReal ≤
      2 * d * w / width K x * (steiner K z).toReal := by
  have hd := d_pos_of_ne_zero' hx
  set M := K + z • unitBall d
  obtain ⟨uL, huL, uR, huR, hL, hR⟩ := steinerSet_extremes hKc hKne hx hz
  have hmin : ∀ v ∈ M, ⟪uL, x⟫ ≤ ⟪v, x⟫ := by
    intro v hv; rw [hL]; exact (steinerSet_level hKc x hz hv).1
  have hmax : ∀ v ∈ M, ⟪v, x⟫ ≤ ⟪uR, x⟫ := by
    intro v hv; rw [hR]; exact (steinerSet_level hKc x hz hv).2
  have hzx : 0 ≤ z * ‖x‖ := by positivity
  have hLw : width K x ≤ ⟪uR, x⟫ - ⟪uL, x⟫ := by rw [hL, hR]; unfold width; linarith
  have h := slab_lipschitz hd (convex_steinerSet hKcv z) (measurableSet_steinerSet hKc z)
    (steiner_ne_top' hKc z) hx huL huR hmin hmax (by linarith) t hw0
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  apply div_le_div_of_nonneg_left (by positivity) hw hLw

/-- Seller refuses `m + z`. -/
lemma refuse_seller {K : Set (Euc d)} {x : Euc d} (hx1 : ‖x‖ ≤ 1) {z : ℝ} (hz : 0 ≤ z) (m : ℝ) :
    steiner (cutGe K x (m + z)) z ≤ volume {v | v ∈ K + z • unitBall d ∧ m ≤ ⟪v, x⟫} := by
  apply measure_mono
  rintro _ ⟨k, ⟨hk, hkc⟩, u, hu, rfl⟩
  refine ⟨Set.add_mem_add hk hu, ?_⟩
  have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
  have : z * ‖x‖ ≤ z := mul_le_of_le_one_right hz hx1
  show m ≤ ⟪k + u, x⟫
  rw [inner_add_left]; linarith [h3.1]

/-- Buyer refuses `m - z`. -/
lemma refuse_buyer {K : Set (Euc d)} {x : Euc d} (hx1 : ‖x‖ ≤ 1) {z : ℝ} (hz : 0 ≤ z) (m : ℝ) :
    steiner (cutLe K x (m - z)) z ≤ volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ m} := by
  apply measure_mono
  rintro _ ⟨k, ⟨hk, hkc⟩, u, hu, rfl⟩
  refine ⟨Set.add_mem_add hk hu, ?_⟩
  have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
  have : z * ‖x‖ ≤ z := mul_le_of_le_one_right hz hx1
  show ⟪k + u, x⟫ ≤ m
  rw [inner_add_left]; linarith [h3.2]

/-- Seller accepts `m + z`, where the top `ε`-fraction of `K + z𝔹` lies above `m`. -/
lemma accept_seller {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) {z : ℝ} (hz : 0 ≤ z) (hw : 0 < width K x)
    {m ε : ℝ} (hε : 0 ≤ ε)
    (hm : volume {v | v ∈ K + z • unitBall d ∧ m ≤ ⟪v, x⟫} = ENNReal.ofReal ε * steiner K z) :
    steiner (cutLe K x (m + z)) z ≤
      ENNReal.ofReal (1 - ε + 4 * d * z / width K x) * steiner K z := by
  set M := K + z • unitBall d with hM
  have hV := steiner_ne_top' hKc z
  have hMm := measurableSet_steinerSet hKc z
  -- the update lies below m + 2z
  have hsub : steiner (cutLe K x (m + z)) z ≤ volume (M ∩ {v | ⟪v, x⟫ ≤ m + 2 * z}) := by
    apply measure_mono
    rintro _ ⟨k, ⟨hk, hkc⟩, u, hu, rfl⟩
    refine ⟨Set.add_mem_add hk hu, ?_⟩
    have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
    have : z * ‖x‖ ≤ z := mul_le_of_le_one_right hz hx1
    show ⟪k + u, x⟫ ≤ m + 2 * z
    have hkc' : ⟪k, x⟫ ≤ m + z := hkc
    rw [inner_add_left]; linarith [h3.2]
  have hfin : volume (M ∩ {v | ⟪v, x⟫ ≤ m + 2 * z}) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
  have hslab := lowerVol_slab hMm hV x (show m ≤ m + 2 * z by linarith)
  have hsl := steiner_slab hKc hKcv hKne hx hz hw m (show 0 ≤ 2 * z by linarith)
  -- lowerVol at m
  have hsplit := vol_split M x m
  rw [← vol_upper_eq' M hx m] at hsplit
  change volume (M ∩ {v | ⟪v, x⟫ ≤ m}) + volume {v | v ∈ M ∧ m ≤ ⟪v, x⟫} = steiner K z at hsplit
  rw [hm] at hsplit
  have hlow : lowerVol M x m = (1 - ε) * (steiner K z).toReal := by
    unfold lowerVol
    have h1 : volume (M ∩ {v | ⟪v, x⟫ ≤ m}) ≠ ⊤ :=
      ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
    have := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add h1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε] at this
    linarith
  have hreal : lowerVol M x (m + 2 * z) ≤ (1 - ε + 4 * d * z / width K x) * (steiner K z).toReal := by
    rw [hslab, hlow]
    have e : 2 * d * (2 * z) / width K x = 4 * d * z / width K x := by ring
    rw [e] at hsl
    nlinarith
  calc steiner (cutLe K x (m + z)) z ≤ volume (M ∩ {v | ⟪v, x⟫ ≤ m + 2 * z}) := hsub
    _ = ENNReal.ofReal (lowerVol M x (m + 2 * z)) := by unfold lowerVol; rw [ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal ((1 - ε + 4 * d * z / width K x) * (steiner K z).toReal) :=
        ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (1 - ε + 4 * d * z / width K x) * steiner K z := by
        rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]

/-- Buyer accepts `m - z`, where the bottom `ε`-fraction of `K + z𝔹` lies below `m`. -/
lemma accept_buyer {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) {z : ℝ} (hz : 0 ≤ z) (hw : 0 < width K x)
    {m ε : ℝ} (hε : 0 ≤ ε)
    (hm : volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ m} = ENNReal.ofReal ε * steiner K z) :
    steiner (cutGe K x (m - z)) z ≤
      ENNReal.ofReal (1 - ε + 4 * d * z / width K x) * steiner K z := by
  set M := K + z • unitBall d with hM
  have hV := steiner_ne_top' hKc z
  have hMm := measurableSet_steinerSet hKc z
  have hsub : steiner (cutGe K x (m - z)) z ≤ volume (M ∩ {v | m - 2 * z ≤ ⟪v, x⟫}) := by
    apply measure_mono
    rintro _ ⟨k, ⟨hk, hkc⟩, u, hu, rfl⟩
    refine ⟨Set.add_mem_add hk hu, ?_⟩
    have h3 := abs_le.mp (inner_le_of_mem_smul (x := x) hu hz)
    have : z * ‖x‖ ≤ z := mul_le_of_le_one_right hz hx1
    show m - 2 * z ≤ ⟪k + u, x⟫
    have hkc' : m - z ≤ ⟪k, x⟫ := hkc
    rw [inner_add_left]; linarith [h3.1]
  have hslab := lowerVol_slab hMm hV x (show m - 2 * z ≤ m by linarith)
  have hsl := steiner_slab hKc hKcv hKne hx hz hw (m - 2 * z) (show 0 ≤ 2 * z by linarith)
  rw [show m - 2 * z + 2 * z = m by ring] at hsl
  have hlowm : lowerVol M x m = ε * (steiner K z).toReal := by
    unfold lowerVol
    change (volume {v | v ∈ M ∧ ⟪v, x⟫ ≤ m}).toReal = _
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε]
  have hsplit := vol_split M x (m - 2 * z)
  rw [← vol_upper_eq' M hx (m - 2 * z)] at hsplit
  have h1 : volume (M ∩ {v | ⟪v, x⟫ ≤ m - 2 * z}) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
  have h2 : volume (M ∩ {v | m - 2 * z ≤ ⟪v, x⟫}) ≠ ⊤ :=
    ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
  have hup : (volume (M ∩ {v | m - 2 * z ≤ ⟪v, x⟫})).toReal =
      (steiner K z).toReal - lowerVol M x (m - 2 * z) := by
    have := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add h1 h2] at this
    unfold lowerVol; change _ = (steiner K z).toReal at this; linarith
  have hreal : (volume (M ∩ {v | m - 2 * z ≤ ⟪v, x⟫})).toReal ≤
      (1 - ε + 4 * d * z / width K x) * (steiner K z).toReal := by
    rw [hup]
    have e : 2 * d * (2 * z) / width K x = 4 * d * z / width K x := by ring
    rw [e] at hsl
    nlinarith
  calc steiner (cutGe K x (m - z)) z ≤ volume (M ∩ {v | m - 2 * z ≤ ⟪v, x⟫}) := hsub
    _ = ENNReal.ofReal (volume (M ∩ {v | m - 2 * z ≤ ⟪v, x⟫})).toReal := by
        rw [ENNReal.ofReal_toReal h2]
    _ ≤ ENNReal.ofReal ((1 - ε + 4 * d * z / width K x) * (steiner K z).toReal) :=
        ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (1 - ε + 4 * d * z / width K x) * steiner K z := by
        rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]

end

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

noncomputable section

variable {d : ℕ}

/-! ### Doubly exponential scales -/

/-- `a n = 2^{-2^n}`. -/
def aa (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 ^ n)

lemma aa_pos (n : ℕ) : 0 < aa n := by unfold aa; positivity

lemma aa_le_half_pow (n : ℕ) : aa n ≤ (1 / 2 : ℝ) ^ n := by
  unfold aa
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self).le

lemma aa_le_one (n : ℕ) : aa n ≤ 1 := (aa_le_half_pow n).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma aa_succ (n : ℕ) : aa (n + 1) = aa n ^ 2 := by
  unfold aa; rw [← pow_mul, pow_succ]

lemma aa_anti {m n : ℕ} (h : m ≤ n) : aa n ≤ aa m := by
  unfold aa
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

lemma aa_tendsto (w : ℝ) (hw : 0 < w) : ∃ i, aa (i + 2) < w := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hw (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  exact (aa_le_half_pow (n + 2)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- Index of Algorithm 3: the least `i` with `a_{i+2} < w`. -/
def idx53 (w : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, aa (i + 2) < w then Nat.find h else 0

lemma idx53_spec {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 2) :
    aa (idx53 w + 2) < w ∧ w ≤ 8 * aa (idx53 w) ^ 2 := by
  classical
  have h := aa_tendsto w hw
  have e : idx53 w = Nat.find h := by unfold idx53; rw [dif_pos h]
  rw [e]
  refine ⟨Nat.find_spec h, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0]; unfold aa; norm_num; linarith
  · have hmin := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    push Not at hmin
    rw [show Nat.find h - 1 + 2 = Nat.find h + 1 by omega, aa_succ] at hmin
    have : 0 ≤ aa (Nat.find h) ^ 2 := by positivity
    linarith

lemma idx53_lt {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 2) {T : ℕ} (hT : 1 ≤ T) (hwT : 1 / (T : ℝ) < w) :
    idx53 w < Nat.log 2 (Nat.log 2 T) + 1 := by
  classical
  have h := aa_tendsto w hw
  have e : idx53 w = Nat.find h := by unfold idx53; rw [dif_pos h]
  rw [e]
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · omega
  · have hmin := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    push Not at hmin
    rw [show Nat.find h - 1 + 2 = Nat.find h + 1 by omega] at hmin
    set i := Nat.find h
    -- 2^{2^{i+1}} < T
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have h1 : (1 / 2 : ℝ) ^ (2 ^ (i + 1)) > 1 / T := by unfold aa at hmin; linarith
    have h2 : ((2 : ℝ) ^ (2 ^ (i + 1))) < T := by
      rw [one_div_pow, gt_iff_lt, div_lt_div_iff₀ hTr (by positivity)] at h1; linarith
    have h3 : 2 ^ (2 ^ (i + 1)) < T := by exact_mod_cast h2
    have h4 : 2 ^ (i + 1) ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) h3.le
    have h5 : i + 1 ≤ Nat.log 2 (Nat.log 2 T) := Nat.le_log_of_pow_le (by norm_num) h4
    omega

/-- Scale `z_i = a_i a_{i+2} / (16 d)`. -/
def z53 (d i : ℕ) : ℝ := aa i * aa (i + 2) / (16 * d)

lemma z53_pos (hd : 1 ≤ d) (i : ℕ) : 0 < z53 d i := by
  unfold z53; have := aa_pos i; have := aa_pos (i + 2)
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  positivity

/-! ### Unbalanced prices -/

/-- Upper `θ`-fraction point of `K + z𝔹` along `x`. -/
def fracHigh (K : Set (Euc d)) (x : Euc d) (z θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ p ≤ ⟪v, x⟫} =
      ENNReal.ofReal θ * steiner K z then h.choose else 0

/-- Lower `θ`-fraction point of `K + z𝔹` along `x`. -/
def fracLow (K : Set (Euc d)) (x : Euc d) (z θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ p} =
      ENNReal.ofReal θ * steiner K z then h.choose else 0

lemma fracHigh_spec {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) {z θ : ℝ} (hz : 0 < z) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    volume {v | v ∈ K + z • unitBall d ∧ fracHigh K x z θ ≤ ⟪v, x⟫} =
      ENNReal.ofReal θ * steiner K z := by
  have h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ p ≤ ⟪v, x⟫} =
      ENNReal.ofReal θ * steiner K z := exists_upper_frac hKc hKcv hKne hx hz h0 h1
  unfold fracHigh; rw [dif_pos h]; exact h.choose_spec

lemma fracLow_spec {K : Set (Euc d)} (hKc : IsCompact K) (hKcv : Convex ℝ K) (hKne : K.Nonempty)
    {x : Euc d} (hx : x ≠ 0) {z θ : ℝ} (hz : 0 < z) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ fracLow K x z θ} =
      ENNReal.ofReal θ * steiner K z := by
  have h : ∃ p, volume {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ p} =
      ENNReal.ofReal θ * steiner K z := exists_lower_frac hKc hKcv hKne hx hz h0 h1
  unfold fracLow; rw [dif_pos h]; exact h.choose_spec

/-- The `θ`-point lies within the levels of the Steiner set (for `θ > 0`). -/
lemma fracHigh_le {K : Set (Euc d)} {u x : Euc d} (hK : Good K u) (hx : x ≠ 0) {z θ : ℝ}
    (hz : 0 < z) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    fracHigh K x z θ ≤ projHigh K x + z * ‖x‖ := by
  by_contra hlt
  push Not at hlt
  have hspec := fracHigh_spec hK.compact hK.convex hK.nonempty hx hz h0.le h1
  have hempty : {v | v ∈ K + z • unitBall d ∧ fracHigh K x z θ ≤ ⟪v, x⟫} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hv; exact lt_of_le_of_lt (steinerSet_level hK.compact x hz.le hv).2 hlt
  rw [hempty, measure_empty] at hspec
  have hpos : 0 < steiner K z :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hz d)).ne'
      unitBall_vol_pos.ne') (steiner_ge hK.nonempty hz)
  have : ENNReal.ofReal θ * steiner K z ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr h0).ne' hpos.ne'
  exact this hspec.symm

lemma le_fracLow {K : Set (Euc d)} {u x : Euc d} (hK : Good K u) (hx : x ≠ 0) {z θ : ℝ}
    (hz : 0 < z) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    projLow K x - z * ‖x‖ ≤ fracLow K x z θ := by
  by_contra hlt
  push Not at hlt
  have hspec := fracLow_spec hK.compact hK.convex hK.nonempty hx hz h0.le h1
  have hempty : {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ fracLow K x z θ} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hv; exact lt_of_lt_of_le hlt (steinerSet_level hK.compact x hz.le hv).1
  rw [hempty, measure_empty] at hspec
  have hpos : 0 < steiner K z :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hz d)).ne'
      unitBall_vol_pos.ne') (steiner_ge hK.nonempty hz)
  have : ENNReal.ofReal θ * steiner K z ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr h0).ne' hpos.ne'
  exact this hspec.symm

/-! ### Potential -/

def Pot53 (J : ℕ) (S B : Set (Euc d)) : ℝ :=
  ∑ i ∈ Finset.range J, 24 * (1 / 2 : ℝ) ^ i * (psi S (z53 d i) + psi B (z53 d i))

lemma Pot53_term (hd : 1 ≤ d) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) (i : ℕ) :
    24 * (1 / 2 : ℝ) ^ i * (psi S' (z53 d i) + psi B' (z53 d i)) ≤
      24 * (1 / 2 : ℝ) ^ i * (psi S (z53 d i) + psi B (z53 d i)) := by
  have hz := z53_pos hd i
  have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty hz
  have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty hz
  apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma Pot53_nonneg (hd : 1 ≤ d) (J : ℕ) {S B : Set (Euc d)} {s b : Euc d} (hS : Good S s)
    (hB : Good B b) : 0 ≤ Pot53 J S B := by
  unfold Pot53
  apply Finset.sum_nonneg; intro i _
  have hz := z53_pos hd i
  have := psi_nonneg hS.compact hS.nonempty hz
  have := psi_nonneg hB.compact hB.nonempty hz
  positivity

lemma Pot53_mono (hd : 1 ≤ d) (J : ℕ) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) : Pot53 J S' B' ≤ Pot53 J S B :=
  Finset.sum_le_sum (fun i _ => Pot53_term hd hS hB hS' hB' h1 h2 i)

/-- A cut by factor `c` at scale `j < J` lowers the potential by `24 · 2^{-j} · (-log c)`. -/
lemma Pot53_drop (hd : 1 ≤ d) (J : ℕ) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S)
    (h2 : B' ⊆ B) {j : ℕ} (hj : j < J) {c : ℝ} (hc : 0 < c)
    (hcut : steiner S' (z53 d j) ≤ ENNReal.ofReal c * steiner S (z53 d j) ∨
      steiner B' (z53 d j) ≤ ENNReal.ofReal c * steiner B (z53 d j)) :
    Pot53 J S' B' + 24 * (1 / 2 : ℝ) ^ j * (-Real.log c) ≤ Pot53 J S B := by
  have hz := z53_pos hd j
  have hterm : 24 * (1 / 2 : ℝ) ^ j * (psi S' (z53 d j) + psi B' (z53 d j)) +
      24 * (1 / 2 : ℝ) ^ j * (-Real.log c) ≤
      24 * (1 / 2 : ℝ) ^ j * (psi S (z53 d j) + psi B (z53 d j)) := by
    have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty hz
    have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty hz
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hcut with h | h
    · have := psi_cut hS.compact hS'.compact hS'.nonempty hz hc h; linarith
    · have := psi_cut hB.compact hB'.compact hB'.nonempty hz hc h; linarith
  unfold Pot53
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj),
    ← Finset.add_sum_erase (Finset.range J) (fun i => 24 * (1 / 2 : ℝ) ^ i *
      (psi S (z53 d i) + psi B (z53 d i))) (Finset.mem_range.mpr hj)]
  have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.range J).erase j) =>
    Pot53_term hd hS hB hS' hB' h1 h2 i)
  linarith

lemma psi_ball_z53 (hd : 1 ≤ d) (i : ℕ) :
    psi (unitBall d) (z53 d i) ≤ d * (Real.log (17 * d) + 5 * 2 ^ i * Real.log 2) := by
  have hz := z53_pos hd i
  have h := psi_le (le_refl (unitBall d)) hz
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha := aa_pos i
  have ha2 := aa_pos (i + 2)
  have ha1 := aa_le_one i
  have ha21 := aa_le_one (i + 2)
  have e : (1 + z53 d i) / z53 d i = 1 + 16 * d / (aa i * aa (i + 2)) := by
    unfold z53; field_simp; ring
  rw [e]
  have hle : 1 + 16 * d / (aa i * aa (i + 2)) ≤ 17 * d / (aa i * aa (i + 2)) := by
    have : 1 ≤ d / (aa i * aa (i + 2)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [mul_le_one₀ ha1 ha2.le ha21]
    have e2 : 17 * (d : ℝ) / (aa i * aa (i + 2)) = d / (aa i * aa (i + 2)) +
        16 * d / (aa i * aa (i + 2)) := by ring
    linarith
  refine (Real.log_le_log (by positivity) hle).trans (le_of_eq ?_)
  have hai : aa i * aa (i + 2) = (1 / 2 : ℝ) ^ (5 * 2 ^ i) := by
    unfold aa; rw [← pow_add]; congr 1; rw [pow_add]; ring
  rw [hai, Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv]
  push_cast; ring

lemma Pot53_init_le (hd : 1 ≤ d) (J : ℕ) :
    Pot53 J (unitBall d) (unitBall d) ≤ 96 * d * Real.log (17 * d) + 240 * d * Real.log 2 * J := by
  unfold Pot53
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl17 : 0 ≤ Real.log (17 * d) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ∑ i ∈ Finset.range J, 24 * (1 / 2 : ℝ) ^ i *
        (psi (unitBall d) (z53 d i) + psi (unitBall d) (z53 d i))
      ≤ ∑ i ∈ Finset.range J, (48 * d * Real.log (17 * d) * (1 / 2 : ℝ) ^ i +
          240 * d * Real.log 2) := by
        apply Finset.sum_le_sum; intro i _
        have h := psi_ball_z53 hd i
        have hp : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
        have e : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
        have : 24 * (1 / 2 : ℝ) ^ i * (psi (unitBall d) (z53 d i) + psi (unitBall d) (z53 d i)) ≤
            24 * (1 / 2 : ℝ) ^ i * (2 * (d * (Real.log (17 * d) + 5 * 2 ^ i * Real.log 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e2 : 24 * (1 / 2 : ℝ) ^ i * (2 * (d * (Real.log (17 * d) + 5 * 2 ^ i * Real.log 2))) =
            48 * d * Real.log (17 * d) * (1 / 2 : ℝ) ^ i +
              240 * d * Real.log 2 * ((1 / 2 : ℝ) ^ i * 2 ^ i) := by ring
        rw [e2, e, mul_one] at this; exact this
    _ = 48 * d * Real.log (17 * d) * ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i +
          240 * d * Real.log 2 * J := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ ≤ 48 * d * Real.log (17 * d) * 2 + 240 * d * Real.log 2 * J := by
        gcongr; exact sum_geom_half J
    _ = _ := by ring

/-! ### Algorithm 3 -/

def Small53 (T : ℕ) (S B : Set (Euc d)) (x : Euc d) : Prop :=
  max (width S x) (width B x) ≤ 1 / T

/-- Seller's unbalanced price `m^S + z`. -/
def sellerP (S : Set (Euc d)) (x : Euc d) : ℝ :=
  fracHigh S x (z53 d (idx53 (width S x))) (aa (idx53 (width S x))) + z53 d (idx53 (width S x))

/-- Buyer's unbalanced price `m^B - z`. -/
def buyerQ (B : Set (Euc d)) (x : Euc d) : ℝ :=
  fracLow B x (z53 d (idx53 (width B x))) (aa (idx53 (width B x))) - z53 d (idx53 (width B x))

def price53 (T : ℕ) (S B : Set (Euc d)) (x : Euc d) : ℝ × ℝ := by
  classical
  exact if Small53 T S B x then (projHigh S x, max (projHigh S x) (projLow B x))
    else if width B x ≤ width S x then (sellerP S x, max (sellerP S x) (projLow B x))
    else (min (buyerQ B x) (projHigh S x), buyerQ B x)

def upd53 (T : ℕ) (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (f : Bool × Bool) :
    Set (Euc d) × Set (Euc d) := by
  classical
  exact if Small53 T st.1 st.2 x then st
    else if width st.2 x ≤ width st.1 x then
      (if f.1 then cutLe st.1 x (sellerP st.1 x) else cutGe st.1 x (sellerP st.1 x), st.2)
    else (st.1, if f.2 then cutGe st.2 x (buyerQ st.2 x) else cutLe st.2 x (buyerQ st.2 x))

def pol53 (d T : ℕ) : Policy d (Set (Euc d) × Set (Euc d)) (Bool × Bool) where
  init := (unitBall d, unitBall d)
  act st x := price53 T st.1 st.2 x
  upd := upd53 T

lemma price53_bb (T : ℕ) (S B : Set (Euc d)) (x : Euc d) : (price53 T S B x).1 ≤ (price53 T S B x).2 := by
  unfold price53; split_ifs <;> simp

/-! ### Per-round losses -/

lemma small_loss53 (sv bv sl sh bl bh W : ℝ) (h1 : sl ≤ sv) (h2 : sv ≤ sh) (h3 : bl ≤ bv)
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

lemma seller_loss (sv bv p sl sh bl bh e : ℝ) (h1 : sl ≤ sv) (h3 : bl ≤ bv)
    (h4 : bv ≤ bh) (hp : p ≤ sh + e) :
    max (bv - sv) 0 - (if sv ≤ p ∧ max p bl ≤ bv then max p bl - p else 0) ≤
      (sh - sl) + (bh - bl) + e ∨ ¬ sv ≤ p := by
  by_cases hacc : sv ≤ p
  · left
    split_ifs with h
    · have hq : bl ≤ max p bl := le_max_right _ _
      have hq' : p ≤ max p bl := le_max_left _ _
      rcases le_total (bv - sv) 0 with h'' | h''
      · rw [max_eq_right h'']; linarith
      · rw [max_eq_left h'']; linarith
    · have hb : bv < p := by
        by_contra hc; push Not at hc
        exact h ⟨hacc, max_le hc h3⟩
      rcases le_total (bv - sv) 0 with h'' | h''
      · rw [max_eq_right h'']; linarith
      · rw [max_eq_left h'']; linarith
  · right; exact hacc

lemma buyer_loss (sv bv q sl sh bl bh e : ℝ) (h1 : sl ≤ sv) (h2 : sv ≤ sh)
    (h4 : bv ≤ bh) (hacc : q ≤ bv) (hq : bl - e ≤ q) :
    max (bv - sv) 0 - (if sv ≤ min q sh ∧ q ≤ bv then q - min q sh else 0) ≤
      (sh - sl) + (bh - bl) + e := by
  split_ifs with h
  · have hm : min q sh ≤ sh := min_le_right _ _
    have hm' : min q sh ≤ q := min_le_left _ _
    rcases le_total (bv - sv) 0 with h'' | h''
    · rw [max_eq_right h'']; linarith
    · rw [max_eq_left h'']; linarith
  · have hs : min q sh < sv := by
      by_contra hc; push Not at hc
      exact h ⟨hc, hacc⟩
    have hq2 : q < sv := by
      rcases min_choice q sh with hc | hc
      · rw [hc] at hs; exact hs
      · rw [hc] at hs; linarith
    rcases le_total (bv - sv) 0 with h'' | h''
    · rw [max_eq_right h'']; linarith
    · rw [max_eq_left h'']; linarith

lemma loss_le_two (sv bv p q : ℝ) (hpq : p ≤ q) (hs : |sv| ≤ 1) (hb : |bv| ≤ 1) :
    max (bv - sv) 0 - (if sv ≤ p ∧ q ≤ bv then q - p else 0) ≤ 2 := by
  have := abs_le.mp hs; have := abs_le.mp hb
  have : max (bv - sv) 0 ≤ 2 := max_le (by linarith) (by norm_num)
  split_ifs <;> linarith

lemma neg_log_ge (c : ℝ) (hc : 0 < c) : 1 - c ≤ -Real.log c := by
  have := Real.log_le_sub_one_of_pos hc; linarith

lemma neg_log_aa (i : ℕ) : (2 : ℝ) ^ i * Real.log 2 = -Real.log (aa i) := by
  unfold aa; rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring

lemma scale_facts (hd : 1 ≤ d) (i : ℕ) :
    z53 d i ≤ aa i ^ 2 / 16 ∧ aa i ≤ (1 / 2 : ℝ) ^ i ∧ 0 < aa i ∧ aa i ≤ 1 / 2 := by
  have ha := aa_pos i
  have ha2 := aa_pos (i + 2)
  have h2 : aa (i + 2) ≤ aa i := aa_anti (by omega)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, aa_le_half_pow i, ha, ?_⟩
  · unfold z53
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : aa i * aa (i + 2) ≤ aa i * aa i := mul_le_mul_of_nonneg_left h2 ha.le
    nlinarith
  · unfold aa
    calc (1 / 2 : ℝ) ^ (2 ^ i) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
      _ = 1 / 2 := by norm_num

/-- One round of Algorithm 3. -/
lemma round53 (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d) :
    let pq := price53 T S B x
    let st' := upd53 T (S, B) x (decide (⟪s, x⟫ ≤ pq.1), decide (pq.2 ≤ ⟪b, x⟫))
    Good st'.1 s ∧ Good st'.2 b ∧
    max (⟪b, x⟫ - ⟪s, x⟫) 0 - (if ⟪s, x⟫ ≤ pq.1 ∧ pq.2 ≤ ⟪b, x⟫ then pq.2 - pq.1 else 0) +
        Pot53 (Nat.log 2 (Nat.log 2 T) + 1) st'.1 st'.2 ≤
      Pot53 (Nat.log 2 (Nat.log 2 T) + 1) S B + 2 / T := by
  intro pq st'
  set J := Nat.log 2 (Nat.log 2 T) + 1
  set sv := ⟪s, x⟫
  set bv := ⟪b, x⟫
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  have hsv := inner_le_one_of_mem (hS.sub hS.mem) hx
  have hbv := inner_le_one_of_mem (hB.sub hB.mem) hx
  have hxn : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < 2 / T := by positivity
  have hP := Pot53_nonneg hd J hS hB
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  by_cases h0 : Small53 T S B x
  · have hpq : pq = (projHigh S x, max (projHigh S x) (projLow B x)) := by
      simp only [pq, price53, if_pos h0]
    have hst : st' = (S, B) := by simp only [st', upd53, if_pos h0]
    rw [hst]
    refine ⟨hS, hB, ?_⟩
    have hw := h0; unfold Small53 at hw; rw [max_le_iff] at hw; unfold width at hw
    have := small_loss53 sv bv _ _ _ _ (1 / T) hsl hsh hbl hbh hw.1 hw.2
    rw [hpq]; dsimp only
    have e : 2 * (1 / (T : ℝ)) = 2 / T := by ring
    linarith
  have hwmax : 1 / (T : ℝ) < max (width S x) (width B x) := lt_of_not_ge h0
  have hwS0 := hS.width_nonneg x
  have hwB0 := hB.width_nonneg x
  by_cases hw : width B x ≤ width S x
  · -- seller dominating
    rw [max_eq_left hw] at hwmax
    have hwpos : 0 < width S x := lt_trans (by positivity) hwmax
    have hw2 := hS.width_le_two hx
    have hx0 := ne_zero_of_width_pos hS hwpos
    obtain ⟨hi1, hi2⟩ := idx53_spec hwpos hw2
    have hiJ : idx53 (width S x) < J := idx53_lt hwpos hw2 hT hwmax
    set i := idx53 (width S x)
    obtain ⟨hz16, hahalf, ha0, ha1⟩ := scale_facts hd i
    have hz0 := z53_pos hd i
    set z := z53 d i
    set ε := aa i
    set m := fracHigh S x z ε
    set p := sellerP S x
    have hpdef : p = m + z := rfl
    have hmspec := fracHigh_spec hS.compact hS.convex hS.nonempty hx0 hz0 ha0.le (by linarith)
    have hmle := fracHigh_le hS hx0 hz0 ha0 (by linarith : ε ≤ 1)
    have hzx : z * ‖x‖ ≤ z := mul_le_of_le_one_right hz0.le hxn
    have hpq : pq = (p, max p (projLow B x)) := by simp only [pq, price53, if_neg h0, if_pos hw, p]
    have hst : st' = (if sv ≤ p then cutLe S x p else cutGe S x p, B) := by
      simp only [st', hpq, upd53, if_neg h0, if_pos hw, decide_eq_true_eq, p]
      rfl
    rw [hst, hpq]; dsimp only
    by_cases hacc : sv ≤ p
    · rw [if_pos hacc]
      have hGS := hS.cutLe x p hacc
      refine ⟨hGS, hB, ?_⟩
      have hcut := accept_seller hS.compact hS.convex hS.nonempty hx0 hxn hz0.le hwpos ha0.le hmspec
      have hc1 : 1 - ε + 4 * d * z / width S x ≤ 1 - 3 * ε / 4 := by
        have : 4 * d * z / width S x ≤ ε / 4 := by
          rw [div_le_iff₀ hwpos]
          have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have e : 4 * (d : ℝ) * z = ε * aa (i + 2) / 4 := by
            simp only [z, z53, ε]; field_simp; ring
          rw [e]; nlinarith
        linarith
      have hcut' : steiner (cutLe S x p) z ≤ ENNReal.ofReal (1 - 3 * ε / 4) * steiner S z := by
        refine hcut.trans ?_
        gcongr
      have hdrop := Pot53_drop hd J hS hB hGS hB (cutLe_subset _ _ _) le_rfl hiJ
        (c := 1 - 3 * ε / 4) (by linarith) (Or.inl hcut')
      have hlog := neg_log_ge (1 - 3 * ε / 4) (by linarith)
      have hloss := seller_loss sv bv p (projLow S x) (projHigh S x) (projLow B x) (projHigh B x)
        (2 * z) hsl hbl hbh (by rw [hpdef]; linarith)
      rcases hloss with hloss | hloss
      · unfold width at hw hi2
        have h18 : 18 * ε ^ 2 ≤ 24 * (1 / 2 : ℝ) ^ i * (-Real.log (1 - 3 * ε / 4)) := by
          have : 24 * ε * (3 * ε / 4) ≤ 24 * (1 / 2 : ℝ) ^ i * (3 * ε / 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have : 24 * (1 / 2 : ℝ) ^ i * (3 * ε / 4) ≤ 24 * (1 / 2 : ℝ) ^ i * (-Real.log (1 - 3 * ε / 4)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          nlinarith
        linarith
      · exact absurd hacc hloss
    · rw [if_neg hacc]
      have hGS := hS.cutGe x p (le_of_lt (not_le.mp hacc))
      refine ⟨hGS, hB, ?_⟩
      have hcut : steiner (cutGe S x p) z ≤ ENNReal.ofReal ε * steiner S z := by
        rw [hpdef, ← hmspec]; exact refuse_seller hxn hz0.le m
      have hdrop := Pot53_drop hd J hS hB hGS hB (cutGe_subset _ _ _) le_rfl hiJ ha0 (Or.inl hcut)
      rw [← neg_log_aa] at hdrop
      have e : 24 * (1 / 2 : ℝ) ^ i * (2 ^ i * Real.log 2) = 24 * Real.log 2 := by
        rw [← mul_assoc, mul_assoc 24, ← mul_pow]; norm_num
      rw [e] at hdrop
      have := loss_le_two sv bv p (max p (projLow B x)) (le_max_left _ _) hsv hbv
      linarith
  · -- buyer dominating
    push Not at hw
    rw [max_eq_right hw.le] at hwmax
    have hwpos : 0 < width B x := lt_trans (by positivity) hwmax
    have hw2 := hB.width_le_two hx
    have hx0 := ne_zero_of_width_pos hB hwpos
    obtain ⟨hi1, hi2⟩ := idx53_spec hwpos hw2
    have hiJ : idx53 (width B x) < J := idx53_lt hwpos hw2 hT hwmax
    set i := idx53 (width B x)
    obtain ⟨hz16, hahalf, ha0, ha1⟩ := scale_facts hd i
    have hz0 := z53_pos hd i
    set z := z53 d i
    set ε := aa i
    set m := fracLow B x z ε
    set q := buyerQ B x
    have hqdef : q = m - z := rfl
    have hmspec := fracLow_spec hB.compact hB.convex hB.nonempty hx0 hz0 ha0.le (by linarith)
    have hmle := le_fracLow hB hx0 hz0 ha0 (by linarith : ε ≤ 1)
    have hzx : z * ‖x‖ ≤ z := mul_le_of_le_one_right hz0.le hxn
    have hnw : ¬ width B x ≤ width S x := not_le.mpr hw
    have hpq : pq = (min q (projHigh S x), q) := by
      simp only [pq, price53, if_neg h0, if_neg hnw, q]
    have hst : st' = (S, if q ≤ bv then cutGe B x q else cutLe B x q) := by
      simp only [st', hpq, upd53, if_neg h0, if_neg hnw, decide_eq_true_eq, q]
      rfl
    rw [hst, hpq]; dsimp only
    by_cases hacc : q ≤ bv
    · rw [if_pos hacc]
      have hGB := hB.cutGe x q hacc
      refine ⟨hS, hGB, ?_⟩
      have hcut := accept_buyer hB.compact hB.convex hB.nonempty hx0 hxn hz0.le hwpos ha0.le hmspec
      have hc1 : 1 - ε + 4 * d * z / width B x ≤ 1 - 3 * ε / 4 := by
        have : 4 * d * z / width B x ≤ ε / 4 := by
          rw [div_le_iff₀ hwpos]
          have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have e : 4 * (d : ℝ) * z = ε * aa (i + 2) / 4 := by
            simp only [z, z53, ε]; field_simp; ring
          rw [e]; nlinarith
        linarith
      have hcut' : steiner (cutGe B x q) z ≤ ENNReal.ofReal (1 - 3 * ε / 4) * steiner B z := by
        refine hcut.trans ?_
        gcongr
      have hdrop := Pot53_drop hd J hS hB hS hGB le_rfl (cutGe_subset _ _ _) hiJ
        (c := 1 - 3 * ε / 4) (by linarith) (Or.inr hcut')
      have hlog := neg_log_ge (1 - 3 * ε / 4) (by linarith)
      have hloss := buyer_loss sv bv q (projLow S x) (projHigh S x) (projLow B x) (projHigh B x)
        (2 * z) hsl hsh hbh hacc (by rw [hqdef]; linarith)
      unfold width at hw hi2
      have h18 : 18 * ε ^ 2 ≤ 24 * (1 / 2 : ℝ) ^ i * (-Real.log (1 - 3 * ε / 4)) := by
        have : 24 * ε * (3 * ε / 4) ≤ 24 * (1 / 2 : ℝ) ^ i * (3 * ε / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have : 24 * (1 / 2 : ℝ) ^ i * (3 * ε / 4) ≤ 24 * (1 / 2 : ℝ) ^ i * (-Real.log (1 - 3 * ε / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      linarith
    · rw [if_neg hacc]
      have hGB := hB.cutLe x q (le_of_lt (not_le.mp hacc))
      refine ⟨hS, hGB, ?_⟩
      have hcut : steiner (cutLe B x q) z ≤ ENNReal.ofReal ε * steiner B z := by
        rw [hqdef, ← hmspec]; exact refuse_buyer hxn hz0.le m
      have hdrop := Pot53_drop hd J hS hB hS hGB le_rfl (cutLe_subset _ _ _) hiJ ha0 (Or.inr hcut)
      rw [← neg_log_aa] at hdrop
      have e : 24 * (1 / 2 : ℝ) ^ i * (2 ^ i * Real.log 2) = 24 * Real.log 2 := by
        rw [← mul_assoc, mul_assoc 24, ← mul_pow]; norm_num
      rw [e] at hdrop
      have := loss_le_two sv bv (min q (projHigh S x)) q (min_le_left _ _) hsv hbv
      linarith

lemma run53_good (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T) (I : Instance d) (t : ℕ) :
    Good ((pol53 d T).run twoBit I t).1 I.s ∧ Good ((pol53 d T).run twoBit I t).2 I.b := by
  induction t with
  | zero => exact ⟨good_ball I.s_mem, good_ball I.b_mem⟩
  | succ t ih =>
    rw [Policy.run_succ]
    have h := round53 hd hT ih.1 ih.2 (I.x_mem t)
    exact ⟨h.1, h.2.1⟩

lemma natlog_bound (T : ℕ) (hT : 3 ≤ T) :
    (Nat.log 2 (Nat.log 2 T) : ℝ) * Real.log 2 ≤ Real.log (Real.log T) + Real.log 2 := by
  set n := Nat.log 2 T
  have hn1 : 1 ≤ n := by
    have : 2 ^ 1 ≤ T := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2p : 0 < Real.log 2 := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hTr : (3 : ℝ) ≤ T := by exact_mod_cast hT
  -- L log 2 ≤ log n
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hp' : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast hp
    have := Real.log_le_log (by positivity) hp'
    rwa [Real.log_pow] at this
  -- n log 2 ≤ log T
  have h2 : (n : ℝ) * Real.log 2 ≤ Real.log T := by
    have hp : 2 ^ n ≤ T := Nat.pow_log_le_self 2 (by omega)
    have hp' : (2 : ℝ) ^ n ≤ T := by exact_mod_cast hp
    have := Real.log_le_log (by positivity) hp'
    rwa [Real.log_pow] at this
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have h3 : Real.log n ≤ Real.log (Real.log T) - Real.log (Real.log 2) := by
    rw [← Real.log_div hlogT.ne' hl2p.ne']
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hl2p]; exact h2
  have h4 : -Real.log (Real.log 2) ≤ Real.log 2 := by
    have : Real.log (1 / 2) ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) hl2.le
    rw [one_div, Real.log_inv] at this; linarith
  linarith

lemma loglog_nonneg (T : ℕ) (hT : 3 ≤ T) : 0 ≤ Real.log (Real.log T) := by
  apply Real.log_nonneg
  have hTr : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have : Real.exp 1 ≤ T := by have := Real.exp_one_lt_d9; linarith
  have := Real.log_le_log (Real.exp_pos 1) this
  rwa [Real.log_exp] at this

theorem thm53 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ, 3 ≤ T →
      ∃ A : DetAlgorithm d (Bool × Bool), ∀ I : Instance d,
        BudgetBalanced twoBit A I T ∧
          profitRegret twoBit A I T ≤
            C * ((d : ℝ) * Real.log (Real.log T) + (d : ℝ) * Real.log d) := by
  refine ⟨1100, by norm_num, fun d hd T hT => ⟨(pol53 d T).alg, fun I => ⟨?_, ?_⟩⟩⟩
  · intro t _
    rw [Policy.prices_eq]; exact price53_bb _ _ _ _
  have hd1 : 1 ≤ d := by omega
  have hT1 : 1 ≤ T := by omega
  set J := Nat.log 2 (Nat.log 2 T) + 1
  let st := fun t => (pol53 d T).run twoBit I t
  let Φ : ℕ → ℝ := fun t => Pot53 J (st t).1 (st t).2 + 2 * ((T : ℝ) - t) / T
  have hTr : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hΦT : 0 ≤ Φ T := by
    obtain ⟨hS, hB⟩ := run53_good hd1 hT1 I T
    simp only [Φ, sub_self, mul_zero, zero_div, add_zero]
    exact Pot53_nonneg hd1 J hS hB
  have hΦ0 : Φ 0 ≤ 1100 * ((d : ℝ) * Real.log (Real.log T) + (d : ℝ) * Real.log d) := by
    simp only [Φ, st, Policy.run_zero, pol53, Nat.cast_zero, sub_zero]
    have h1 := Pot53_init_le hd1 J
    have e2 : 2 * (T : ℝ) / T = 2 := by field_simp
    rw [e2]
    have hL := natlog_bound T hT
    have hll := loglog_nonneg T hT
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hld : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hdR
    have h17 : Real.log (17 * d) ≤ 6 * Real.log d := by
      rw [show 6 * Real.log d = Real.log ((d : ℝ) ^ 6) by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      have : (32 : ℝ) ≤ (d : ℝ) ^ 5 := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ (d : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hdR 5
      have : (d : ℝ) ^ 6 = d * d ^ 5 := by ring
      nlinarith
    have hJ : (J : ℝ) = (Nat.log 2 (Nat.log 2 T) : ℝ) + 1 := by simp only [J]; push_cast; ring
    rw [hJ] at h1
    have hdpos : (0 : ℝ) < d := by linarith
    have hA : 96 * (d : ℝ) * Real.log (17 * d) ≤ 576 * d * Real.log d := by nlinarith
    have hB : 240 * (d : ℝ) * Real.log 2 * ((Nat.log 2 (Nat.log 2 T) : ℝ) + 1) ≤
        240 * d * (Real.log (Real.log T) + Real.log 2) + 240 * d * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 240 * d by positivity)
      nlinarith
    have hC : (2 : ℝ) ≤ 2 * d * Real.log d := by nlinarith
    nlinarith
  rw [profitRegret_eq]
  refine (sum_le_of_potential T _ Φ (fun t _ => ?_) hΦT).trans hΦ0
  obtain ⟨hS, hB⟩ := run53_good hd1 hT1 I t
  have h := (round53 hd1 hT1 hS hB (I.x_mem t)).2.2
  have h2 : max (I.bv t - I.sv t) 0 - profit I t (prices twoBit (pol53 d T).alg I t) +
      Pot53 J (st (t + 1)).1 (st (t + 1)).2 ≤ Pot53 J (st t).1 (st t).2 + 2 / T := by
    simp only [Prod.mk.eta] at h
    simp only [st]; rw [Policy.run_succ, Policy.prices_eq, profit_eq]; exact h
  have e : 2 * ((T : ℝ) - t) / T - 2 * ((T : ℝ) - ((t + 1 : ℕ) : ℝ)) / T = 2 / T := by
    push_cast; field_simp; ring
  simp only [Φ]
  linarith

end

end CtxBilateralTrade.Work


open CtxBilateralTrade

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ, 3 ≤ T →
      ∃ A : DetAlgorithm d (Bool × Bool), ∀ I : Instance d,
        BudgetBalanced twoBit A I T ∧
          profitRegret twoBit A I T ≤
            C * ((d : ℝ) * Real.log (Real.log T) + (d : ℝ) * Real.log d) :=
  CtxBilateralTrade.Work.thm53
