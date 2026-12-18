-- Prove2me | solution 1 for CtxBilateralTrade.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:56:04.027405+00:00
-- url     : https://prove2.me/submissions/d7c9e274-618b-4db4-b8ab-19a2f36c324d

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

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


open scoped RealInnerProductSpace Pointwise
open CtxBilateralTrade

theorem solution {d : ℕ} (S B : Set (Euc d)) (hSc : IsCompact S) (hScv : Convex ℝ S)
    (hSne : S.Nonempty) (hBc : IsCompact B) (hBcv : Convex ℝ B) (hBne : B.Nonempty)
    (x : Euc d) (hx0 : x ≠ 0) (hx1 : x ∈ unitBall d)
    (hnotweakS : ¬ (width B x ≤ width S x ∧
      (projLow S x + projHigh S x) / 2 ≤ projLow B x))
    (hnotweakB : ¬ (width S x ≤ width B x ∧
      projHigh S x ≤ (projLow B x + projHigh B x) / 2))
    (s b : Euc d) (hs : s ∈ S) (hb : b ∈ B) (p : ℝ)
    (hsacc : ⟪s, x⟫ ≤ p) (hbacc : p ≤ ⟪b, x⟫) :
    (∀ z : ℝ, 0 ≤ z → z ≤ width S x / 4 →
      steiner {v | v ∈ S ∧ ⟪v, x⟫ ≤ p} z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner S z) ∨
    (∀ z : ℝ, 0 ≤ z → z ≤ width B x / 4 →
      steiner {v | v ∈ B ∧ p ≤ ⟪v, x⟫} z ≤ ENNReal.ofReal (1 - (1 / 6 : ℝ) ^ d) * steiner B z) :=
  CtxBilateralTrade.Work.lemma_4_7' hSc hScv hSne hBc hBcv hBne x hx0 hx1 hnotweakS hnotweakB p
