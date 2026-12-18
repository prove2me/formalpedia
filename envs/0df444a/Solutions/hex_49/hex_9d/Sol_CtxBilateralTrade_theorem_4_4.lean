-- Prove2me | solution 1 for CtxBilateralTrade.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:54:26.008473+00:00
-- url     : https://prove2.me/submissions/150604ae-b244-4cbd-9bf4-898f4be3d851

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner
import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing
import Theorems.hex_48.hex_0b.Thm_CtxBilateralTrade_lemma_4_1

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

/-- Scale of Algorithm 1: `z_i = 2^{-i}/(8d)`. -/
def zA (d : ℕ) (i : ℤ) : ℝ := (2 : ℝ) ^ (-i) / (8 * d)

lemma zA_pos (hd : 1 ≤ d) (i : ℤ) : 0 < zA d i := by
  unfold zA; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) < 2 ^ (-i) := zpow_pos (by norm_num) _
  positivity

/-- Disjoint projections. -/
def Disj (S B : Set (Euc d)) (x : Euc d) : Prop :=
  projHigh S x < projLow B x ∨ projHigh B x < projLow S x

/-- The price of Algorithm 1 (posted to both agents). -/
def price42 (S B : Set (Euc d)) (x : Euc d) : ℝ := by
  classical
  exact if Disj S B x then projHigh S x
    else if width B x ≤ width S x then
      (if width S x = 0 then projHigh S x else balLow S x (zA d (idx (width S x))))
    else balHigh B x (zA d (idx (width B x)))

/-- Two-bit update of both regions. -/
def upd42 (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (f : Bool × Bool) :
    Set (Euc d) × Set (Euc d) :=
  (if f.1 then cutLe st.1 x (price42 st.1 st.2 x) else cutGe st.1 x (price42 st.1 st.2 x),
   if f.2 then cutGe st.2 x (price42 st.1 st.2 x) else cutLe st.2 x (price42 st.1 st.2 x))

/-- Algorithm 1 as a policy. -/
def pol42 (d : ℕ) : Policy d (Set (Euc d) × Set (Euc d)) (Bool × Bool) where
  init := (unitBall d, unitBall d)
  act st x := (price42 st.1 st.2 x, price42 st.1 st.2 x)
  upd := upd42

/-- The potential: `Σ_{n < J} 8 · 2^{-(n-1)} (ψ(S, z_{n-1}) + ψ(B, z_{n-1}))`. -/
def Pot42 (J : ℕ) (S B : Set (Euc d)) : ℝ :=
  ∑ n ∈ Finset.range J, 8 * (2 : ℝ) ^ (-((n : ℤ) - 1)) *
    (psi S (zA d ((n : ℤ) - 1)) + psi B (zA d ((n : ℤ) - 1)))

lemma Pot42_nonneg (hd : 1 ≤ d) (J : ℕ) {S B : Set (Euc d)} {s b : Euc d} (hS : Good S s)
    (hB : Good B b) : 0 ≤ Pot42 J S B := by
  unfold Pot42
  apply Finset.sum_nonneg
  intro n _
  have h1 := psi_nonneg hS.compact hS.nonempty (zA_pos hd ((n : ℤ) - 1))
  have h2 := psi_nonneg hB.compact hB.nonempty (zA_pos hd ((n : ℤ) - 1))
  have : (0 : ℝ) < 2 ^ (-((n : ℤ) - 1)) := zpow_pos (by norm_num) _
  positivity

/-- Every term of the potential is monotone; the drop dominates any single term. -/
lemma Pot42_drop (hd : 1 ≤ d) (J : ℕ) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S) (h2 : B' ⊆ B)
    (n0 : ℕ) (hn0 : n0 < J) :
    0 ≤ Pot42 J S B - Pot42 J S' B' ∧
    8 * (2 : ℝ) ^ (-((n0 : ℤ) - 1)) * (psi S (zA d ((n0 : ℤ) - 1)) - psi S' (zA d ((n0 : ℤ) - 1)))
      ≤ Pot42 J S B - Pot42 J S' B' ∧
    8 * (2 : ℝ) ^ (-((n0 : ℤ) - 1)) * (psi B (zA d ((n0 : ℤ) - 1)) - psi B' (zA d ((n0 : ℤ) - 1)))
      ≤ Pot42 J S B - Pot42 J S' B' := by
  unfold Pot42
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n : ℕ, 0 ≤ 8 * (2 : ℝ) ^ (-((n : ℤ) - 1)) *
      (psi S (zA d ((n : ℤ) - 1)) + psi B (zA d ((n : ℤ) - 1))) -
      8 * (2 : ℝ) ^ (-((n : ℤ) - 1)) *
      (psi S' (zA d ((n : ℤ) - 1)) + psi B' (zA d ((n : ℤ) - 1))) := by
    intro n
    have hz := zA_pos hd ((n : ℤ) - 1)
    have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty hz
    have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty hz
    have : (0 : ℝ) < 2 ^ (-((n : ℤ) - 1)) := zpow_pos (by norm_num) _
    rw [← mul_sub]
    apply mul_nonneg (by positivity); linarith
  refine ⟨Finset.sum_nonneg (fun n _ => hterm n), ?_, ?_⟩
  · refine le_trans ?_ (Finset.single_le_sum (fun n _ => hterm n) (Finset.mem_range.mpr hn0))
    have hz := zA_pos hd ((n0 : ℤ) - 1)
    have e2 := psi_mono h2 hB'.compact hB.compact hB'.nonempty hz
    have : (0 : ℝ) < 2 ^ (-((n0 : ℤ) - 1)) := zpow_pos (by norm_num) _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  · refine le_trans ?_ (Finset.single_le_sum (fun n _ => hterm n) (Finset.mem_range.mpr hn0))
    have hz := zA_pos hd ((n0 : ℤ) - 1)
    have e1 := psi_mono h1 hS'.compact hS.compact hS'.nonempty hz
    have : (0 : ℝ) < 2 ^ (-((n0 : ℤ) - 1)) := zpow_pos (by norm_num) _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

/-- Lemma 4.1 in potential form. -/
lemma bal_decrease {K K' : Set (Euc d)} {u u' x : Euc d} (hK : Good K u) (hK' : Good K' u')
    (hx : x ∈ unitBall d) (hw : 0 < width K x) (p : ℝ)
    (hbal : volume {v | v ∈ K + zA d (idx (width K x)) • unitBall d ∧ ⟪v, x⟫ ≤ p} =
        ENNReal.ofReal (1 / 2) * steiner K (zA d (idx (width K x))) ∨
      volume {v | v ∈ K + zA d (idx (width K x)) • unitBall d ∧ p ≤ ⟪v, x⟫} =
        ENNReal.ofReal (1 / 2) * steiner K (zA d (idx (width K x))))
    (hK'eq : K' = cutLe K x p ∨ K' = cutGe K x p) :
    psi K' (zA d (idx (width K x))) ≤ psi K (zA d (idx (width K x))) + Real.log (3 / 4) := by
  have hx0 := ne_zero_of_width_pos hK hw
  have hd : 1 ≤ d := d_pos_of_ne_zero' hx0
  have hz := zA_pos hd (idx (width K x))
  obtain ⟨hle, hgt⟩ := idx_spec hw
  have L := CtxBilateralTrade.lemma_4_1 K hK.compact hK.convex hK.nonempty x hx0 hx
    (idx (width K x)) hle hgt (zA d (idx (width K x))) rfl p
  have key : steiner K' (zA d (idx (width K x))) ≤
      ENNReal.ofReal (3 / 4) * steiner K (zA d (idx (width K x))) := by
    rcases hbal with h | h
    · rcases hK'eq with rfl | rfl
      · exact (L.1 h).1
      · exact (L.1 h).2
    · rcases hK'eq with rfl | rfl
      · exact (L.2 h).1
      · exact (L.2 h).2
  exact psi_cut hK.compact hK'.compact hK'.nonempty hz (by norm_num) key

lemma two_zpow_le_half_pow (i : ℤ) (T : ℕ) (h : (T : ℤ) + 1 ≤ i) :
    2 * (2 : ℝ) ^ (-i) ≤ (1 / 2 : ℝ) ^ T := by
  have h1 : (2 : ℝ) ^ (-i) ≤ (2 : ℝ) ^ (-((T : ℤ) + 1)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : 2 * (2 : ℝ) ^ (-((T : ℤ) + 1)) = (1 / 2 : ℝ) ^ T := by
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_neg, zpow_one]
    rw [one_div_pow]; field_simp
  linarith

lemma loss_le_max (sv bv p : ℝ) :
    max (bv - sv) 0 - (if sv ≤ p ∧ p ≤ bv then bv - sv else 0) ≤ max (bv - sv) 0 := by
  split_ifs with h
  · have : 0 ≤ bv - sv := by linarith [h.1, h.2]
    linarith
  · linarith

lemma loss_le_zero_of_trade (sv bv p : ℝ) (h : sv ≤ p ∧ p ≤ bv) :
    max (bv - sv) 0 - (if sv ≤ p ∧ p ≤ bv then bv - sv else 0) ≤ 0 := by
  rw [if_pos h, max_eq_left (by linarith [h.1, h.2])]; linarith

lemma neg_log_three_quarters : 1 / 4 ≤ -Real.log (3 / 4) := by
  have := log_four_thirds
  have e : Real.log (4 / 3) = -Real.log (3 / 4) := by rw [← Real.log_inv]; norm_num
  linarith

/-- The balanced-step drop: with `i ≥ -1`, `i ≤ T`, the potential drops by at least `2 · 2^{-i}`. -/
lemma drop_balanced (hd : 1 ≤ d) (J T : ℕ) (hJ : T + 2 ≤ J) {i : ℤ} (hi1 : -1 ≤ i)
    (hiT : i ≤ T) {S B S' B' : Set (Euc d)} {s b : Euc d}
    (hS : Good S s) (hB : Good B b) (hS' : Good S' s) (hB' : Good B' b) (h1 : S' ⊆ S) (h2 : B' ⊆ B)
    (hdec : psi S' (zA d i) ≤ psi S (zA d i) + Real.log (3 / 4) ∨
      psi B' (zA d i) ≤ psi B (zA d i) + Real.log (3 / 4)) :
    2 * (2 : ℝ) ^ (-i) ≤ Pot42 J S B - Pot42 J S' B' := by
  set n0 := (i + 1).toNat with hn0
  have hn0i : ((n0 : ℕ) : ℤ) - 1 = i := by rw [hn0, Int.toNat_of_nonneg (by omega)]; ring
  have hn0J : n0 < J := by
    have : ((n0 : ℕ) : ℤ) ≤ T + 1 := by omega
    omega
  obtain ⟨-, hdS, hdB⟩ := Pot42_drop hd J hS hB hS' hB' h1 h2 n0 hn0J
  rw [hn0i] at hdS hdB
  have hpos : (0 : ℝ) < 2 ^ (-i) := zpow_pos (by norm_num) _
  have hl := neg_log_three_quarters
  rcases hdec with h | h
  · have : 8 * (2 : ℝ) ^ (-i) * (1 / 4) ≤ 8 * (2 : ℝ) ^ (-i) * (psi S (zA d i) - psi S' (zA d i)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have : 8 * (2 : ℝ) ^ (-i) * (1 / 4) ≤ 8 * (2 : ℝ) ^ (-i) * (psi B (zA d i) - psi B' (zA d i)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- One round of Algorithm 1 (two-bit feedback). -/
lemma round42 (hd : 1 ≤ d) (J T : ℕ) (hJ : T + 2 ≤ J) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d) :
    let p := price42 S B x
    let st' := upd42 (S, B) x (decide (⟪s, x⟫ ≤ p), decide (p ≤ ⟪b, x⟫))
    Good st'.1 s ∧ Good st'.2 b ∧
    max (⟪b, x⟫ - ⟪s, x⟫) 0 - (if ⟪s, x⟫ ≤ p ∧ p ≤ ⟪b, x⟫ then ⟪b, x⟫ - ⟪s, x⟫ else 0) ≤
      Pot42 J S B - Pot42 J st'.1 st'.2 + (1 / 2 : ℝ) ^ T := by
  intro p st'
  set S' : Set (Euc d) := if ⟪s, x⟫ ≤ p then cutLe S x p else cutGe S x p with hS'def
  set B' : Set (Euc d) := if p ≤ ⟪b, x⟫ then cutGe B x p else cutLe B x p with hB'def
  have hst' : st' = (S', B') := by
    simp only [st', upd42, decide_eq_true_eq, S', B', p]
  rw [hst']
  have hGS' : Good S' s := by
    by_cases h : ⟪s, x⟫ ≤ p
    · rw [hS'def, if_pos h]; exact hS.cutLe x p h
    · rw [hS'def, if_neg h]; exact hS.cutGe x p (le_of_lt (not_le.mp h))
  have hGB' : Good B' b := by
    by_cases h : p ≤ ⟪b, x⟫
    · rw [hB'def, if_pos h]; exact hB.cutGe x p h
    · rw [hB'def, if_neg h]; exact hB.cutLe x p (le_of_lt (not_le.mp h))
  have hS'sub : S' ⊆ S := by
    rw [hS'def]; split_ifs; exacts [cutLe_subset _ _ _, cutGe_subset _ _ _]
  have hB'sub : B' ⊆ B := by
    rw [hB'def]; split_ifs; exacts [cutGe_subset _ _ _, cutLe_subset _ _ _]
  refine ⟨hGS', hGB', ?_⟩
  have hdrop0 := (Pot42_drop hd J hS hB hGS' hGB' hS'sub hB'sub 0 (by omega)).1
  have hT0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T := by positivity
  set sv := ⟪s, x⟫
  set bv := ⟪b, x⟫
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  have hmax := loss_le_max sv bv p
  by_cases hD : Disj S B x
  · have hpv : p = projHigh S x := by simp only [p, price42, if_pos hD]
    rcases hD with h | h
    · have := loss_le_zero_of_trade sv bv p ⟨by rw [hpv]; exact hsh, by rw [hpv]; linarith⟩
      linarith
    · have : max (bv - sv) 0 = 0 := max_eq_right (by linarith)
      linarith
  · have hD' : projLow B x ≤ projHigh S x ∧ projLow S x ≤ projHigh B x := by
      unfold Disj at hD; push Not at hD; exact hD
    have hwS := hS.width_nonneg x
    have hwB := hB.width_nonneg x
    have hsum : bv - sv ≤ width S x + width B x := by unfold width; linarith
    by_cases hw : width B x ≤ width S x
    · by_cases h0 : width S x = 0
      · have : max (bv - sv) 0 = 0 := max_eq_right (by linarith)
        linarith
      · have hwpos : 0 < width S x := lt_of_le_of_ne hwS (Ne.symm h0)
        have hpv : p = balLow S x (zA d (idx (width S x))) := by
          simp only [p, price42, if_neg hD, if_pos hw, if_neg h0]
        obtain ⟨hle, -⟩ := idx_spec hwpos
        have hloss : max (bv - sv) 0 ≤ 2 * (2 : ℝ) ^ (-idx (width S x)) := by
          apply max_le _ (by positivity); linarith
        by_cases hiT : (T : ℤ) + 1 ≤ idx (width S x)
        · have := two_zpow_le_half_pow _ T hiT; linarith
        · have hx0 := ne_zero_of_width_pos hS hwpos
          have hbs := balLow_spec hS.compact hS.convex hS.nonempty hx0
            (zA_pos hd (idx (width S x)))
          rw [← hpv] at hbs
          have hcase : S' = cutLe S x p ∨ S' = cutGe S x p := by
            rw [hS'def]; split_ifs
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hdec := bal_decrease hS hGS' hx hwpos p (Or.inl hbs) hcase
          have := drop_balanced hd J T hJ (idx_ge_neg_one hwpos (hS.width_le_two hx)) (by omega)
            hS hB hGS' hGB' hS'sub hB'sub (Or.inl hdec)
          linarith
    · have hwpos : 0 < width B x := by linarith
      have hpv : p = balHigh B x (zA d (idx (width B x))) := by
        simp only [p, price42, if_neg hD, if_neg hw]
      obtain ⟨hle, -⟩ := idx_spec hwpos
      have hloss : max (bv - sv) 0 ≤ 2 * (2 : ℝ) ^ (-idx (width B x)) := by
        apply max_le _ (by positivity); linarith
      by_cases hiT : (T : ℤ) + 1 ≤ idx (width B x)
      · have := two_zpow_le_half_pow _ T hiT; linarith
      · have hx0 := ne_zero_of_width_pos hB hwpos
        have hbs := balHigh_spec hB.compact hB.convex hB.nonempty hx0
          (zA_pos hd (idx (width B x)))
        rw [← hpv] at hbs
        have hcase : B' = cutLe B x p ∨ B' = cutGe B x p := by
          rw [hB'def]; split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hdec := bal_decrease hB hGB' hx hwpos p (Or.inr hbs) hcase
        have := drop_balanced hd J T hJ (idx_ge_neg_one hwpos (hB.width_le_two hx)) (by omega)
          hS hB hGS' hGB' hS'sub hB'sub (Or.inr hdec)
        linarith

lemma zpow_neg_sub_one (n : ℕ) : (2 : ℝ) ^ (-((n : ℤ) - 1)) = 2 * (1 / 2 : ℝ) ^ n := by
  rw [neg_sub, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, one_div_pow]; field_simp

lemma psi_ball_le (hd : 1 ≤ d) (n : ℕ) :
    psi (unitBall d) (zA d ((n : ℤ) - 1)) ≤ d * (Real.log (8 * d) + n * Real.log 2) := by
  have hz := zA_pos hd ((n : ℤ) - 1)
  have h := psi_le (le_refl (unitBall d)) hz
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hzv : zA d ((n : ℤ) - 1) = (1 / 2 : ℝ) ^ n / (4 * d) := by
    unfold zA; rw [zpow_neg_sub_one]; field_simp; ring
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hq : (1 + zA d ((n : ℤ) - 1)) / zA d ((n : ℤ) - 1) = 1 + 4 * d * 2 ^ n := by
    rw [hzv, one_div_pow]; field_simp; ring
  rw [hq, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have : (1 : ℝ) ≤ 4 * d * 2 ^ n := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  push_cast; nlinarith

lemma Pot42_init_le (hd : 1 ≤ d) (J : ℕ) :
    Pot42 J (unitBall d) (unitBall d) ≤ 64 * d * Real.log (16 * d) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl8 : 0 ≤ Real.log (8 * d) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold Pot42
  calc ∑ n ∈ Finset.range J, 8 * (2 : ℝ) ^ (-((n : ℤ) - 1)) *
        (psi (unitBall d) (zA d ((n : ℤ) - 1)) + psi (unitBall d) (zA d ((n : ℤ) - 1)))
      ≤ ∑ n ∈ Finset.range J, (32 * d * Real.log (8 * d) * (1 / 2 : ℝ) ^ n +
          32 * d * Real.log 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [zpow_neg_sub_one]
        have h := psi_ball_le hd n
        have hp : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        have : 8 * (2 * (1 / 2 : ℝ) ^ n) * (psi (unitBall d) (zA d ((n : ℤ) - 1)) +
            psi (unitBall d) (zA d ((n : ℤ) - 1))) ≤
            8 * (2 * (1 / 2 : ℝ) ^ n) * (2 * (d * (Real.log (8 * d) + n * Real.log 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 32 * d * Real.log (8 * d) * ∑ n ∈ Finset.range J, (1 / 2 : ℝ) ^ n +
          32 * d * Real.log 2 * ∑ n ∈ Finset.range J, (n : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 32 * d * Real.log (8 * d) * 2 + 32 * d * Real.log 2 * 2 := by
        gcongr
        · exact sum_geom_half J
        · exact sum_j_geom_half J
    _ = 64 * d * Real.log (16 * d) := by
        have e : Real.log (16 * d) = Real.log 2 + Real.log (8 * d) := by
          rw [show (16 : ℝ) * d = 2 * (8 * d) by ring]
          exact Real.log_mul (by norm_num) (by positivity)
        rw [e]; ring

lemma log16_le (hd : 2 ≤ d) : Real.log (16 * d) ≤ 5 * Real.log d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e : 5 * Real.log d = Real.log ((d : ℝ) ^ 5) := by rw [Real.log_pow]; norm_num
  rw [e]
  apply Real.log_le_log (by positivity)
  have : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hdR 4
  nlinarith [pow_pos (show (0 : ℝ) < d by linarith) 4]

lemma one_le_dlogd (hd : 2 ≤ d) : 1 ≤ 2 * (d * Real.log d) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hdR
  have := Real.log_two_gt_d9
  nlinarith

lemma upd42_good {S B : Set (Euc d)} {s b x : Euc d} (hS : Good S s) (hB : Good B b) :
    Good (upd42 (S, B) x (decide (⟪s, x⟫ ≤ price42 S B x), decide (price42 S B x ≤ ⟪b, x⟫))).1 s ∧
    Good (upd42 (S, B) x (decide (⟪s, x⟫ ≤ price42 S B x), decide (price42 S B x ≤ ⟪b, x⟫))).2 b := by
  unfold upd42
  dsimp only
  constructor
  · by_cases h : ⟪s, x⟫ ≤ price42 S B x
    · simp only [h, decide_true, if_true]; exact hS.cutLe _ _ h
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      exact hS.cutGe _ _ (le_of_lt (not_le.mp h))
  · by_cases h : price42 S B x ≤ ⟪b, x⟫
    · simp only [h, decide_true, if_true]; exact hB.cutGe _ _ h
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      exact hB.cutLe _ _ (le_of_lt (not_le.mp h))

/-- The run of Algorithm 1 keeps both regions good. -/
lemma run42_good (I : Instance d) (t : ℕ) :
    Good ((pol42 d).run twoBit I t).1 I.s ∧ Good ((pol42 d).run twoBit I t).2 I.b := by
  induction t with
  | zero => exact ⟨good_ball I.s_mem, good_ball I.b_mem⟩
  | succ t ih =>
    rw [Policy.run_succ]
    exact upd42_good ih.1 ih.2

lemma step42 (hd1 : 1 ≤ d) (J T : ℕ) (hJ : T + 2 ≤ J) (I : Instance d) (t : ℕ) :
    max (I.bv t - I.sv t) 0 - gft I t (prices twoBit (pol42 d).alg I t) ≤
      Pot42 J ((pol42 d).run twoBit I t).1 ((pol42 d).run twoBit I t).2 -
      Pot42 J ((pol42 d).run twoBit I (t + 1)).1 ((pol42 d).run twoBit I (t + 1)).2 +
      (1 / 2 : ℝ) ^ T := by
  obtain ⟨hS, hB⟩ := run42_good I t
  have hr := (round42 hd1 J T hJ hS hB (I.x_mem t)).2.2
  rw [Policy.run_succ, Policy.prices_eq, gft_eq]
  exact hr

theorem thm42 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ,
      ∃ A : DetAlgorithm d (Bool × Bool), ∀ I : Instance d,
        BudgetBalanced twoBit A I T ∧
          gftRegret twoBit A I T ≤ C * (d : ℝ) * Real.log d := by
  refine ⟨400, by norm_num, fun d hd T => ⟨(pol42 d).alg, fun I => ⟨?_, ?_⟩⟩⟩
  · intro t _
    rw [Policy.prices_eq]
    exact le_rfl
  · have hd1 : 1 ≤ d := by omega
    set J := T + 2
    let st := fun t => (pol42 d).run twoBit I t
    let Φ : ℕ → ℝ := fun t => Pot42 J (st t).1 (st t).2 + (1 / 2 : ℝ) ^ T * ((T : ℝ) - t)
    rw [gftRegret_eq]
    have hsum := sum_le_of_potential T
      (fun t => max (I.bv t - I.sv t) 0 - gft I t (prices twoBit (pol42 d).alg I t)) Φ
      (by
        intro t _
        have h := step42 hd1 J T le_rfl I t
        simp only [Φ, st]
        push_cast
        linarith)
      (by
        obtain ⟨hS, hB⟩ := run42_good I T
        simp only [Φ, sub_self, mul_zero, add_zero]
        exact Pot42_nonneg hd1 J hS hB)
    refine hsum.trans ?_
    simp only [Φ, st, Policy.run_zero, pol42, Nat.cast_zero, sub_zero]
    have h1 := Pot42_init_le hd1 J
    have h2 : (1 / 2 : ℝ) ^ T * T ≤ 1 := by rw [mul_comm]; exact nat_mul_half_pow_le_one T
    have h3 := log16_le hd
    have h4 := one_le_dlogd hd
    have hdR : (0 : ℝ) ≤ d := by positivity
    have : 64 * (d : ℝ) * Real.log (16 * d) ≤ 64 * d * (5 * Real.log d) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith

end

end CtxBilateralTrade.Work


open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace CtxBilateralTrade.Work

noncomputable section

variable {d : ℕ}

/-- The balanced seller price lies below the top of the Steiner set. -/
lemma balLow_le {K : Set (Euc d)} {u x : Euc d} (hK : Good K u) (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) :
    balLow K x z ≤ projHigh K x + z * ‖x‖ := by
  by_contra hlt
  push Not at hlt
  have hspec := balLow_spec hK.compact hK.convex hK.nonempty hx hz
  have hall : {v | v ∈ K + z • unitBall d ∧ ⟪v, x⟫ ≤ balLow K x z} = K + z • unitBall d := by
    ext v; constructor
    · exact fun h => h.1
    · intro hv; exact ⟨hv, ((steinerSet_level hK.compact x hz.le hv).2).trans hlt.le⟩
  rw [hall] at hspec
  change steiner K z = _ at hspec
  have hpos : 0 < steiner K z :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hz d)).ne'
      unitBall_vol_pos.ne') (steiner_ge hK.nonempty hz)
  have hfin := steiner_ne_top' hK.compact z
  have : steiner K z * 1 = steiner K z * ENNReal.ofReal (1 / 2) := by rw [mul_one, mul_comm]; exact hspec
  have h1 := (ENNReal.mul_right_inj hpos.ne' hfin).mp this
  have h2 : ENNReal.ofReal (1 / 2) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  rw [← h1] at h2; exact lt_irrefl _ h2

lemma balHigh_ge {K : Set (Euc d)} {u x : Euc d} (hK : Good K u) (hx : x ≠ 0) {z : ℝ} (hz : 0 < z) :
    projLow K x - z * ‖x‖ ≤ balHigh K x z := by
  by_contra hlt
  push Not at hlt
  have hspec := balHigh_spec hK.compact hK.convex hK.nonempty hx hz
  have hall : {v | v ∈ K + z • unitBall d ∧ balHigh K x z ≤ ⟪v, x⟫} = K + z • unitBall d := by
    ext v; constructor
    · exact fun h => h.1
    · intro hv; exact ⟨hv, hlt.le.trans ((steinerSet_level hK.compact x hz.le hv).1)⟩
  rw [hall] at hspec
  change steiner K z = _ at hspec
  have hpos : 0 < steiner K z :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hz d)).ne'
      unitBall_vol_pos.ne') (steiner_ge hK.nonempty hz)
  have hfin := steiner_ne_top' hK.compact z
  have : steiner K z * 1 = steiner K z * ENNReal.ofReal (1 / 2) := by rw [mul_one, mul_comm]; exact hspec
  have h1 := (ENNReal.mul_right_inj hpos.ne' hfin).mp this
  have h2 : ENNReal.ofReal (1 / 2) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  rw [← h1] at h2; exact lt_irrefl _ h2

lemma zA_le (hd : 1 ≤ d) (i : ℤ) : zA d i ≤ (2 : ℝ) ^ (-i) := by
  unfold zA
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ (-i) := zpow_pos (by norm_num) _
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Prices of the one-bit algorithm (Theorem 4.4): balanced price to the dominating agent, safe
price to the other. -/
def price44 (S B : Set (Euc d)) (x : Euc d) : ℝ × ℝ := by
  classical
  exact if Disj S B x then (projHigh S x, projHigh S x)
    else if width B x ≤ width S x then
      (if width S x = 0 then (projHigh S x, projHigh S x)
        else (balLow S x (zA d (idx (width S x))), projLow B x))
    else (projHigh S x, balHigh B x (zA d (idx (width B x))))

/-- One-bit update: only the dominating region is cut, and only when the feedback is unambiguous. -/
def upd44 (st : Set (Euc d) × Set (Euc d)) (x : Euc d) (f : Bool) : Set (Euc d) × Set (Euc d) := by
  classical
  exact if Disj st.1 st.2 x then st
    else if width st.2 x ≤ width st.1 x then
      (if width st.1 x = 0 then st
        else (if f then cutLe st.1 x (price44 st.1 st.2 x).1 else cutGe st.1 x (price44 st.1 st.2 x).1,
          st.2))
    else (st.1, if f then cutGe st.2 x (price44 st.1 st.2 x).2 else cutLe st.2 x (price44 st.1 st.2 x).2)

def pol44 (d : ℕ) : Policy d (Set (Euc d) × Set (Euc d)) Bool where
  init := (unitBall d, unitBall d)
  act st x := price44 st.1 st.2 x
  upd := upd44

lemma gftloss_le (sv bv p q W : ℝ) (h1 : bv - sv ≤ W) (h2 : sv - bv ≤ W) (hW : 0 ≤ W) :
    max (bv - sv) 0 - (if sv ≤ p ∧ q ≤ bv then bv - sv else 0) ≤ W := by
  split_ifs
  · rcases le_total (bv - sv) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · have := max_le h1 hW; linarith

lemma np_le (sv bv p q W : ℝ) (h : p - q ≤ W) (hW : 0 ≤ W) :
    max 0 (-(if sv ≤ p ∧ q ≤ bv then q - p else 0)) ≤ W := by
  split_ifs
  · exact max_le hW (by linarith)
  · simp [hW]

/-- One round of the one-bit algorithm. -/
lemma round44 (hd : 1 ≤ d) (J T : ℕ) (hJ : T + 2 ≤ J) {S B : Set (Euc d)} {s b x : Euc d}
    (hS : Good S s) (hB : Good B b) (hx : x ∈ unitBall d) :
    let pq := price44 S B x
    let st' := upd44 (S, B) x (decide (⟪s, x⟫ ≤ pq.1 ∧ pq.2 ≤ ⟪b, x⟫))
    Good st'.1 s ∧ Good st'.2 b ∧
    max (⟪b, x⟫ - ⟪s, x⟫) 0 -
        (if ⟪s, x⟫ ≤ pq.1 ∧ pq.2 ≤ ⟪b, x⟫ then ⟪b, x⟫ - ⟪s, x⟫ else 0) ≤
      2 * (Pot42 J S B - Pot42 J st'.1 st'.2) + 2 * (1 / 2 : ℝ) ^ T ∧
    max 0 (-(if ⟪s, x⟫ ≤ pq.1 ∧ pq.2 ≤ ⟪b, x⟫ then pq.2 - pq.1 else 0)) ≤
      2 * (Pot42 J S B - Pot42 J st'.1 st'.2) + 2 * (1 / 2 : ℝ) ^ T := by
  intro pq st'
  set sv := ⟪s, x⟫
  set bv := ⟪b, x⟫
  have hsl := hS.projLow_le x
  have hsh := hS.le_projHigh x
  have hbl := hB.projLow_le x
  have hbh := hB.le_projHigh x
  have hT0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T := by positivity
  have hdropSB := (Pot42_drop hd J hS hB hS hB le_rfl le_rfl 0 (by omega)).1
  by_cases hD : Disj S B x
  · have hpq : pq = (projHigh S x, projHigh S x) := by simp only [pq, price44, if_pos hD]
    have hst : st' = (S, B) := by simp only [st', upd44, if_pos hD]
    rw [hst]
    refine ⟨hS, hB, ?_, ?_⟩
    · rw [hpq]; dsimp only
      rcases hD with h | h
      · have := loss_le_zero_of_trade sv bv (projHigh S x) ⟨hsh, by linarith⟩
        linarith
      · have hm : max (bv - sv) 0 = 0 := max_eq_right (by linarith)
        have := loss_le_max sv bv (projHigh S x)
        linarith
    · rw [hpq]; dsimp only; simp only [sub_self, ite_self, neg_zero, max_self]; linarith
  · have hD' : projLow B x ≤ projHigh S x ∧ projLow S x ≤ projHigh B x := by
      unfold Disj at hD; push Not at hD; exact hD
    have hwS := hS.width_nonneg x
    have hwB := hB.width_nonneg x
    have hsum1 : bv - sv ≤ width S x + width B x := by unfold width; linarith
    have hsum2 : sv - bv ≤ width S x + width B x := by unfold width; linarith
    have hsum3 : projHigh S x - projLow B x ≤ width S x + width B x := by unfold width; linarith
    by_cases hw : width B x ≤ width S x
    · by_cases h0 : width S x = 0
      · have hpq : pq = (projHigh S x, projHigh S x) := by
          simp only [pq, price44, if_neg hD, if_pos hw, if_pos h0]
        have hst : st' = (S, B) := by simp only [st', upd44, if_neg hD, if_pos hw, if_pos h0]
        rw [hst]
        refine ⟨hS, hB, ?_, ?_⟩
        · have hm : max (bv - sv) 0 = 0 := max_eq_right (by linarith)
          have := loss_le_max sv bv pq.1
          rw [hpq] at this ⊢; dsimp only at this ⊢; linarith
        · rw [hpq]; dsimp only; simp only [sub_self, ite_self, neg_zero, max_self]; linarith
      · have hwpos : 0 < width S x := lt_of_le_of_ne hwS (Ne.symm h0)
        have hx0 := ne_zero_of_width_pos hS hwpos
        set i := idx (width S x) with hi
        set p := balLow S x (zA d i) with hp
        have hpq : pq = (p, projLow B x) := by
          simp only [pq, price44, if_neg hD, if_pos hw, if_neg h0, hp, hi]
        have hf : decide (sv ≤ pq.1 ∧ pq.2 ≤ bv) = decide (sv ≤ p) := by
          rw [hpq]; dsimp only; simp only [show projLow B x ≤ bv from hbl, and_true]
        set S' : Set (Euc d) := if sv ≤ p then cutLe S x p else cutGe S x p with hS'def
        have hst : st' = (S', B) := by
          show upd44 (S, B) x (decide (sv ≤ pq.1 ∧ pq.2 ≤ bv)) = (S', B)
          rw [hf]
          have hp1 : (price44 S B x).1 = p := by rw [show price44 S B x = pq from rfl, hpq]
          simp only [upd44, if_neg hD, if_pos hw, if_neg h0, hp1, decide_eq_true_eq]
          rfl
        have hGS' : Good S' s := by
          by_cases h : sv ≤ p
          · rw [hS'def, if_pos h]; exact hS.cutLe x p h
          · rw [hS'def, if_neg h]; exact hS.cutGe x p (le_of_lt (not_le.mp h))
        have hS'sub : S' ⊆ S := by
          rw [hS'def]; split_ifs; exacts [cutLe_subset _ _ _, cutGe_subset _ _ _]
        rw [hst]
        refine ⟨hGS', hB, ?_⟩
        obtain ⟨hle, -⟩ := idx_spec hwpos
        have hpup := balLow_le hS hx0 (zA_pos hd i)
        have hzle := zA_le hd i
        have hxn : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
        have hzx : zA d i * ‖x‖ ≤ zA d i :=
          mul_le_of_le_one_right (zA_pos hd i).le hxn
        have hp2 : (0 : ℝ) < 2 ^ (-i) := zpow_pos (by norm_num) _
        have hW : 0 ≤ 3 * (2 : ℝ) ^ (-i) := by positivity
        have hdrop : 4 * (2 : ℝ) ^ (-i) ≤ 2 * (Pot42 J S B - Pot42 J S' B) + 2 * (1 / 2 : ℝ) ^ T := by
          by_cases hiT : (T : ℤ) + 1 ≤ i
          · have := two_zpow_le_half_pow _ T hiT
            have := (Pot42_drop hd J hS hB hGS' hB hS'sub le_rfl 0 (by omega)).1
            linarith
          · have hbs := balLow_spec hS.compact hS.convex hS.nonempty hx0 (zA_pos hd i)
            have hcase : S' = cutLe S x p ∨ S' = cutGe S x p := by
              rw [hS'def]; split_ifs
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hdec := bal_decrease hS hGS' hx hwpos p (Or.inl hbs) hcase
            have := drop_balanced hd J T hJ (idx_ge_neg_one hwpos (hS.width_le_two hx)) (by omega)
              hS hB hGS' hB hS'sub le_rfl (Or.inl hdec)
            linarith
        constructor
        · have := gftloss_le sv bv pq.1 pq.2 (3 * (2 : ℝ) ^ (-i)) (by linarith) (by linarith) hW
          linarith
        · have := np_le sv bv pq.1 pq.2 (3 * (2 : ℝ) ^ (-i)) (by rw [hpq]; dsimp only; linarith) hW
          linarith
    · have hwpos : 0 < width B x := by linarith
      have hx0 := ne_zero_of_width_pos hB hwpos
      set i := idx (width B x) with hi
      set q := balHigh B x (zA d i) with hq
      have hpq : pq = (projHigh S x, q) := by
        simp only [pq, price44, if_neg hD, if_neg hw, hq, hi]
      have hf : decide (sv ≤ pq.1 ∧ pq.2 ≤ bv) = decide (q ≤ bv) := by
        rw [hpq]; dsimp only; simp only [show sv ≤ projHigh S x from hsh, true_and]
      set B' : Set (Euc d) := if q ≤ bv then cutGe B x q else cutLe B x q with hB'def
      have hst : st' = (S, B') := by
        show upd44 (S, B) x (decide (sv ≤ pq.1 ∧ pq.2 ≤ bv)) = (S, B')
        rw [hf]
        have hq2 : (price44 S B x).2 = q := by rw [show price44 S B x = pq from rfl, hpq]
        simp only [upd44, if_neg hD, if_neg hw, hq2, decide_eq_true_eq]
        rfl
      have hGB' : Good B' b := by
        by_cases h : q ≤ bv
        · rw [hB'def, if_pos h]; exact hB.cutGe x q h
        · rw [hB'def, if_neg h]; exact hB.cutLe x q (le_of_lt (not_le.mp h))
      have hB'sub : B' ⊆ B := by
        rw [hB'def]; split_ifs; exacts [cutGe_subset _ _ _, cutLe_subset _ _ _]
      rw [hst]
      refine ⟨hS, hGB', ?_⟩
      obtain ⟨hle, -⟩ := idx_spec hwpos
      have hqlo := balHigh_ge hB hx0 (zA_pos hd i)
      have hzle := zA_le hd i
      have hxn : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
      have hzx : zA d i * ‖x‖ ≤ zA d i :=
        mul_le_of_le_one_right (zA_pos hd i).le hxn
      have hp2 : (0 : ℝ) < 2 ^ (-i) := zpow_pos (by norm_num) _
      have hW : 0 ≤ 3 * (2 : ℝ) ^ (-i) := by positivity
      have hdrop : 4 * (2 : ℝ) ^ (-i) ≤ 2 * (Pot42 J S B - Pot42 J S B') + 2 * (1 / 2 : ℝ) ^ T := by
        by_cases hiT : (T : ℤ) + 1 ≤ i
        · have := two_zpow_le_half_pow _ T hiT
          have := (Pot42_drop hd J hS hB hS hGB' le_rfl hB'sub 0 (by omega)).1
          linarith
        · have hbs := balHigh_spec hB.compact hB.convex hB.nonempty hx0 (zA_pos hd i)
          have hcase : B' = cutLe B x q ∨ B' = cutGe B x q := by
            rw [hB'def]; split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          have hdec := bal_decrease hB hGB' hx hwpos q (Or.inr hbs) hcase
          have := drop_balanced hd J T hJ (idx_ge_neg_one hwpos (hB.width_le_two hx)) (by omega)
            hS hB hS hGB' le_rfl hB'sub (Or.inr hdec)
          linarith
      constructor
      · have := gftloss_le sv bv pq.1 pq.2 (3 * (2 : ℝ) ^ (-i)) (by linarith) (by linarith) hW
        linarith
      · have := np_le sv bv pq.1 pq.2 (3 * (2 : ℝ) ^ (-i)) (by rw [hpq]; dsimp only; linarith) hW
        linarith

lemma run44_good (hd : 1 ≤ d) (I : Instance d) (t : ℕ) :
    Good ((pol44 d).run oneBit I t).1 I.s ∧ Good ((pol44 d).run oneBit I t).2 I.b := by
  induction t with
  | zero => exact ⟨good_ball I.s_mem, good_ball I.b_mem⟩
  | succ t ih =>
    rw [Policy.run_succ]
    have h := round44 hd (t + 2) t le_rfl ih.1 ih.2 (I.x_mem t)
    exact ⟨h.1, h.2.1⟩

lemma step44 (hd : 1 ≤ d) (J T : ℕ) (hJ : T + 2 ≤ J) (I : Instance d) (t : ℕ) :
    (max (I.bv t - I.sv t) 0 - gft I t (prices oneBit (pol44 d).alg I t) ≤
      2 * (Pot42 J ((pol44 d).run oneBit I t).1 ((pol44 d).run oneBit I t).2 -
      Pot42 J ((pol44 d).run oneBit I (t + 1)).1 ((pol44 d).run oneBit I (t + 1)).2) +
      2 * (1 / 2 : ℝ) ^ T) ∧
    (max 0 (-(profit I t (prices oneBit (pol44 d).alg I t))) ≤
      2 * (Pot42 J ((pol44 d).run oneBit I t).1 ((pol44 d).run oneBit I t).2 -
      Pot42 J ((pol44 d).run oneBit I (t + 1)).1 ((pol44 d).run oneBit I (t + 1)).2) +
      2 * (1 / 2 : ℝ) ^ T) := by
  obtain ⟨hS, hB⟩ := run44_good hd I t
  have hr := (round44 hd J T hJ hS hB (I.x_mem t)).2.2
  rw [Policy.run_succ, Policy.prices_eq, gft_eq, profit_eq]
  exact hr

theorem thm44 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ,
      ∃ A : DetAlgorithm d Bool, ∀ I : Instance d,
        gftRegret oneBit A I T ≤ C * (d : ℝ) * Real.log d ∧
          negativeProfit oneBit A I T ≤ C * (d : ℝ) * Real.log d := by
  refine ⟨700, by norm_num, fun d hd T => ⟨(pol44 d).alg, fun I => ?_⟩⟩
  have hd1 : 1 ≤ d := by omega
  set J := T + 2
  let st := fun t => (pol44 d).run oneBit I t
  let Φ : ℕ → ℝ := fun t =>
    2 * Pot42 J (st t).1 (st t).2 + 2 * (1 / 2 : ℝ) ^ T * ((T : ℝ) - t)
  have hΦT : 0 ≤ Φ T := by
    obtain ⟨hS, hB⟩ := run44_good hd1 I T
    simp only [Φ, sub_self, mul_zero, add_zero]
    have := Pot42_nonneg hd1 J hS hB
    linarith
  have hΦ0 : Φ 0 ≤ 700 * (d : ℝ) * Real.log d := by
    simp only [Φ, st, Policy.run_zero, pol44, Nat.cast_zero, sub_zero]
    have h1 := Pot42_init_le hd1 J
    have h2 : (1 / 2 : ℝ) ^ T * T ≤ 1 := by rw [mul_comm]; exact nat_mul_half_pow_le_one T
    have h3 := log16_le hd
    have h4 := one_le_dlogd hd
    have hdR : (0 : ℝ) ≤ d := by positivity
    have : 64 * (d : ℝ) * Real.log (16 * d) ≤ 64 * d * (5 * Real.log d) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  constructor
  · rw [gftRegret_eq]
    refine (sum_le_of_potential T _ Φ (fun t _ => ?_) hΦT).trans hΦ0
    have h := (step44 hd1 J T le_rfl I t).1
    simp only [Φ, st]
    push_cast
    linarith
  · unfold negativeProfit
    refine (sum_le_of_potential T _ Φ (fun t _ => ?_) hΦT).trans hΦ0
    have h := (step44 hd1 J T le_rfl I t).2
    simp only [Φ, st]
    push_cast
    linarith

end

end CtxBilateralTrade.Work


open CtxBilateralTrade

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ,
      ∃ A : DetAlgorithm d Bool, ∀ I : Instance d,
        gftRegret oneBit A I T ≤ C * (d : ℝ) * Real.log d ∧
          negativeProfit oneBit A I T ≤ C * (d : ℝ) * Real.log d :=
  CtxBilateralTrade.Work.thm44
