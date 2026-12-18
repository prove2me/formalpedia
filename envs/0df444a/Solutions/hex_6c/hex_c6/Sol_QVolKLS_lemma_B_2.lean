-- Prove2me | solution 1 for QVolKLS.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:10:56.359701+00:00
-- url     : https://prove2.me/submissions/f091f6b7-cbb2-4228-adc8-ea9a43056db6

import Definitions.hex_a0.hex_de.Def_QVolKLS_logAffineZ

set_option autoImplicit false

open QVolKLS
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace LemmaB2

variable {D : ℕ}

/-- The lattice cell `z_k + Q_Λ` of the lattice point `z_k = h k`. -/
def cell (D : ℕ) (h : ℝ) (k : Fin D → ℤ) : Set (Euc D) :=
  (fun e => latticePt h k + e) '' cellQ D h

lemma latticePt_apply (h : ℝ) (k : Fin D → ℤ) (i : Fin D) : latticePt h k i = h * k i := rfl

lemma mem_cell_iff (h : ℝ) (k : Fin D → ℤ) (y : Euc D) :
    y ∈ cell D h k ↔ ∀ i, -(h / 2) ≤ y i - h * k i ∧ y i - h * k i < h / 2 := by
  constructor
  · rintro ⟨e, he, rfl⟩ i
    have := he i
    simp only [PiLp.add_apply, latticePt_apply]
    constructor <;> linarith [this.1, this.2]
  · intro hy
    refine ⟨y - latticePt h k, ?_, add_sub_cancel _ _⟩
    intro i
    simp only [PiLp.sub_apply, latticePt_apply]
    exact hy i

/-- The index of the cell containing `y`. -/
noncomputable def kOf (h : ℝ) (y : Euc D) : Fin D → ℤ := fun i => ⌊y i / h + 1 / 2⌋

lemma mem_cell_kOf {h : ℝ} (hh : 0 < h) (y : Euc D) : y ∈ cell D h (kOf h y) := by
  rw [mem_cell_iff]
  intro i
  have h1 := Int.floor_le (y i / h + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i / h + 1 / 2)
  simp only [kOf]
  set n : ℤ := ⌊y i / h + 1 / 2⌋
  have e1 : h * (n : ℝ) ≤ h * (y i / h + 1 / 2) := mul_le_mul_of_nonneg_left h1 hh.le
  have e2 : h * (y i / h + 1 / 2) < h * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left h2 hh
  have e3 : h * (y i / h + 1 / 2) = y i + h / 2 := by field_simp
  constructor <;> nlinarith

lemma eq_kOf_of_mem {h : ℝ} (hh : 0 < h) {k : Fin D → ℤ} {y : Euc D} (hy : y ∈ cell D h k) :
    k = kOf h y := by
  rw [mem_cell_iff] at hy
  funext i
  obtain ⟨h1, h2⟩ := hy i
  simp only [kOf]
  symm
  rw [Int.floor_eq_iff]
  constructor
  · rw [show y i / h + 1 / 2 = (y i + h / 2) / h by field_simp, le_div_iff₀ hh]
    linarith
  · rw [show y i / h + 1 / 2 = (y i + h / 2) / h by field_simp, div_lt_iff₀ hh]
    linarith

lemma norm_sub_le_of_mem_cell {h : ℝ} (hh : 0 < h) {k : Fin D → ℤ} {y : Euc D}
    (hy : y ∈ cell D h k) : ‖y - latticePt h k‖ ≤ h * Real.sqrt D / 2 := by
  rw [mem_cell_iff] at hy
  rw [EuclideanSpace.norm_eq]
  have hbound : ∑ i, ‖(y - latticePt h k) i‖ ^ 2 ≤ (D : ℝ) * (h / 2) ^ 2 := by
    calc ∑ i, ‖(y - latticePt h k) i‖ ^ 2 ≤ ∑ _i : Fin D, (h / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨h1, h2⟩ := hy i
          simp only [PiLp.sub_apply, latticePt_apply, Real.norm_eq_abs, sq_abs]
          nlinarith
      _ = (D : ℝ) * (h / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖(y - latticePt h k) i‖ ^ 2) ≤ Real.sqrt ((D : ℝ) * (h / 2) ^ 2) :=
        Real.sqrt_le_sqrt hbound
    _ = h * Real.sqrt D / 2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq (by linarith)]; ring

lemma cell_eq_setOf (h : ℝ) (k : Fin D → ℤ) :
    cell D h k = {y : Euc D | ∀ i, -(h / 2) ≤ y i - h * k i ∧ y i - h * k i < h / 2} := by
  ext y; exact mem_cell_iff h k y

lemma measurableSet_cell (h : ℝ) (k : Fin D → ℤ) : MeasurableSet (cell D h k) := by
  rw [cell_eq_setOf]
  have hc : ∀ i : Fin D, Continuous fun y : Euc D => y i - h * k i := fun i =>
    ((EuclideanSpace.proj i : Euc D →L[ℝ] ℝ).continuous).sub continuous_const
  have : {y : Euc D | ∀ i, -(h / 2) ≤ y i - h * k i ∧ y i - h * k i < h / 2} =
      ⋂ i, ({y : Euc D | -(h / 2) ≤ y i - h * k i} ∩ {y : Euc D | y i - h * k i < h / 2}) := by
    ext y; simp [Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  exact (isClosed_le continuous_const (hc i)).measurableSet.inter
    (isOpen_lt (hc i) continuous_const).measurableSet

lemma volume_cell {h : ℝ} (hh : 0 < h) (k : Fin D → ℤ) :
    volume (cell D h k) = ENNReal.ofReal (h ^ D) := by
  have hpre : cell D h k = (WithLp.ofLp : Euc D → (Fin D → ℝ)) ⁻¹'
      (Set.univ.pi fun i => Set.Ico (h * k i - h / 2) (h * k i + h / 2)) := by
    ext y
    rw [mem_cell_iff]
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    constructor
    · intro hy i
      obtain ⟨h1, h2⟩ := hy i
      exact ⟨by linarith, by linarith⟩
    · intro hy i
      obtain ⟨h1, h2⟩ := hy i
      exact ⟨by linarith, by linarith⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin D)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [add_sub_sub_cancel, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show h / 2 + h / 2 = h by ring, ENNReal.ofReal_pow hh.le]

lemma cell_disjoint {h : ℝ} (hh : 0 < h) {k k' : Fin D → ℤ} (hkk : k ≠ k') :
    Disjoint (cell D h k) (cell D h k') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  exact hkk ((eq_kOf_of_mem hh hy).trans (eq_kOf_of_mem hh hy').symm)

lemma abs_apply_le_norm (x : Euc D) (i : Fin D) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

/-- Finitely many lattice points lie in a bounded set. -/
lemma finite_lattice {h : ℝ} (hh : 0 < h) {K : Set (Euc D)} {xc : Euc D} {R0 : ℝ}
    (hK : K ⊆ Metric.closedBall xc R0) :
    {k : Fin D → ℤ | latticePt h k ∈ K}.Finite := by
  refine (Fintype.piFinset fun i : Fin D =>
    Finset.Icc (⌈(xc i - R0) / h⌉) (⌊(xc i + R0) / h⌋)).finite_toSet.subset ?_
  intro k hk
  have hk' : ‖latticePt h k - xc‖ ≤ R0 := by
    have := hK hk
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi := (abs_apply_le_norm (latticePt h k - xc) i).trans hk'
  simp only [PiLp.sub_apply, latticePt_apply] at hi
  rw [abs_le] at hi
  constructor
  · rw [Int.ceil_le, div_le_iff₀ hh]; linarith
  · rw [Int.le_floor, le_div_iff₀ hh]; linarith


/-- The homothety `x ↦ x_c + s (x − x_c)`. -/
def hom (xc : Euc D) (s : ℝ) (x : Euc D) : Euc D := xc + s • (x - xc)

lemma continuous_hom (xc : Euc D) (s : ℝ) : Continuous (hom xc s) := by
  unfold hom; fun_prop

lemma hom_injective (xc : Euc D) {s : ℝ} (hs : s ≠ 0) : Function.Injective (hom xc s) := by
  intro x x' hxx
  simp only [hom, add_right_inj] at hxx
  have := smul_right_injective (Euc D) hs hxx
  simpa using this

lemma closedBall_subset {K : Set (Euc D)} {xc : Euc D} {r0 : ℝ} (hK : IsConvexBody K)
    (hball : Metric.ball xc r0 ⊆ K) (hr0 : 0 < r0) : Metric.closedBall xc r0 ⊆ K := by
  rw [← closure_ball xc hr0.ne']
  exact closure_minimal hball hK.1.isClosed

/-- A point within `ϱ` of the inner homothetic copy `x_c + (1 - t)(K - x_c)`, `t = ϱ/r₀`, lies in `K`. -/
lemma mem_of_near_inner {K : Set (Euc D)} {xc : Euc D} {r0 ϱ : ℝ} (hconv : Convex ℝ K)
    (hcb : Metric.closedBall xc r0 ⊆ K) (hr0 : 0 < r0) (hϱ : 0 < ϱ) (ht1 : ϱ / r0 ≤ 1)
    {x w : Euc D} (hx : x ∈ K) (hw : ‖w - hom xc (1 - ϱ / r0) x‖ ≤ ϱ) : w ∈ K := by
  set t := ϱ / r0 with ht_def
  have ht0 : 0 < t := div_pos hϱ hr0
  set c := xc + t⁻¹ • (w - hom xc (1 - t) x) with hc_def
  have hc : c ∈ K := by
    apply hcb
    rw [Metric.mem_closedBall, dist_eq_norm, hc_def, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
    calc t⁻¹ * ‖w - hom xc (1 - t) x‖ ≤ t⁻¹ * ϱ := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = r0 := by rw [ht_def]; field_simp
  have htc : t • c = t • xc + (w - hom xc (1 - t) x) := by
    rw [hc_def, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  have hw_eq : w = (1 - t) • x + t • c := by
    rw [htc]; simp only [hom]; module
  rw [hw_eq]
  exact hconv hx hc (by linarith) ht0.le (by ring)

/-- A point within `ϱ` of `K` lies in the outer homothetic copy `x_c + (1 + t)(K - x_c)`. -/
lemma mem_outer_of_near {K : Set (Euc D)} {xc : Euc D} {r0 ϱ : ℝ} (hconv : Convex ℝ K)
    (hcb : Metric.closedBall xc r0 ⊆ K) (hr0 : 0 < r0) (hϱ : 0 < ϱ)
    {x w : Euc D} (hx : x ∈ K) (hw : ‖w - x‖ ≤ ϱ) : w ∈ hom xc (1 + ϱ / r0) '' K := by
  set t := ϱ / r0 with ht_def
  have ht0 : 0 < t := div_pos hϱ hr0
  set c := xc + t⁻¹ • (w - x) with hc_def
  have hc : c ∈ K := by
    apply hcb
    rw [Metric.mem_closedBall, dist_eq_norm, hc_def, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
    calc t⁻¹ * ‖w - x‖ ≤ t⁻¹ * ϱ := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = r0 := by rw [ht_def]; field_simp
  have h1t : (0:ℝ) < 1 + t := by linarith
  refine ⟨xc + (1 + t)⁻¹ • (w - xc), ?_, ?_⟩
  · have htc : t • c = t • xc + (w - x) := by
      rw [hc_def, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have heq : xc + (1 + t)⁻¹ • (w - xc) = (1 + t)⁻¹ • x + (1 + t)⁻¹ • (t • c) := by
      rw [htc]
      have : (1 + t)⁻¹ • xc + (1 + t)⁻¹ • (t • xc) = xc := by
        rw [smul_smul, ← add_smul]
        have hsc : (1 + t)⁻¹ + (1 + t)⁻¹ * t = 1 := by field_simp
        rw [hsc, one_smul]
      calc xc + (1 + t)⁻¹ • (w - xc)
          = ((1 + t)⁻¹ • xc + (1 + t)⁻¹ • (t • xc)) + (1 + t)⁻¹ • (w - xc) := by rw [this]
        _ = (1 + t)⁻¹ • x + (1 + t)⁻¹ • (t • xc + (w - x)) := by module
    rw [heq, smul_smul]
    refine hconv hx hc (by positivity) (by positivity) ?_
    field_simp
  · simp only [hom, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel

/-- Change of variables for a homothety: `∫_{x_c + s(K - x_c)} g = s^D ∫_K g ∘ hom`. -/
lemma setIntegral_hom_image {s : ℝ} (hs : 0 < s) (xc : Euc D) {K : Set (Euc D)}
    (hK : MeasurableSet K) (hKs : MeasurableSet (hom xc s '' K)) (g : Euc D → ℝ) :
    ∫ y in hom xc s '' K, g y = s ^ D * ∫ x in K, g (hom xc s x) := by
  rw [← integral_indicator hKs, ← integral_indicator hK]
  set F := (hom xc s '' K).indicator g with hF
  have h1 : ∫ y, F y = ∫ y, F (xc + y) := (integral_add_left_eq_self F xc).symm
  have h2 : ∫ y, F (xc + y) = s ^ D * ∫ y, F (xc + s • y) := by
    have := Measure.integral_comp_smul (volume : Measure (Euc D)) (fun y => F (xc + y)) s
    rw [finrank_euclideanSpace_fin] at this
    rw [this, smul_eq_mul, abs_inv, abs_of_pos (pow_pos hs D), ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hs D).ne', one_mul]
  have h3 : ∫ y, F (xc + s • y) = ∫ x, F (xc + s • (x - xc)) :=
    (integral_sub_right_eq_self (fun y => F (xc + s • y)) xc).symm
  have h4 : ∀ x, F (xc + s • (x - xc)) = K.indicator (fun x => g (hom xc s x)) x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hF,
        Set.indicator_of_mem (show xc + s • (x - xc) ∈ hom xc s '' K from ⟨x, hx, rfl⟩)]; rfl
    · rw [Set.indicator_of_notMem hx, hF, Set.indicator_of_notMem]
      rintro ⟨x', hx', hxx'⟩
      exact hx ((hom_injective xc hs.ne' hxx') ▸ hx')
  rw [h1, h2, h3]
  simp_rw [h4]

lemma abs_inner_hom_sub_le {xc b x : Euc D} {s β R0 : ℝ} (hb : ‖b‖ ≤ β)
    (hx : ‖x - xc‖ ≤ R0) : |⟪b, hom xc s x⟫ - ⟪b, x⟫| ≤ |s - 1| * (β * R0) := by
  have heq : ⟪b, hom xc s x⟫ - ⟪b, x⟫ = (s - 1) * ⟪b, x - xc⟫ := by
    simp only [hom, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  rw [heq, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |⟪b, x - xc⟫| ≤ ‖b‖ * ‖x - xc‖ := abs_real_inner_le_norm b (x - xc)
    _ ≤ β * R0 := mul_le_mul hb hx (norm_nonneg _) ((norm_nonneg b).trans hb)


/-- The log-affine weight `e^{-⟨b,y⟩}`. -/
noncomputable def g (b y : Euc D) : ℝ := Real.exp (-⟪b, y⟫)

lemma g_pos (b y : Euc D) : 0 < g b y := Real.exp_pos _

lemma continuous_g (b : Euc D) : Continuous (g b) := by
  unfold g; fun_prop

/-- Lattice sums over a bounded set are finite sums over `Ω = {k : h k ∈ K}`. -/
lemma latSum_eq_sum {h : ℝ} {K : Set (Euc D)} (Ω : Finset (Fin D → ℤ))
    (hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K) (f : Euc D → ℝ) :
    latSum K h f = ∑ k ∈ Ω, f (latticePt h k) := by
  unfold latSum
  have h1 := tsum_subtype ({k : Fin D → ℤ | latticePt h k ∈ K}) (fun k => f (latticePt h k))
  refine h1.trans ?_
  rw [tsum_eq_sum (s := Ω)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Set.indicator_of_mem (show k ∈ {k : Fin D → ℤ | latticePt h k ∈ K} from (hΩ k).1 hk)]
  · intro k hk
    rw [Set.indicator_of_notMem (show k ∉ {k : Fin D → ℤ | latticePt h k ∈ K} from
      fun hk' => hk ((hΩ k).2 hk'))]

/-- The extended lattice density `f_Λ(y) = e^{-⟨b,z⟩}` on the cell `z + Q_Λ`, `z ∈ K ∩ Λ`. -/
noncomputable def pLat (h : ℝ) (Ω : Finset (Fin D → ℤ)) (b : Euc D) (y : Euc D) : ℝ :=
  ∑ k ∈ Ω, (cell D h k).indicator (fun _ => g b (latticePt h k)) y

lemma pLat_eq {h : ℝ} (hh : 0 < h) (Ω : Finset (Fin D → ℤ)) (b y : Euc D) :
    pLat h Ω b y = if kOf h y ∈ Ω then g b (latticePt h (kOf h y)) else 0 := by
  unfold pLat
  split_ifs with hmem
  · rw [Finset.sum_eq_single_of_mem (kOf h y) hmem]
    · rw [Set.indicator_of_mem (mem_cell_kOf hh y)]
    · intro k _ hne
      rw [Set.indicator_of_notMem]
      exact fun hy => hne (eq_kOf_of_mem hh hy)
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Set.indicator_of_notMem]
    intro hy
    exact hmem ((eq_kOf_of_mem hh hy) ▸ hk)

lemma pLat_nonneg {h : ℝ} (Ω : Finset (Fin D → ℤ)) (b y : Euc D) : 0 ≤ pLat h Ω b y := by
  unfold pLat
  refine Finset.sum_nonneg fun k _ => ?_
  exact Set.indicator_nonneg (fun _ _ => (g_pos b _).le) y

lemma integrable_cell_indicator {h : ℝ} (hh : 0 < h) (k : Fin D → ℤ) (c : ℝ) :
    Integrable ((cell D h k).indicator (fun _ : Euc D => c)) := by
  rw [integrable_indicator_iff (measurableSet_cell h k)]
  exact integrableOn_const (by rw [volume_cell hh k]; exact ENNReal.ofReal_ne_top)

lemma integrable_pLat {h : ℝ} (hh : 0 < h) (Ω : Finset (Fin D → ℤ)) (b : Euc D) :
    Integrable (pLat h Ω b) := by
  unfold pLat
  exact integrable_finsetSum _ fun k _ => integrable_cell_indicator hh k _

lemma integral_pLat {h : ℝ} (hh : 0 < h) {K : Set (Euc D)} (Ω : Finset (Fin D → ℤ))
    (hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K) (b : Euc D) :
    ∫ y, pLat h Ω b y = latticeZ K h b := by
  unfold pLat latticeZ
  rw [integral_finsetSum _ fun k _ => integrable_cell_indicator hh k _]
  rw [latSum_eq_sum Ω hΩ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (measurableSet_cell h k), Measure.real, volume_cell hh k,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rfl


lemma abs_exp_sub_one_le {a c : ℝ} (ha : |a| ≤ c) : |Real.exp a - 1| ≤ Real.exp c - 1 := by
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg (by linarith [Real.one_le_exp h0])]
    have : a ≤ c := (le_abs_self a).trans ha
    linarith [Real.exp_le_exp.2 this]
  · rw [abs_of_neg (by have := Real.exp_lt_exp.2 h0; rw [Real.exp_zero] at this; linarith :
      Real.exp a - 1 < 0)]
    have h1 : -a ≤ c := (neg_le_abs a).trans ha
    have h2 := Real.add_one_le_exp a
    have h3 := Real.add_one_le_exp (-a)
    have h4 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (-a) ≤ Real.exp c := Real.exp_le_exp.2 h1
    nlinarith [Real.exp_pos a, Real.exp_pos (-a)]

/-- Pointwise comparison of the lattice density with the continuous density (proof of (70)). -/
lemma pointwise_bound {h : ℝ} (hh : 0 < h) {K : Set (Euc D)} {xc : Euc D} {r0 ϱ β : ℝ}
    (hconv : Convex ℝ K) (hcb : Metric.closedBall xc r0 ⊆ K) (hr0 : 0 < r0) (hϱ : 0 < ϱ)
    (ht1 : ϱ / r0 ≤ 1) (hcellϱ : h * Real.sqrt D / 2 ≤ ϱ)
    (Ω : Finset (Fin D → ℤ)) (hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K)
    {b : Euc D} (hb : ‖b‖ ≤ β) (y : Euc D) :
    |pLat h Ω b y - K.indicator (g b) y| ≤
      (Real.exp (β * ϱ) - 1) * (hom xc (1 + ϱ / r0) '' K).indicator (g b) y +
      Real.exp (β * ϱ) * ((hom xc (1 + ϱ / r0) '' K) \ K).indicator (g b) y +
      (K \ hom xc (1 - ϱ / r0) '' K).indicator (g b) y := by
  set Kp := hom xc (1 + ϱ / r0) '' K with hKp
  set Km := hom xc (1 - ϱ / r0) '' K with hKm
  have hv : 0 ≤ β * ϱ := mul_nonneg ((norm_nonneg b).trans hb) hϱ.le
  have hev : 1 ≤ Real.exp (β * ϱ) := Real.one_le_exp hv
  have hgi : ∀ S : Set (Euc D), 0 ≤ S.indicator (g b) y :=
    fun S => Set.indicator_nonneg (fun _ _ => (g_pos b _).le) y
  have hnn1 : 0 ≤ (Real.exp (β * ϱ) - 1) * Kp.indicator (g b) y :=
    mul_nonneg (by linarith) (hgi _)
  have hnn2 : 0 ≤ Real.exp (β * ϱ) * (Kp \ K).indicator (g b) y :=
    mul_nonneg (by linarith) (hgi _)
  have hnn3 : 0 ≤ (K \ Km).indicator (g b) y := hgi _
  rw [pLat_eq hh]
  split_ifs with hmem
  · set z := latticePt h (kOf h y) with hz
    have hzK : z ∈ K := (hΩ _).1 hmem
    have hyc : y ∈ cell D h (kOf h y) := mem_cell_kOf hh y
    have hdist : ‖y - z‖ ≤ ϱ := (norm_sub_le_of_mem_cell hh hyc).trans hcellϱ
    have hyKp : y ∈ Kp := mem_outer_of_near hconv hcb hr0 hϱ hzK hdist
    have hinner : |⟪b, y⟫ - ⟪b, z⟫| ≤ β * ϱ := by
      rw [← inner_sub_right]
      calc |⟪b, y - z⟫| ≤ ‖b‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
        _ ≤ β * ϱ := mul_le_mul hb hdist (norm_nonneg _) ((norm_nonneg b).trans hb)
    have hgz : g b z = g b y * Real.exp (⟪b, y⟫ - ⟪b, z⟫) := by
      unfold g; rw [← Real.exp_add]; congr 1; ring
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK, Set.indicator_of_mem hyKp]
      have hkey : |g b z - g b y| ≤ (Real.exp (β * ϱ) - 1) * g b y := by
        rw [hgz, show g b y * Real.exp (⟪b, y⟫ - ⟪b, z⟫) - g b y =
            g b y * (Real.exp (⟪b, y⟫ - ⟪b, z⟫) - 1) by ring, abs_mul, abs_of_pos (g_pos b y),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le hinner) (g_pos b y).le
      linarith
    · rw [Set.indicator_of_notMem hyK, sub_zero, abs_of_pos (g_pos b z),
        Set.indicator_of_mem (show y ∈ Kp \ K from ⟨hyKp, hyK⟩)]
      have hkey : g b z ≤ Real.exp (β * ϱ) * g b y := by
        rw [hgz, mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (g_pos b y).le
        exact (le_abs_self _).trans hinner
      linarith
  · by_cases hyK : y ∈ K
    · have hyKm : y ∉ Km := by
        rintro ⟨x, hx, rfl⟩
        apply hmem
        rw [hΩ]
        apply mem_of_near_inner hconv hcb hr0 hϱ ht1 hx
        exact (norm_sub_rev _ _).le.trans
          ((norm_sub_le_of_mem_cell hh (mem_cell_kOf hh _)).trans hcellϱ)
      rw [Set.indicator_of_mem hyK, Set.indicator_of_mem (show y ∈ K \ Km from ⟨hyK, hyKm⟩),
        zero_sub, abs_neg, abs_of_pos (g_pos b y)]
      linarith
    · rw [Set.indicator_of_notMem hyK, sub_zero, abs_zero]; linarith


lemma measurableSet_hom_image {K : Set (Euc D)} (hKc : IsCompact K) (xc : Euc D) (s : ℝ) :
    MeasurableSet (hom xc s '' K) :=
  (hKc.image (continuous_hom xc s)).isClosed.measurableSet

lemma integrableOn_g {S : Set (Euc D)} (hS : IsCompact S) (b : Euc D) : IntegrableOn (g b) S :=
  (continuous_g b).continuousOn.integrableOn_compact hS

/-- The integrals over the two homothetic copies (proof of (72)). -/
lemma hom_integral_bounds {K : Set (Euc D)} {xc b : Euc D} {R0 β t : ℝ}
    (hKc : IsCompact K) (hKR : K ⊆ Metric.closedBall xc R0) (hb : ‖b‖ ≤ β) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∫ y in hom xc (1 + t) '' K, g b y ≤
        (1 + t) ^ D * Real.exp (t * (β * R0)) * ∫ y in K, g b y ∧
      (1 - t) ^ D * Real.exp (-(t * (β * R0))) * ∫ y in K, g b y ≤
        ∫ y in hom xc (1 - t) '' K, g b y := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hgK := integrableOn_g hKc b
  have hcomp : ∀ s : ℝ, IntegrableOn (fun x => g b (hom xc s x)) K := fun s =>
    ((continuous_g b).comp (continuous_hom xc s)).continuousOn.integrableOn_compact hKc
  have hdev : ∀ s : ℝ, ∀ x ∈ K, |⟪b, hom xc s x⟫ - ⟪b, x⟫| ≤ |s - 1| * (β * R0) := by
    intro s x hx
    have hx' : ‖x - xc‖ ≤ R0 := by
      have := hKR hx; rwa [Metric.mem_closedBall, dist_eq_norm] at this
    exact abs_inner_hom_sub_le hb hx'
  constructor
  · rw [setIntegral_hom_image (by linarith) xc hKm (measurableSet_hom_image hKc xc _)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) D)
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hcomp _) (hgK.const_mul _) hKm fun x hx => ?_
    have h1 := hdev (1 + t) x hx
    rw [show (1 + t) - 1 = t by ring, abs_of_nonneg ht0] at h1
    unfold g
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).1])
  · rw [setIntegral_hom_image (by linarith) xc hKm (measurableSet_hom_image hKc xc _)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) D)
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hgK.const_mul _) (hcomp _) hKm fun x hx => ?_
    have h1 := hdev (1 - t) x hx
    rw [show (1 - t) - 1 = -t by ring, abs_neg, abs_of_nonneg ht0] at h1
    unfold g
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).2])

/-- Integrated form of the pointwise comparison (70). -/
lemma l1_bound {h : ℝ} (hh : 0 < h) {K : Set (Euc D)} {xc : Euc D} {r0 ϱ β : ℝ}
    (hKc : IsCompact K) (hconv : Convex ℝ K) (hcb : Metric.closedBall xc r0 ⊆ K) (hr0 : 0 < r0)
    (hϱ : 0 < ϱ) (ht1 : ϱ / r0 ≤ 1) (hcellϱ : h * Real.sqrt D / 2 ≤ ϱ)
    (Ω : Finset (Fin D → ℤ)) (hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K)
    {b : Euc D} (hb : ‖b‖ ≤ β) :
    ∫ y, |pLat h Ω b y - K.indicator (g b) y| ≤
      (Real.exp (β * ϱ) - 1) * (∫ y in hom xc (1 + ϱ / r0) '' K, g b y) +
      Real.exp (β * ϱ) * ((∫ y in hom xc (1 + ϱ / r0) '' K, g b y) - ∫ y in K, g b y) +
      ((∫ y in K, g b y) - ∫ y in hom xc (1 - ϱ / r0) '' K, g b y) := by
  set Kp := hom xc (1 + ϱ / r0) '' K with hKp
  set Km := hom xc (1 - ϱ / r0) '' K with hKm
  have hKmeas : MeasurableSet K := hKc.isClosed.measurableSet
  have hKpc : IsCompact Kp := hKc.image (continuous_hom xc _)
  have hKmc : IsCompact Km := hKc.image (continuous_hom xc _)
  have hKpm : MeasurableSet Kp := hKpc.isClosed.measurableSet
  have hKmm : MeasurableSet Km := hKmc.isClosed.measurableSet
  have hKsubKp : K ⊆ Kp := fun x hx =>
    mem_outer_of_near hconv hcb hr0 hϱ hx (by simp; exact hϱ.le)
  have hKmsubK : Km ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_of_near_inner hconv hcb hr0 hϱ ht1 hx (by simp; exact hϱ.le)
  have hi : ∀ S : Set (Euc D), MeasurableSet S → IsCompact S →
      Integrable (S.indicator (g b)) := fun S hS hSc =>
    (integrable_indicator_iff hS).2 (integrableOn_g hSc b)
  have hdiff1 : MeasurableSet (Kp \ K) := hKpm.diff hKmeas
  have hdiff2 : MeasurableSet (K \ Km) := hKmeas.diff hKmm
  have hI1 : Integrable (Kp.indicator (g b)) := hi Kp hKpm hKpc
  have hI2 : Integrable ((Kp \ K).indicator (g b)) :=
    (integrable_indicator_iff hdiff1).2 ((integrableOn_g hKpc b).mono_set Set.sdiff_subset)
  have hI3 : Integrable ((K \ Km).indicator (g b)) :=
    (integrable_indicator_iff hdiff2).2 ((integrableOn_g hKc b).mono_set Set.sdiff_subset)
  have hlhs : Integrable fun y => |pLat h Ω b y - K.indicator (g b) y| :=
    ((integrable_pLat hh Ω b).sub (hi K hKmeas hKc)).abs
  have hrhs : Integrable fun y => (Real.exp (β * ϱ) - 1) * Kp.indicator (g b) y +
      Real.exp (β * ϱ) * (Kp \ K).indicator (g b) y + (K \ Km).indicator (g b) y :=
    ((hI1.const_mul _).add (hI2.const_mul _)).add hI3
  calc ∫ y, |pLat h Ω b y - K.indicator (g b) y|
      ≤ ∫ y, ((Real.exp (β * ϱ) - 1) * Kp.indicator (g b) y +
          Real.exp (β * ϱ) * (Kp \ K).indicator (g b) y + (K \ Km).indicator (g b) y) :=
        integral_mono hlhs hrhs fun y =>
          pointwise_bound hh hconv hcb hr0 hϱ ht1 hcellϱ Ω hΩ hb y
    _ = (Real.exp (β * ϱ) - 1) * (∫ y in Kp, g b y) +
          Real.exp (β * ϱ) * ((∫ y in Kp, g b y) - ∫ y in K, g b y) +
          ((∫ y in K, g b y) - ∫ y in Km, g b y) := by
        have hA : Integrable fun y => (Real.exp (β * ϱ) - 1) * Kp.indicator (g b) y :=
          hI1.const_mul _
        have hB : Integrable fun y => Real.exp (β * ϱ) * (Kp \ K).indicator (g b) y :=
          hI2.const_mul _
        have hAB : Integrable fun y => (Real.exp (β * ϱ) - 1) * Kp.indicator (g b) y +
            Real.exp (β * ϱ) * (Kp \ K).indicator (g b) y := hA.add hB
        rw [integral_add hAB hI3, integral_add hA hB, integral_const_mul,
          integral_const_mul, integral_indicator hKpm, integral_indicator hdiff1,
          integral_indicator hdiff2,
          setIntegral_sdiff hKmeas (integrableOn_g hKpc b) hKsubKp,
          setIntegral_sdiff hKmm (integrableOn_g hKc b) hKmsubK]

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have h2 := (abs_le.1 h).2
  nlinarith

/-- The numerical estimate closing (72)–(73). -/
lemma numeric_bound {Z Ip Im u v : ℝ} (hZ : 0 < Z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1 / 16) (hIp : Ip ≤ Real.exp u * Z) (hIm : Real.exp (-(2 * u)) * Z ≤ Im)
    (hIpZ : Z ≤ Ip) :
    (Real.exp v - 1) * Ip + Real.exp v * (Ip - Z) + (Z - Im) ≤ 6 * (u + v) * Z := by
  have hev := exp_sub_one_le_two_mul hv (by linarith)
  have heu := exp_sub_one_le_two_mul hu (by linarith)
  have h2u := Real.one_sub_le_exp_neg (2 * u)
  have hev0 : 1 ≤ Real.exp v := Real.one_le_exp hv
  have hIp0 : 0 ≤ Ip := le_trans hZ.le hIpZ
  have step1 : (Real.exp v - 1) * Ip ≤ 2 * v * (2 * Z) := by
    have : Ip ≤ 2 * Z := by nlinarith
    exact mul_le_mul hev this hIp0 (by linarith)
  have step2 : Real.exp v * (Ip - Z) ≤ 2 * (2 * u * Z) := by
    have h1 : Ip - Z ≤ 2 * u * Z := by nlinarith
    have h2 : Real.exp v ≤ 2 := by linarith
    exact mul_le_mul h2 h1 (by linarith) (by norm_num)
  have step3 : Z - Im ≤ 2 * u * Z := by nlinarith
  nlinarith


lemma smoothed_apply_toReal {h : ℝ} (hh : 0 < h) {K : Set (Euc D)} (Ω : Finset (Fin D → ℤ))
    (hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K) (b : Euc D) (hZl : 0 < latticeZ K h b)
    {A : Set (Euc D)} (hA : MeasurableSet A) :
    ((smoothedLatticeMeasure K h b) A).toReal = ∫ y in A, pLat h Ω b y / latticeZ K h b := by
  unfold smoothedLatticeMeasure
  rw [Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  set F : (Fin D → ℤ) → ℝ≥0∞ := fun k => ENNReal.ofReal (latticeLaw K h b (latticePt h k) / h ^ D) *
    volume (A ∩ cell D h k) with hF
  have h1 := tsum_subtype ({k : Fin D → ℤ | latticePt h k ∈ K}) F
  have h2 : (∑' k : {k : Fin D → ℤ // latticePt h k ∈ K},
      ENNReal.ofReal (latticeLaw K h b (latticePt h k.1) / h ^ D) *
        volume (A ∩ (fun e => latticePt h k.1 + e) '' cellQ D h)) = ∑ k ∈ Ω, F k := by
    refine h1.trans ?_
    rw [tsum_eq_sum (s := Ω)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Set.indicator_of_mem (show k ∈ {k : Fin D → ℤ | latticePt h k ∈ K} from (hΩ k).1 hk)]
    · intro k hk
      rw [Set.indicator_of_notMem (show k ∉ {k : Fin D → ℤ | latticePt h k ∈ K} from
        fun hk' => hk ((hΩ k).2 hk'))]
  rw [h2, ENNReal.toReal_sum]
  · unfold pLat
    rw [integral_div, integral_finsetSum _ fun k _ => (integrable_cell_indicator hh k _).integrableOn,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF]
    simp only
    rw [setIntegral_indicator (measurableSet_cell h k), setIntegral_const, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    · unfold latticeLaw Measure.real
      have hhD : h ^ D ≠ 0 := (pow_pos hh D).ne'
      field_simp
      simp only [g]; ring
    · unfold latticeLaw
      have := g_pos b (latticePt h k)
      unfold g at this
      positivity
  · intro k _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (by rw [volume_cell hh k]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right))

lemma logAffine_apply_toReal {K : Set (Euc D)} (hKc : IsCompact K) (b : Euc D)
    (hZ : 0 < logAffineZ K b) {A : Set (Euc D)} (hA : MeasurableSet A) :
    ((logAffineMeasure K b) A).toReal = ∫ y in A, K.indicator (g b) y / logAffineZ K b := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  unfold logAffineMeasure
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hint0 : IntegrableOn (fun y => g b y / logAffineZ K b) K := (integrableOn_g hKc b).div_const _
  have hint : IntegrableOn (fun y => Real.exp (-⟪b, y⟫) / logAffineZ K b) (A ∩ K) :=
    hint0.mono_set Set.inter_subset_right
  have hfun : (fun y => K.indicator (g b) y / logAffineZ K b) =
      K.indicator (fun y => Real.exp (-⟪b, y⟫) / logAffineZ K b) := by
    funext y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_div]
  rw [hfun, setIntegral_indicator hKm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [ENNReal.toReal_ofReal]
    exact integral_nonneg fun y => div_nonneg (Real.exp_pos _).le hZ.le
  · exact Filter.Eventually.of_forall fun y => div_nonneg (Real.exp_pos _).le hZ.le


/-- Total variation between the smoothed lattice law and the log-affine law. -/
lemma tv_le {h : ℝ} (hh : 0 < h) {K : Set (Euc D)} (hKc : IsCompact K) (Ω : Finset (Fin D → ℤ))
    (hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K) (b : Euc D)
    (hZ : 0 < logAffineZ K b) (hZl : 0 < latticeZ K h b) {L1 : ℝ}
    (hL1 : ∫ y, |pLat h Ω b y - K.indicator (g b) y| ≤ L1)
    (hdZ : |latticeZ K h b - logAffineZ K b| ≤ L1) :
    measTV (smoothedLatticeMeasure K h b) (logAffineMeasure K b) ≤ 2 * L1 / logAffineZ K b := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  unfold measTV
  have : Nonempty {A : Set (Euc D) // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun A => ?_
  rw [smoothed_apply_toReal hh Ω hΩ b hZl A.2, logAffine_apply_toReal hKc b hZ A.2]
  set Zl := latticeZ K h b with hZl_def
  set Z := logAffineZ K b with hZ_def
  have hpI : Integrable (pLat h Ω b) := integrable_pLat hh Ω b
  have hqI : Integrable (K.indicator (g b)) := (integrable_indicator_iff hKm).2 (integrableOn_g hKc b)
  have hint1 : Integrable (fun y => pLat h Ω b y / Zl) := hpI.div_const _
  have hint2 : Integrable (fun y => K.indicator (g b) y / Z) := hqI.div_const _
  have hdI : Integrable (fun y => |pLat h Ω b y - K.indicator (g b) y|) := (hpI.sub hqI).abs
  have hA1 : Integrable (fun y => pLat h Ω b y * |1 / Zl - 1 / Z|) := hpI.mul_const _
  have hA2 : Integrable (fun y => |pLat h Ω b y - K.indicator (g b) y| / Z) := hdI.div_const _
  have hsub : Integrable (fun y => pLat h Ω b y / Zl - K.indicator (g b) y / Z) := hint1.sub hint2
  rw [← integral_sub hint1.integrableOn hint2.integrableOn]
  calc |∫ y in A.1, (pLat h Ω b y / Zl - K.indicator (g b) y / Z)|
      ≤ ∫ y in A.1, |pLat h Ω b y / Zl - K.indicator (g b) y / Z| := abs_integral_le_integral_abs
    _ ≤ ∫ y, |pLat h Ω b y / Zl - K.indicator (g b) y / Z| :=
        setIntegral_le_integral hsub.abs (Filter.Eventually.of_forall fun y => abs_nonneg _)
    _ ≤ ∫ y, (pLat h Ω b y * |1 / Zl - 1 / Z| + |pLat h Ω b y - K.indicator (g b) y| / Z) := by
        refine integral_mono hsub.abs (hA1.add hA2) fun y => ?_
        have heq : pLat h Ω b y / Zl - K.indicator (g b) y / Z =
            pLat h Ω b y * (1 / Zl - 1 / Z) + (pLat h Ω b y - K.indicator (g b) y) / Z := by
          field_simp; ring
        rw [heq]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg (pLat_nonneg Ω b y), abs_div, abs_of_pos hZ]
    _ = (∫ y, pLat h Ω b y) * |1 / Zl - 1 / Z| +
          (∫ y, |pLat h Ω b y - K.indicator (g b) y|) / Z := by
        rw [integral_add hA1 hA2, integral_mul_const, integral_div]
    _ ≤ 2 * L1 / Z := by
        rw [integral_pLat hh Ω hΩ b]
        have h1 : Zl * |1 / Zl - 1 / Z| = |Zl - Z| / Z := by
          rw [show 1 / Zl - 1 / Z = (Z - Zl) / (Zl * Z) by field_simp, abs_div,
            abs_of_pos (mul_pos hZl hZ), abs_sub_comm]
          field_simp
        rw [h1, ← add_div, div_le_div_iff_of_pos_right hZ]
        linarith

/-- Lemma B.2 for one tilt, with the explicit constant `16`. -/
theorem main_single {D : ℕ} (hD : 1 ≤ D) {K : Set (Euc D)} {xc : Euc D} {r0 R0 : ℝ}
    (hK : IsConvexBody K) (hr0 : 0 < r0) (hball : Metric.ball xc r0 ⊆ K)
    (hKR : K ⊆ Metric.closedBall xc R0) {b : Euc D} {β : ℝ} (hb : ‖b‖ ≤ β)
    {h ϱ : ℝ} (hh : 0 < h) (hϱ1 : h * Real.sqrt D / 2 ≤ ϱ) (hϱ3 : ϱ ≤ r0 / 4)
    (hsmall : 16 * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) ≤ 1) :
    |latticeZ K h b - logAffineZ K b| ≤
        16 * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) * logAffineZ K b ∧
      measTV (smoothedLatticeMeasure K h b) (logAffineMeasure K b) ≤
        16 * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) := by
  have hKc := hK.1
  have hconv := hK.2.1
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hcb := closedBall_subset hK hball hr0
  have hβ : 0 ≤ β := (norm_nonneg b).trans hb
  have hR0 : 0 ≤ R0 := by
    have hxc : xc ∈ K := hball (Metric.mem_ball_self hr0)
    have := hKR hxc
    rwa [Metric.mem_closedBall, dist_self] at this
  have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.2 (by exact_mod_cast hD)
  have hϱ : 0 < ϱ := lt_of_lt_of_le (by positivity) hϱ1
  set t := ϱ / r0 with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht14 : t ≤ 1 / 4 := by rw [ht_def, div_le_iff₀ hr0]; linarith
  set Ω := (finite_lattice hh hKR).toFinset with hΩ_def
  have hΩ : ∀ k, k ∈ Ω ↔ latticePt h k ∈ K := fun k => by simp [hΩ_def]
  -- the normalization `Z`
  set Z := logAffineZ K b with hZ_def
  have hZeq : Z = ∫ y in K, g b y := rfl
  have hZpos : 0 < Z := by
    have hvol : volume K ≠ 0 :=
      (lt_of_lt_of_le (Metric.measure_ball_pos volume xc hr0) (measure_mono hball)).ne'
    have : NeZero (volume.restrict K) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
    exact integral_exp_pos (f := fun y => -⟪b, y⟫) (integrableOn_g hKc b)
  -- the homothetic copies
  set Ip := ∫ y in hom xc (1 + t) '' K, g b y with hIp_def
  set Im := ∫ y in hom xc (1 - t) '' K, g b y with hIm_def
  obtain ⟨hIp, hIm⟩ := hom_integral_bounds (D := D) hKc hKR hb ht0 (by linarith)
  set u := ((D : ℝ) + β * R0) * t with hu_def
  set v := β * ϱ with hv_def
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hε : ((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ = u + v := by
    rw [hu_def, hv_def, ht_def]; ring
  rw [hε] at hsmall ⊢
  have huv : u + v ≤ 1 / 16 := by linarith
  have hIp' : Ip ≤ Real.exp u * Z := by
    refine hIp.trans (mul_le_mul_of_nonneg_right ?_ hZpos.le)
    have h1 : (1 + t) ^ D ≤ Real.exp (D * t) := by
      rw [show Real.exp (D * t) = Real.exp t ^ D by rw [← Real.exp_nat_mul]]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) D
    calc (1 + t) ^ D * Real.exp (t * (β * R0)) ≤ Real.exp (D * t) * Real.exp (t * (β * R0)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp u := by rw [← Real.exp_add, hu_def]; ring_nf
  have hIm' : Real.exp (-(2 * u)) * Z ≤ Im := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hZpos.le) hIm
    have h1 : Real.exp (-(2 * t)) ≤ 1 - t := by
      have h2 := Real.add_one_le_exp (2 * t)
      have h3 : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
      have h4 := Real.exp_pos (-(2 * t))
      nlinarith
    have h5 : Real.exp (-(2 * t)) ^ D ≤ (1 - t) ^ D :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 D
    rw [← Real.exp_nat_mul] at h5
    calc Real.exp (-(2 * u)) ≤ Real.exp (D * -(2 * t)) * Real.exp (-(t * (β * R0))) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.2
          rw [hu_def]; nlinarith [mul_nonneg ht0 (mul_nonneg hβ hR0)]
      _ ≤ (1 - t) ^ D * Real.exp (-(t * (β * R0))) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  have hKsubKp : K ⊆ hom xc (1 + t) '' K := fun x hx =>
    mem_outer_of_near hconv hcb hr0 hϱ hx (by simp; exact hϱ.le)
  have hIpZ : Z ≤ Ip :=
    setIntegral_mono_set (integrableOn_g (hKc.image (continuous_hom xc _)) b)
      (Filter.Eventually.of_forall fun y => (g_pos b y).le) (Filter.Eventually.of_forall hKsubKp)
  have hL1 := l1_bound hh hKc hconv hcb hr0 hϱ (by linarith) hϱ1 Ω hΩ hb
  have hnum := numeric_bound hZpos hu0 hv0 huv hIp' hIm' hIpZ
  set L1 := ∫ y, |pLat h Ω b y - K.indicator (g b) y| with hL1_def
  have hL1' : L1 ≤ 6 * (u + v) * Z := hL1.trans hnum
  have hpI : Integrable (pLat h Ω b) := integrable_pLat hh Ω b
  have hqI : Integrable (K.indicator (g b)) :=
    (integrable_indicator_iff hKm).2 (integrableOn_g hKc b)
  have hdZ : |latticeZ K h b - Z| ≤ L1 := by
    rw [← integral_pLat hh Ω hΩ b, hZeq, ← integral_indicator hKm, ← integral_sub hpI hqI]
    exact abs_integral_le_integral_abs
  have hZl : 0 < latticeZ K h b := by
    have h1 := (abs_le.1 (hdZ.trans hL1')).1
    have h2 : 6 * (u + v) * Z ≤ 6 / 16 * Z := mul_le_mul_of_nonneg_right (by linarith) hZpos.le
    linarith
  constructor
  · calc |latticeZ K h b - Z| ≤ L1 := hdZ
      _ ≤ 6 * (u + v) * Z := hL1'
      _ ≤ 16 * (u + v) * Z := mul_le_mul_of_nonneg_right (by linarith) hZpos.le
  · calc measTV (smoothedLatticeMeasure K h b) (logAffineMeasure K b) ≤ 2 * L1 / Z :=
          tv_le hh hKc Ω hΩ b hZpos hZl le_rfl hdZ
      _ ≤ 2 * (6 * (u + v) * Z) / Z := by gcongr
      _ = 12 * (u + v) := by field_simp; ring
      _ ≤ 16 * (u + v) := by linarith

end LemmaB2

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K : Set (Euc D)) (xc : Euc D) (r0 R0 : ℝ),
        IsConvexBody K → 0 < r0 → Metric.ball xc r0 ⊆ K → K ⊆ Metric.closedBall xc R0 →
        ∀ (k : ℕ) (bs : Fin k → Euc D) (β : ℝ), (∀ j, ‖bs j‖ ≤ β) →
        ∀ (h ϱ : ℝ), 0 < h → h * Real.sqrt D / 2 ≤ ϱ → ϱ ≤ h * Real.sqrt D → ϱ ≤ r0 / 4 →
          C * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) ≤ 1 →
          ∀ j,
            |latticeZ K h (bs j) - logAffineZ K (bs j)| ≤
                C * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) * logAffineZ K (bs j) ∧
            measTV (smoothedLatticeMeasure K h (bs j)) (logAffineMeasure K (bs j)) ≤
                C * (((D : ℝ) + β * R0) * ϱ / r0 + β * ϱ) := by
  refine ⟨16, by norm_num, ?_⟩
  intro D hD K xc r0 R0 hK hr0 hball hKR k bs β hbs h ϱ hh hϱ1 _hϱ2 hϱ3 hsmall j
  exact LemmaB2.main_single hD hK hr0 hball hKR (hbs j) hh hϱ1 hϱ3 hsmall
