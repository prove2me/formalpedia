-- Prove2me | solution 1 for FalconerPath.integer_caps_and_lifting
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:44:57.864061+00:00
-- url     : https://prove2.me/submissions/b5d564bb-88b6-48a0-a4f0-4ca2bf93de32

import Definitions.hex_49.hex_fe.Def_FalconerPath_defs
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 300000

namespace FalconerPath

private theorem measurable_radial_pair {n : ℕ} :
    Measurable (fun z : Space n × Space n => radial z.1 z.2) := by
  unfold radial
  fun_prop

private theorem measurable_radial {n : ℕ} (x : Space n) : Measurable (radial x) := by
  unfold radial
  fun_prop

private theorem radial_mem_sphere {n : ℕ} {x y : Space n} (h : y ≠ x) :
    radial x y ∈ unitSphere n := by
  simpa [unitSphere, Metric.mem_sphere, dist_zero_right, radial, NormedSpace.normalize] using
    (NormedSpace.norm_normalize (sub_ne_zero.mpr h) : ‖NormedSpace.normalize (y - x)‖ = 1)

private theorem normalization_dist {n : ℕ} {c : ℝ} (hc : 0 < c)
    {v w : Space n} (hv : c ≤ ‖v‖) (hw : c ≤ ‖w‖) :
    dist (NormedSpace.normalize v) (NormedSpace.normalize w) ≤ (2 / c) * dist v w := by
  have vpos : 0 < ‖v‖ := hc.trans_le hv
  have wpos : 0 < ‖w‖ := hc.trans_le hw
  have wunit := NormedSpace.norm_normalize (norm_pos_iff.mp wpos)
  have identity : ‖v‖ • (NormedSpace.normalize v - NormedSpace.normalize w) =
      (v - w) + (‖w‖ - ‖v‖) • NormedSpace.normalize w := by
    rw [smul_sub, sub_smul, NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]
    abel
  have hb : ‖v‖ * ‖NormedSpace.normalize v - NormedSpace.normalize w‖ ≤ 2 * ‖v - w‖ := by
    calc
      _ = ‖(v - w) + (‖w‖ - ‖v‖) • NormedSpace.normalize w‖ := by
        rw [← identity, norm_smul, Real.norm_eq_abs, abs_of_pos vpos]
      _ ≤ ‖v - w‖ + ‖(‖w‖ - ‖v‖) • NormedSpace.normalize w‖ := norm_add_le _ _
      _ ≤ 2 * ‖v - w‖ := by
        rw [norm_smul, wunit, mul_one, Real.norm_eq_abs, abs_sub_comm]
        linarith [abs_norm_sub_norm_le v w]
  simp only [dist_eq_norm]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  rw [mul_comm _ c]
  exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans hb

private theorem projected_radial {d m : ℕ} (P : Space d →L[ℝ] Space m)
    {x y : Space d} (h : y ≠ x) :
    NormedSpace.normalize (P (radial x y)) = radial (P x) (P y) := by
  rw [radial, map_smul, NormedSpace.normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h))), map_sub]
  rfl

private theorem map_radial_restrict_apply {n : ℕ} (μ : Measure (Space n))
    (x : Space n) {S W : Set (Space n)} (hW : MeasurableSet W) :
    Measure.map (radial x) (μ.restrict S) W = μ (radial x ⁻¹' W ∩ S) := by
  rw [Measure.map_apply (measurable_radial x) hW,
    Measure.restrict_apply (measurable_radial x hW)]

private theorem cap_cover {m : ℕ} :
    ∃ (V : Finset (Space m)), (∀ v ∈ V, v ∈ unitSphere m) ∧
      unitSphere m ⊆ ⋃ v ∈ V, Metric.ball v 1 := by
  classical
  obtain ⟨U, hU, hfin, hcover⟩ :=
    (isCompact_sphere (0 : Space m) (1 : ℝ)).finite_cover_balls zero_lt_one
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro v hv
    exact hU (hfin.mem_toFinset.mp hv)
  · simpa [unitSphere] using hcover

private theorem sphere_mass_le_card {m : ℕ} {V : Finset (Space m)}
    (hV : ∀ v ∈ V, v ∈ unitSphere m)
    (hcover : unitSphere m ⊆ ⋃ v ∈ V, Metric.ball v 1)
    {projectedLaw : Measure (Space m)} {q K δ : ℝ} (hδ : δ ≤ 1)
    (hcap : capBound projectedLaw q K δ) :
    projectedLaw (unitSphere m) ≤ ENNReal.ofReal ((V.card : ℝ) * K) := by
  classical
  calc
    _ ≤ projectedLaw (⋃ v ∈ V, Metric.ball v 1) := measure_mono hcover
    _ ≤ ∑ v ∈ V, projectedLaw (Metric.ball v 1) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ V, ENNReal.ofReal K := Finset.sum_le_sum fun v hv => by
      simpa using hcap v (hV v hv) 1 zero_lt_one hδ le_rfl
    _ = _ := by simp [ENNReal.ofReal_mul]

private theorem lift_one_cap {d m : ℕ} (P : Space d →L[ℝ] Space m)
    (μ : Measure (Space d)) (x : Space d) (S : Set (Space m)) (hS : MeasurableSet S)
    (V : Finset (Space m)) (hV : ∀ v ∈ V, v ∈ unitSphere m)
    (hcover : unitSphere m ⊆ ⋃ v ∈ V, Metric.ball v 1)
    {D a C : ℝ} (hD : 0 < D) (ha : 0 < a) (hC : 1 ≤ C)
    (hcard : (V.card : ℝ) ≤ C) (hconst : 4 * ‖P‖ / (a / D) ≤ 1 + C)
    (hgeom : ∀ᵐ y ∂μ, dist x y ≤ D ∧ a ≤ dist (P x) (P y))
    {q K δ : ℝ} (hq : 0 ≤ q) (hK : 0 < K) (hδ : δ ≤ 1)
    (hcap : capBound (Measure.map (radial (P x)) ((Measure.map P μ).restrict S)) q K δ) :
    capBound (Measure.map (radial x) (μ.restrict (P ⁻¹' S)))
      q (C * K * (1 + C) ^ q) δ := by
  intro w _ u hu hδu _
  have hCpos : 0 < C := by linarith
  let A := radial x ⁻¹' Metric.ball w u ∩ P ⁻¹' S
  let projectedLaw := Measure.map (radial (P x)) ((Measure.map P μ).restrict S)
  have compare (W : Set (Space m)) (hW : MeasurableSet W)
      (hinc : ∀ᵐ y ∂μ, y ∈ A → radial (P x) (P y) ∈ W) : μ A ≤ projectedLaw W := by
    rw [show projectedLaw W = _ from map_radial_restrict_apply _ _ hW,
      Measure.map_apply P.continuous.measurable]
    · apply measure_mono_ae
      filter_upwards [hinc] with y hy hyA
      exact ⟨hy hyA, hyA.2⟩
    · exact (measurable_radial (P x) hW).inter hS
  rw [map_radial_restrict_apply _ _ Metric.isOpen_ball.measurableSet]
  change μ A ≤ _
  have hpos {y : Space d} (hy : a ≤ dist (P x) (P y)) : P y ≠ P x := by
    intro heq
    rw [heq, dist_self] at hy
    linarith
  have hnorm {y : Space d} (hy : dist x y ≤ D ∧ a ≤ dist (P x) (P y)) :
      a / D ≤ ‖P (radial x y)‖ := by
    have hne : y ≠ x := fun h => hpos hy.2 (congrArg P h)
    have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hdy : ‖y - x‖ ≤ D := by simpa [dist_comm x y, dist_eq_norm] using hy.1
    have hpy : a ≤ ‖P y - P x‖ := by simpa [dist_comm (P x) (P y), dist_eq_norm] using hy.2
    rw [radial, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), map_sub,
      ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left ha.le hn hdy).trans (div_le_div_of_nonneg_right hpy hn.le)
  let r := (1 + C) * u
  have hur : u ≤ r := by dsimp [r]; nlinarith
  -- At larger radii the finite cover uses only the bound at radius 1.
  rcases le_or_gt r 1 with hr | hr
  · by_cases hnonempty : (A ∩ {y | dist x y ≤ D ∧ a ≤ dist (P x) (P y)}).Nonempty
    · obtain ⟨y₀, hy₀, hy₀g⟩ := hnonempty
      let v := radial (P x) (P y₀)
      have hvs : v ∈ unitSphere m := radial_mem_sphere (hpos hy₀g.2)
      have hinc : ∀ᵐ y ∂μ, y ∈ A → radial (P x) (P y) ∈ Metric.ball v r := by
        filter_upwards [hgeom] with y hyg hyA
        have hne : y ≠ x := fun h => hpos hyg.2 (congrArg P h)
        have hne₀ : y₀ ≠ x := fun h => hpos hy₀g.2 (congrArg P h)
        have htri : dist (radial x y) (radial x y₀) < 2 * u := by
          have hy : dist (radial x y) w < u := hyA.1
          have hy₀' : dist (radial x y₀) w < u := hy₀.1
          linarith [dist_triangle (radial x y) w (radial x y₀), dist_comm w (radial x y₀)]
        change dist (radial (P x) (P y)) (radial (P x) (P y₀)) < r
        rw [← projected_radial P hne, ← projected_radial P hne₀]
        have hP : dist (P (radial x y)) (P (radial x y₀)) ≤
            ‖P‖ * dist (radial x y) (radial x y₀) := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact P.le_opNorm _
        have hc : 0 < a / D := div_pos ha hD
        have hnorm' := normalization_dist hc (hnorm hyg) (hnorm hy₀g)
        calc
          _ ≤ (2 / (a / D)) * (‖P‖ * dist (radial x y) (radial x y₀)) :=
            hnorm'.trans (mul_le_mul_of_nonneg_left hP (by positivity))
          _ = (4 * ‖P‖ / (a / D)) * (dist (radial x y) (radial x y₀) / 2) := by ring
          _ ≤ (1 + C) * (dist (radial x y) (radial x y₀) / 2) := by
            gcongr
          _ < r := by
            exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
      refine (compare _ Metric.isOpen_ball.measurableSet hinc).trans
        ((hcap v hvs r (hu.trans_le hur) (hδu.trans hur) hr).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      dsimp [r]
      rw [Real.mul_rpow (by positivity : 0 ≤ 1 + C) hu.le]
      rw [mul_assoc (C * K)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK.le hC) (by positivity)
    · have hnull : μ A ≤ μ ∅ := by
        apply measure_mono_ae
        filter_upwards [hgeom] with y hyg hyA
        exact (hnonempty ⟨y, hyA, hyg⟩).elim
      simpa using hnull.trans (show μ ∅ ≤ ENNReal.ofReal (C * K * (1 + C) ^ q * u ^ q) by simp)
  · refine (compare _ Metric.isClosed_sphere.measurableSet ?_).trans
      ((sphere_mass_le_card hV hcover hδ hcap).trans ?_)
    · filter_upwards [hgeom] with y hyg _
      exact radial_mem_sphere (hpos hyg.2)
    · apply ENNReal.ofReal_le_ofReal
      have hrq : 1 ≤ r ^ q := Real.one_le_rpow hr.le hq
      have heq : r ^ q = (1 + C) ^ q * u ^ q := Real.mul_rpow (by positivity) hu.le
      rw [mul_assoc (C * K), ← heq]
      calc
        _ ≤ C * K := mul_le_mul_of_nonneg_right hcard hK.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hrq

private theorem lift_both_caps {d m : ℕ} (P : Space d →L[ℝ] Space m)
    (ν ρ : Measure (Space d))
    (hsep : HasBoundedSeparated ν ρ)
    (hpsep : HasBoundedSeparated (Measure.map P ν) (Measure.map P ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : PairSet m) (q K δ : ℝ),
      MeasurableSet G → 0 ≤ q → 0 < K → 0 < δ → δ ≤ 1 →
      bothCaps (Measure.map P ν) (Measure.map P ρ) G q K δ →
      bothCaps ν ρ ((fun z : Space d × Space d => (P z.1,P z.2)) ⁻¹' G)
        q (C * K * (1+C)^q) δ := by
  obtain ⟨L, _, hL, _, hν, hρ, _⟩ := hsep
  obtain ⟨_, a, _, ha, _, _, hsep'⟩ := hpsep
  obtain ⟨V, hV, hcover⟩ := cap_cover (m := m)
  let D := 2 * L
  have hD : 0 < D := by dsimp [D]; positivity
  let C := max 1 (max (V.card : ℝ) (4 * ‖P‖ / (a / D)))
  have hC : 1 ≤ C := le_max_left _ _
  have hcard : (V.card : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hconst : 4 * ‖P‖ / (a / D) ≤ 1 + C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hdist {x y : Space d} (hx : x ∈ Metric.closedBall 0 L)
      (hy : y ∈ Metric.closedBall 0 L) : dist x y ≤ D := by
    change dist x 0 ≤ L at hx
    change dist y 0 ≤ L at hy
    dsimp [D]
    linarith [dist_triangle x 0 y, dist_comm 0 y]
  refine ⟨C, by linarith, ?_⟩
  intro G q K δ hG hq hK _ hδ hcap
  have hP := P.continuous.measurable
  have hν' := ae_of_ae_map hP.aemeasurable
    (Measure.support_mem_ae (μ := Measure.map P ν))
  have hρ' := ae_of_ae_map hP.aemeasurable
    (Measure.support_mem_ae (μ := Measure.map P ρ))
  constructor
  · filter_upwards [Measure.support_mem_ae (μ := ν), hν',
      ae_of_ae_map hP.aemeasurable hcap.1] with x hx hx' hcapx
    apply lift_one_cap P ρ x (firstFiber G (P x))
      ((measurable_const.prodMk measurable_id) hG) V hV hcover hD ha hC hcard hconst
      ?_ hq hK hδ hcapx
    filter_upwards [Measure.support_mem_ae (μ := ρ), hρ'] with y hy hy'
    exact ⟨hdist (hν hx) (hρ hy), hsep' _ hx' _ hy'⟩
  · filter_upwards [Measure.support_mem_ae (μ := ρ), hρ',
      ae_of_ae_map hP.aemeasurable hcap.2] with y hy hy' hcapy
    apply lift_one_cap P ν y (secondFiber G (P y))
      ((measurable_id.prodMk measurable_const) hG) V hV hcover hD ha hC hcard hconst
      ?_ hq hK hδ hcapy
    filter_upwards [Measure.support_mem_ae (μ := ν), hν'] with x hx hx'
    exact ⟨hdist (hρ hy) (hν hx), dist_comm (P x) (P y) ▸ hsep' _ hx' _ hy'⟩


private theorem sphere_cap_volume (h : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ w ∈ unitSphere (h + 1), ∀ u : ℝ, 0 < u → u ≤ 1 →
      sphereMeasure (h + 1) (Metric.ball w u) ≤ ENNReal.ofReal (A * u ^ (h : ℝ)) := by
  let μ : Measure (Space h) := Measure.hausdorffMeasure (h : ℝ)
  have hdim : Module.finrank ℝ (Space h) = h := finrank_euclideanSpace_fin
  let : μ.IsAddHaarMeasure := by
    simpa only [μ, hdim] using
      (inferInstance : (Measure.hausdorffMeasure (Module.finrank ℝ (Space h) : ℝ) :
        Measure (Space h)).IsAddHaarMeasure)
  let M : ℝ := (μ (Metric.ball 0 1)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMfinite : μ (Metric.ball 0 1) ≠ ∞ := by
    exact ((measure_mono Metric.ball_subset_closedBall).trans_lt
      ((isCompact_closedBall (0 : Space h) (1 : ℝ)).measure_lt_top (μ := μ))).ne
  refine ⟨3 ^ h * (M + 1), by positivity, ?_⟩
  intro w hw u hu hu1
  have hw1 : ‖w‖ = 1 := by simpa [unitSphere] using hw
  have hw0 : w ≠ 0 := by intro he; simp [he] at hw1
  let U : Submodule ℝ (Space (h + 1)) := ℝ ∙ w
  let p := Uᗮ.orthogonalProjectionOnto
  let S := Metric.ball w u ∩ unitSphere (h + 1)
  let b (x : Space (h + 1)) := inner ℝ w x
  have bpos {x : Space (h + 1)} (hx : x ∈ S) : 1 / 2 ≤ b x := by
    have hx1 : ‖x‖ = 1 := by simpa [unitSphere] using hx.2
    have hd : ‖w - x‖ < u := by simpa [dist_comm, dist_eq_norm] using hx.1
    have hle : ‖w - x‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (w - x), hd.le.trans hu1]
    rw [norm_sub_sq_real, hw1, hx1] at hle
    change 1 / 2 ≤ inner ℝ w x
    linarith
  have decomp (x : Space (h + 1)) : b x • w + (p x : Space (h + 1)) = x := by
    have he := U.starProjection_add_starProjection_orthogonal x
    change U.starProjection x + (p x : Space (h + 1)) = x at he
    rwa [show U.starProjection x = b x • w from Submodule.starProjection_unit_singleton ℝ hw1 x] at he
  have pyth {x : Space (h + 1)} (hx : x ∈ S) : b x ^ 2 + ‖p x‖ ^ 2 = 1 := by
    have hx1 : ‖x‖ = 1 := by simpa [unitSphere] using hx.2
    have he := U.norm_sq_eq_add_norm_sq_projection x
    have hproj : ‖U.orthogonalProjectionOnto x‖ = b x := by
      change ‖U.starProjection x‖ = b x
      rw [show U.starProjection x = b x • w from Submodule.starProjection_unit_singleton ℝ hw1 x,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [bpos hx]), hw1, mul_one]
    rw [hx1, hproj, one_pow] at he
    exact he.symm
  -- Positive height on the cap makes the orthogonal projection invertible there.
  have inverse_dist {x y : Space (h + 1)} (hx : x ∈ S) (hy : y ∈ S) :
      dist x y ≤ 3 * dist (p x) (p y) := by
    have hx' := bpos hx
    have hy' := bpos hy
    have hp_le (z : Space (h + 1)) : ‖p z‖ ≤ ‖z‖ := Uᗮ.norm_orthogonalProjectionOnto_apply_le z
    have hx1 : ‖x‖ = 1 := by simpa [unitSphere] using hx.2
    have hy1 : ‖y‖ = 1 := by simpa [unitSphere] using hy.2
    have hpx := (hp_le x).trans_eq hx1
    have hpy := (hp_le y).trans_eq hy1
    have he : (b x - b y) * (b x + b y) = (‖p y‖ - ‖p x‖) * (‖p y‖ + ‖p x‖) := by
      nlinarith [pyth hx, pyth hy]
    have habs := congrArg abs he
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b x + b y),
      abs_of_nonneg (by positivity : 0 ≤ ‖p y‖ + ‖p x‖), abs_sub_comm ‖p y‖ ‖p x‖] at habs
    have hb : |b x - b y| ≤ 2 * ‖p x - p y‖ := calc
      _ ≤ |b x - b y| * (b x + b y) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = _ := habs
      _ ≤ ‖p x - p y‖ * 2 := mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith)
        (by positivity) (norm_nonneg _)
      _ = _ := mul_comm _ _
    have heq : x - y = (b x - b y) • w + ((p x : Space (h + 1)) - (p y : Space (h + 1))) := by
      conv_lhs => rw [← decomp x, ← decomp y]
      rw [sub_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hw1, mul_one]
    change |b x - b y| + ‖p x - p y‖ ≤ 3 * ‖p x - p y‖
    linarith
  let inv := Function.invFunOn p S
  have hlip : LipschitzOnWith 3 inv (p '' S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' := Function.invFunOn_pos (show ∃ z ∈ S, p z = x from hx)
    have hy' := Function.invFunOn_pos (show ∃ z ∈ S, p z = y from hy)
    simpa only [inv, hx'.2, hy'.2, NNReal.coe_ofNat] using inverse_dist hx'.1 hy'.1
  have hinj : InjOn p S := by
    intro x hx y hy he
    have hd := inverse_dist hx hy
    rw [he, dist_self, mul_zero] at hd
    exact dist_le_zero.mp hd
  have himage : S ⊆ inv '' (p '' S) := fun x hx =>
    ⟨p x, mem_image_of_mem p hx, hinj.leftInvOn_invFunOn hx⟩
  have hsmall : p '' S ⊆ Metric.ball 0 u := by
    rintro _ ⟨x, hx, rfl⟩
    have hwproj : p w = 0 := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero w
    have hp_le : ‖p (x - w)‖ ≤ ‖x - w‖ := Uᗮ.norm_orthogonalProjectionOnto_apply_le _
    rw [map_sub, hwproj, sub_zero] at hp_le
    rw [Metric.mem_ball, dist_zero_right]
    exact hp_le.trans_lt (dist_eq_norm x w ▸ hx.1)
  let : Fact (Module.finrank ℝ (Space (h + 1)) = h + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hperp : Module.finrank ℝ Uᗮ = h := Submodule.finrank_orthogonal_span_singleton hw0
  let e : Uᗮ ≃ₗᵢ[ℝ] Space h :=
    ((stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr hperp)).repr
  have hball : e.toIsometryEquiv '' Metric.ball 0 u = Metric.ball 0 u := by
    simp
  have hmeasure : Measure.hausdorffMeasure (h : ℝ) (Metric.ball (0 : Uᗮ) u) =
      μ (Metric.ball 0 u) := by
    rw [← e.toIsometryEquiv.hausdorffMeasure_image (h : ℝ), hball]
  have hmu : μ (Metric.ball 0 u) = ENNReal.ofReal (u ^ (h : ℝ)) * ENNReal.ofReal M := by
    rw [Measure.addHaar_ball_of_pos μ _ hu, hdim, Real.rpow_natCast, ENNReal.ofReal_toReal hMfinite]
  have hσ : sphereMeasure (h + 1) (Metric.ball w u) = Measure.hausdorffMeasure (h : ℝ) S := by
    rw [sphereMeasure, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    simp [S]
  rw [hσ]
  calc
    _ ≤ Measure.hausdorffMeasure (h : ℝ) (inv '' (p '' S)) := measure_mono himage
    _ ≤ (3 : ℝ≥0∞) ^ (h : ℝ) * Measure.hausdorffMeasure (h : ℝ) (p '' S) := by
      exact hlip.hausdorffMeasure_image_le (Nat.cast_nonneg h)
    _ ≤ (3 : ℝ≥0∞) ^ (h : ℝ) * Measure.hausdorffMeasure (h : ℝ) (Metric.ball (0 : Uᗮ) u) :=
      mul_le_mul_of_nonneg_left (measure_mono hsmall) zero_le
    _ ≤ _ := by
      rw [hmeasure, hmu, ENNReal.rpow_natCast, ← ENNReal.ofReal_ofNat (n := 3),
        ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (3 : ℝ))]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (u ^ (h : ℝ))),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ h)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = 3 ^ h * M * u ^ (h : ℝ) := by ring
        _ ≤ _ := by gcongr; linarith


private theorem tail_mass_bound {n : ℕ} (μ : Measure (Space n)) (x : Space n)
    (f : Space n → ℝ) (hf : Measurable f) {T L p : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hdensity : Measure.map (radial x) μ =
      (sphereMeasure n).withDensity (fun v => ENNReal.ofReal (f v)))
    (hmoment : (∫⁻ v, ENNReal.ofReal (f v ^ p) ∂sphereMeasure n) ≤ ENNReal.ofReal L) :
    μ (radial x ⁻¹' {v | T < f v}) ≤ ENNReal.ofReal (L * T ^ (1 - p)) := by
  let E := {v | T < f v}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf
  have hc : 0 ≤ T ^ (1 - p) := Real.rpow_nonneg hT.le _
  rw [← Measure.map_apply (measurable_radial x) hE, hdensity,
    withDensity_apply _ hE]
  calc
    _ ≤ ∫⁻ v in E, ENNReal.ofReal (T ^ (1 - p)) * ENNReal.ofReal (f v ^ p) ∂sphereMeasure n := by
      apply setLIntegral_mono' hE
      intro v hv
      have hv' : T < f v := hv
      have hvpos : 0 < f v := hT.trans hv'
      rw [← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      calc
        f v = f v ^ (1 - p) * f v ^ p := by
          rw [← Real.rpow_add hvpos, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hT hv'.le (by linarith)) (Real.rpow_nonneg hvpos.le _)
    _ ≤ ∫⁻ v, ENNReal.ofReal (T ^ (1 - p)) * ENNReal.ofReal (f v ^ p) ∂sphereMeasure n :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm L,
        ENNReal.ofReal_mul hc]
      exact mul_le_mul_of_nonneg_left hmoment zero_le

private theorem bounded_density_cap {n : ℕ} (μ : Measure (Space n)) (x : Space n)
    (S : Set (Space n)) (f : Space n → ℝ) (hf : Measurable f) {T : ℝ}
    (hdensity : Measure.map (radial x) μ =
      (sphereMeasure n).withDensity (fun v => ENNReal.ofReal (f v)))
    (hgood : ∀ y ∈ S, f (radial x y) ≤ T) (w : Space n) (u : ℝ) :
    Measure.map (radial x) (μ.restrict S) (Metric.ball w u) ≤
      ENNReal.ofReal T * sphereMeasure n (Metric.ball w u) := by
  let W := Metric.ball w u
  let E := W ∩ {v | f v ≤ T}
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := hW.inter (measurableSet_le hf measurable_const)
  rw [map_radial_restrict_apply _ _ hW]
  calc
    _ ≤ μ (radial x ⁻¹' E) := measure_mono fun _ hy => ⟨hy.1, hgood _ hy.2⟩
    _ = ∫⁻ v in E, ENNReal.ofReal (f v) ∂sphereMeasure n := by
      rw [← Measure.map_apply (measurable_radial x) hE, hdensity, withDensity_apply _ hE]
    _ ≤ ∫⁻ _v in E, ENNReal.ofReal T ∂sphereMeasure n := by
      exact setLIntegral_mono' hE (fun _ hv => ENNReal.ofReal_le_ofReal hv.2)
    _ = ENNReal.ofReal T * sphereMeasure n E := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le

private theorem cutoff_exists {e A : ℝ} (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, A ≤ (scale N) ^ (e / 2) := by
  have hbase : 1 < (2 : ℝ) ^ (e / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop A
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlim
  refine ⟨N₀, fun N hN => ?_⟩
  simpa only [scale, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    mul_comm (N : ℝ)] using hN₀ N hN

private theorem integer_caps (h : ℕ) (ν ρ : Measure (Space (h+1)))
    (hν : Probability ν) (hρ : Probability ρ)
    (p L : ℝ) (hp : 1 < p) (hL : 0 < L) (hLp : UniformRadialLp ν ρ p L)
    (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ B : PairSet (h+1), MeasurableSet B ∧ B ⊆ ν.support ×ˢ ρ.support ∧
        (ν.prod ρ) B ≤ ENNReal.ofReal (C * (scale N) ^ (-e*(p-1)/2)) ∧
        bothCaps ν ρ ((ν.support ×ˢ ρ.support) \ B) h ((scale N)^e) (mesh N) := by
  change ν univ = 1 at hν
  change ρ univ = 1 at hρ
  let : IsProbabilityMeasure ν := ⟨hν⟩
  let : IsProbabilityMeasure ρ := ⟨hρ⟩
  obtain ⟨F, H, hF, hH, _, _, hforward, hreverse⟩ := hLp
  obtain ⟨A, hA, hcapvol⟩ := sphere_cap_volume h
  obtain ⟨N₀, hN₀⟩ := cutoff_exists (A := A) he
  refine ⟨2 * L, by positivity, N₀, ?_⟩
  intro N hN
  let T := (scale N) ^ (e / 2)
  have hscale : 0 < scale N := by unfold scale; positivity
  have hT : 0 < T := Real.rpow_pos_of_pos hscale _
  have hTlarge : A ≤ T := hN₀ N hN
  let S := ν.support ×ˢ ρ.support
  let high (f : Space (h+1) × Space (h+1) → ℝ) : PairSet (h+1) :=
    {z | T < f (z.1, radial z.1 z.2)}
  have hhigh (f : Space (h+1) × Space (h+1) → ℝ) (hf : Measurable f) :
      MeasurableSet (high f) :=
    measurableSet_lt measurable_const (hf.comp (measurable_fst.prodMk measurable_radial_pair))
  let Ef := high F
  let Er : PairSet (h+1) := Prod.swap ⁻¹' high H
  have hf : MeasurableSet Ef := hhigh F hF
  have hr : MeasurableSet Er := measurable_swap (hhigh H hH)
  have hs : MeasurableSet S :=
    ν.isClosed_support.measurableSet.prod ρ.isClosed_support.measurableSet
  let B := S ∩ (Ef ∪ Er)
  refine ⟨B, hs.inter (hf.union hr), inter_subset_left, ?_, ?_⟩
  · have hfib : (ν.prod ρ) Ef ≤ ENNReal.ofReal (L * T ^ (1 - p)) := by
      rw [Measure.prod_apply hf]
      calc
        _ ≤ ∫⁻ _x, ENNReal.ofReal (L * T ^ (1 - p)) ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
          exact tail_mass_bound ρ x (fun w => F (x,w))
            (hF.comp (measurable_const.prodMk measurable_id)) hT hp
            (hforward x hx).1 (hforward x hx).2
        _ = _ := by rw [lintegral_const, hν, mul_one]
    have hrib : (ν.prod ρ) Er ≤ ENNReal.ofReal (L * T ^ (1 - p)) := by
      rw [Measure.prod_apply_symm hr]
      calc
        _ ≤ ∫⁻ _y, ENNReal.ofReal (L * T ^ (1 - p)) ∂ρ := by
          apply lintegral_mono_ae
          filter_upwards [Measure.support_mem_ae (μ := ρ)] with y hy
          exact tail_mass_bound ν y (fun w => H (y,w))
            (hH.comp (measurable_const.prodMk measurable_id)) hT hp
            (hreverse y hy).1 (hreverse y hy).2
        _ = _ := by rw [lintegral_const, hρ, mul_one]
    calc
      _ ≤ (ν.prod ρ) (Ef ∪ Er) := measure_mono inter_subset_right
      _ ≤ (ν.prod ρ) Ef + (ν.prod ρ) Er := measure_union_le _ _
      _ ≤ ENNReal.ofReal (L * T ^ (1 - p)) + ENNReal.ofReal (L * T ^ (1 - p)) :=
        add_le_add hfib hrib
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        dsimp [T]
        rw [← Real.rpow_mul hscale.le]
        congr 1
        rw [show e / 2 * (1 - p) = -e * (p - 1) / 2 by ring]
        ring
  · have estimate (μ : Measure (Space (h+1))) (x : Space (h+1))
        (W : Set (Space (h+1))) (f : Space (h+1) → ℝ) (hf' : Measurable f)
        (hd : Measure.map (radial x) μ =
          (sphereMeasure (h+1)).withDensity (fun v => ENNReal.ofReal (f v)))
        (hg : ∀ y ∈ W, f (radial x y) ≤ T) :
        capBound (Measure.map (radial x) (μ.restrict W)) h ((scale N)^e) (mesh N) := by
      intro w hw u hu _ hu1
      refine (bounded_density_cap μ x W f hf' hd hg w u).trans ?_
      refine (mul_le_mul_of_nonneg_left (hcapvol w hw u hu hu1) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hT.le]
      apply ENNReal.ofReal_le_ofReal
      have hTT : T * T = (scale N) ^ e := by
        dsimp [T]
        rw [← Real.rpow_add hscale, show e / 2 + e / 2 = e by ring]
      rw [← hTT, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTlarge hT.le)
        (Real.rpow_nonneg hu.le _)
    constructor
    · filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
      refine estimate ρ x _ (fun w => F (x,w))
        (hF.comp (measurable_const.prodMk measurable_id)) (hforward x hx).1 ?_
      intro y hy
      change (x,y) ∈ S \ B at hy
      exact le_of_not_gt fun h => hy.2 ⟨hy.1, Or.inl h⟩
    · filter_upwards [Measure.support_mem_ae (μ := ρ)] with y hy
      refine estimate ν y _ (fun w => H (y,w))
        (hH.comp (measurable_const.prodMk measurable_id)) (hreverse y hy).1 ?_
      intro x hx
      change (x,y) ∈ S \ B at hx
      exact le_of_not_gt fun h => hx.2 ⟨hx.1, Or.inr h⟩

end FalconerPath

open FalconerPath

theorem solution :
    (∀ (h : ℕ), 1 ≤ h → ∀ (ν ρ : Measure (Space (h+1))),
      Probability ν → Probability ρ → HasBoundedSeparated ν ρ →
      ∀ p L : ℝ, 1 < p → 0 < L → UniformRadialLp ν ρ p L →
      ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ B : PairSet (h+1), MeasurableSet B ∧ B ⊆ ν.support ×ˢ ρ.support ∧
          (ν.prod ρ) B ≤ ENNReal.ofReal
            (C * (scale N) ^ (-e*(p-1)/2)) ∧
          bothCaps ν ρ ((ν.support ×ˢ ρ.support) \ B)
            h ((scale N)^e) (mesh N)) ∧
    (∀ (d m : ℕ), 1 ≤ m → m ≤ d →
      ∀ P : Space d →L[ℝ] Space m, OrthogonalSurjection P →
      ∀ ν ρ : Measure (Space d), Probability ν → Probability ρ →
        HasBoundedSeparated ν ρ →
        HasBoundedSeparated (Measure.map P ν) (Measure.map P ρ) →
        ∃ C : ℝ, 0 < C ∧ ∀ (G : PairSet m) (q K δ : ℝ),
          MeasurableSet G → 0 ≤ q → 0 < K → 0 < δ → δ ≤ 1 →
          bothCaps (Measure.map P ν) (Measure.map P ρ) G q K δ →
          bothCaps ν ρ ((fun z : Space d × Space d => (P z.1,P z.2)) ⁻¹' G)
            q (C * K * (1+C)^q) δ) := by
  constructor
  · intro h _ ν ρ hν hρ _ p L hp hL hLp e he
    exact FalconerPath.integer_caps h ν ρ hν hρ p L hp hL hLp e he
  · intro d m _ _ P _ ν ρ _ _ hsep hpsep
    exact FalconerPath.lift_both_caps P ν ρ hsep hpsep
