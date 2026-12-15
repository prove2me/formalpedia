-- Prove2me | solution 1 for GarberOLO.Alg3.dist_recursion
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:40:06.442052+00:00
-- url     : https://prove2.me/submissions/7a3b38ed-5b90-4e12-85b0-af4c4de2236c

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GarberOLO_Alg3_Setting
import Definitions.hex_cc.hex_0f.Def_GarberOLO_Alg3_IsApproxOracle
import Definitions.hex_9c.hex_0c.Def_GarberOLO_Alg3_IsOptimalSelector
import Definitions.hex_86.hex_a5.Def_GarberOLO_Alg3_alg3Y
import Definitions.hex_58.hex_64.Def_GarberOLO_Alg3_alg3Call
import Definitions.hex_da.hex_44.Def_GarberOLO_Alg3_alg2Terminates
import Definitions.hex_af.hex_9d.Def_GarberOLO_Alg3_alg2Iter
import Definitions.hex_04.hex_0e.Def_GarberOLO_Alg3_Nprescribed
import Definitions.hex_01.hex_34.Def_GarberOLO_Alg3_sepOrDec

open scoped RealInnerProductSpace Pointwise
open GarberOLO.Alg3

namespace GarberOLO.Alg3.Aux
variable {d : ℕ}

lemma inner_nonneg' (a b : EuclideanSpace ℝ (Fin d)) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ⟪a, b⟫ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg (fun i _ => by simpa [mul_comm] using mul_nonneg (ha i) (hb i))

lemma cPlus_apply (c : EuclideanSpace ℝ (Fin d)) (i : Fin d) : cPlus c i = max (c i) 0 := rfl
lemma cMinus_apply (c : EuclideanSpace ℝ (Fin d)) (i : Fin d) : cMinus c i = min (c i) 0 := rfl

lemma inner_pm (c : EuclideanSpace ℝ (Fin d)) : ⟪cPlus c, cMinus c⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [cPlus_apply, cMinus_apply]
  rcases le_total (c i) 0 with h | h
  · simp [h]
  · simp [h]

lemma c_eq (c : EuclideanSpace ℝ (Fin d)) : c = cPlus c + cMinus c := by
  ext i
  simp only [PiLp.add_apply, cPlus_apply, cMinus_apply]
  rcases le_total (c i) 0 with h | h
  · simp [h]
  · simp [h]

lemma unitDir_inner_self (n : EuclideanSpace ℝ (Fin d)) : ⟪unitDir n, n⟫ = ‖n‖ := by
  unfold unitDir
  split_ifs with h
  · simp [h]
  · rw [inner_smul_left, real_inner_self_eq_norm_sq]
    have : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp
    field_simp

lemma unitDir_inner_orth (n p : EuclideanSpace ℝ (Fin d)) (h0 : ⟪n, p⟫ = 0) :
    ⟪unitDir n, p⟫ = 0 := by
  unfold unitDir
  split_ifs with h
  · simp
  · rw [inner_smul_left, h0]; simp

lemma ext_le {S : Setting d} {OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hOK : IsApproxOracle S OK) (c : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d))
    (hz : z ∈ S.α • S.K) : ⟪(extOracle S OK c).1, c⟫ ≤ ⟪z, c⟫ := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hpn := inner_pm c
  have hnp : ⟪cMinus c, cPlus c⟫ = 0 := by rw [real_inner_comm]; exact hpn
  have hxn : 0 ≤ ‖cMinus c‖ := norm_nonneg _
  have hx_nonneg : ∀ i, 0 ≤ x i := S.K_nonneg x hx
  have hp_nonneg : ∀ i, 0 ≤ cPlus c i := fun i => by rw [cPlus_apply]; exact le_max_right _ _
  have hn_nonpos : ∀ i, 0 ≤ -cMinus c i := fun i => by
    rw [cMinus_apply]; have := min_le_right (c i) 0; linarith
  have hxR : ‖x‖ ≤ S.R := S.K_norm_le x hx
  have hxn' : |⟪x, cMinus c⟫| ≤ S.R * ‖cMinus c‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxR hxn)
  have hxp' : |⟪x, cPlus c⟫| ≤ S.R * ‖cPlus c‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg _))
  have hxp0 : 0 ≤ ⟪x, cPlus c⟫ := inner_nonneg' _ _ hx_nonneg hp_nonneg
  have hcsplit : ∀ u : EuclideanSpace ℝ (Fin d), ⟪u, c⟫ = ⟪u, cPlus c⟫ + ⟪u, cMinus c⟫ := by
    intro u
    conv_lhs => rw [c_eq c]
    rw [inner_add_right]
  have hzc : ⟪S.α • x, c⟫ = S.α * ⟪x, cPlus c⟫ + S.α * ⟪x, cMinus c⟫ := by
    rw [real_inner_smul_left, hcsplit x]; ring
  rw [hzc]
  unfold extOracle
  split_ifs with hα
  · -- α ≥ 1
    set O := OK (cPlus c) with hO
    obtain ⟨hOK1, hOK2, -⟩ := hOK (cPlus c) hp_nonneg
    have h1 := hOK2 hα x hx
    have hOn : ⟪O, cMinus c⟫ ≤ 0 := by
      have := inner_nonneg' O (-cMinus c) (S.K_nonneg O hOK1) hn_nonpos
      rw [inner_neg_right] at this; linarith
    have hv : ⟪O - (S.α * S.R) • unitDir (cMinus c), c⟫
        = ⟪O, cPlus c⟫ + ⟪O, cMinus c⟫ - S.α * S.R * ‖cMinus c‖ := by
      rw [inner_sub_left, real_inner_smul_left, hcsplit (unitDir (cMinus c)),
        unitDir_inner_orth _ _ hnp, unitDir_inner_self, hcsplit O]; ring
    rw [hv]
    have := (abs_le.mp hxn').1
    nlinarith [S.α_pos]
  · -- α < 1
    have hα' : S.α < 1 := not_le.mp hα
    set O := OK (-cMinus c) with hO
    have hneg : ∀ i, 0 ≤ (-cMinus c) i := fun i => by simpa using hn_nonpos i
    obtain ⟨hOK1, -, hOK3⟩ := hOK (-cMinus c) hneg
    have h1 := hOK3 hα' x hx
    rw [inner_neg_right, inner_neg_right] at h1
    have hOR : ‖O‖ ≤ S.R := S.K_norm_le O hOK1
    have hOp : ⟪O, cPlus c⟫ ≤ S.R * ‖cPlus c‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hOR (norm_nonneg _)))
    have hpn' : ⟪cPlus c, cMinus c⟫ = 0 := hpn
    have hv : ⟪O - S.R • unitDir (cPlus c), c⟫
        = ⟪O, cPlus c⟫ + ⟪O, cMinus c⟫ - S.R * ‖cPlus c‖ := by
      rw [inner_sub_left, real_inner_smul_left, hcsplit (unitDir (cPlus c)),
        unitDir_inner_orth _ _ hpn', unitDir_inner_self, hcsplit O]; ring
    rw [hv]
    nlinarith [S.α_pos]

/-- the convex hull -/
lemma hull_sep {S : Setting d} {OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hOK : IsApproxOracle S OK) (x w : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (h : ε ≤ ⟪x - (extOracle S OK (-w)).1, w⟫) :
    ∀ z ∈ convexHull ℝ (S.α • S.K), ε ≤ ⟪x - z, w⟫ := by
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | ε ≤ ⟪x - z, w⟫} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_setOf_eq] at *
    have : ⟪x - (s • a + t • b), w⟫ = s * ⟪x - a, w⟫ + t * ⟪x - b, w⟫ := by
      have : x - (s • a + t • b) = s • (x - a) + t • (x - b) := by
        have : x = (s + t) • x := by rw [hst, one_smul]
        conv_lhs => rw [this]
        simp only [smul_sub, add_smul]; abel
      rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [this]
    have e1 : ε = (s + t) * ε := by rw [hst]; ring
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ha), mul_nonneg ht (sub_nonneg.mpr hb)]
  have hsub : S.α • S.K ⊆ {z : EuclideanSpace ℝ (Fin d) | ε ≤ ⟪x - z, w⟫} := by
    intro z hz
    have := ext_le hOK (-w) z hz
    rw [inner_neg_right, inner_neg_right] at this
    simp only [Set.mem_setOf_eq, inner_sub_left]
    rw [inner_sub_left] at h
    linarith
  exact fun z hz => convexHull_min hsub hconv hz

lemma hull_info {S : Setting d} {OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hOK : IsApproxOracle S OK) :
    (convexHull ℝ (S.α • S.K)).Nonempty ∧
      ∀ z ∈ convexHull ℝ (S.α • S.K), ‖z‖ ≤ S.α * S.R := by
  have hne : S.K.Nonempty := ⟨OK 0, (hOK 0 (fun i => le_refl _)).1⟩
  refine ⟨convexHull_nonempty_iff.mpr (hne.smul_set), ?_⟩
  have hsub : S.α • S.K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (S.α * S.R) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos S.α_pos]
    exact mul_le_mul_of_nonneg_left (S.K_norm_le x hx) S.α_pos.le
  intro z hz
  have := convexHull_min hsub (convex_closedBall _ _) hz
  simpa using this

/-- one separation step decreases dist² by ε² -/
lemma step_dec {S : Setting d} {OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hOK : IsApproxOracle S OK) (x w : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (hw : ‖w‖ ≤ 1) (h : ∀ z ∈ convexHull ℝ (S.α • S.K), ε ≤ ⟪x - z, w⟫) (hε : 0 < ε) :
    Metric.infDist (x - ε • w) (convexHull ℝ (S.α • S.K)) ^ 2 ≤
      Metric.infDist x (convexHull ℝ (S.α • S.K)) ^ 2 - ε ^ 2 := by
  obtain ⟨hne, -⟩ := hull_info hOK
  set D' := Metric.infDist (x - ε • w) (convexHull ℝ (S.α • S.K)) with hD'
  have h0 : 0 ≤ D' := Metric.infDist_nonneg
  have key : ∀ z ∈ convexHull ℝ (S.α • S.K), D' ^ 2 + ε ^ 2 ≤ dist x z ^ 2 := by
    intro z hz
    have h1 : D' ≤ dist (x - ε • w) z := Metric.infDist_le_dist_of_mem hz
    have h2 : D' ^ 2 ≤ dist (x - ε • w) z ^ 2 := pow_le_pow_left₀ h0 h1 2
    have hxz := h z hz
    have e : dist (x - ε • w) z ^ 2 = dist x z ^ 2 - 2 * ε * ⟪x - z, w⟫ + ε ^ 2 * ‖w‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have : x - ε • w - z = (x - z) - ε • w := by abel
      rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      ring
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    nlinarith [mul_le_mul_of_nonneg_left hxz hε.le, mul_le_mul_of_nonneg_left hw2 (sq_nonneg ε)]
  have hm : Real.sqrt (D' ^ 2 + ε ^ 2) ≤ Metric.infDist x (convexHull ℝ (S.α • S.K)) := by
    rw [Metric.le_infDist hne]
    intro z hz
    calc Real.sqrt (D' ^ 2 + ε ^ 2) ≤ Real.sqrt (dist x z ^ 2) :=
          Real.sqrt_le_sqrt (key z hz)
      _ = dist x z := Real.sqrt_sq dist_nonneg
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rw [Real.sq_sqrt (by positivity)] at this
  linarith

lemma isSep_spec {S : Setting d} {OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (N : ℕ)
    (h : (sepOrDec S OK x ε N).isSep = true) :
    ε ≤ ⟪x - (extOracle S OK (-(sepOrDec S OK x ε N).w)).1, (sepOrDec S OK x ε N).w⟫ ∧
      ‖(sepOrDec S OK x ε N).w‖ ≤ 1 := by
  classical
  unfold sepOrDec at *
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2

lemma proj_dec {S : Setting d} {OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hOK : IsApproxOracle S OK) (y : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist ((max 1 (‖y‖ / (S.α * S.R)))⁻¹ • y) (convexHull ℝ (S.α • S.K)) ≤
      Metric.infDist y (convexHull ℝ (S.α • S.K)) := by
  obtain ⟨hne, hb⟩ := hull_info hOK
  rw [Metric.le_infDist hne]
  intro z hz
  refine (Metric.infDist_le_dist_of_mem hz).trans ?_
  have hr : 0 < S.α * S.R := mul_pos S.α_pos S.R_pos
  have hzb := hb z hz
  set r := S.α * S.R with hr_def
  rcases le_or_gt (‖y‖ / r) 1 with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h.le]
    have hy : r < ‖y‖ := by rwa [lt_div_iff₀ hr, one_mul] at h
    have hy0 : 0 < ‖y‖ := hr.trans hy
    set s := (‖y‖ / r)⁻¹ with hs
    have hs1 : s * ‖y‖ = r := by rw [hs]; field_simp
    have hs0 : 0 < s := by positivity
    have hs2 : s < 1 := by
      rw [hs]; exact inv_lt_one_of_one_lt₀ h
    rw [dist_eq_norm, dist_eq_norm]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs0,
      real_inner_smul_left]
    have hyz : ⟪y, z⟫ ≤ ‖y‖ * ‖z‖ := real_inner_le_norm _ _
    have : ‖y‖ * ‖z‖ ≤ ‖y‖ * r := mul_le_mul_of_nonneg_left hzb hy0.le
    have key : 0 ≤ (1 - s) * ((1 + s) * ‖y‖ ^ 2 - 2 * ⟪y, z⟫) := by
      apply mul_nonneg (by linarith)
      nlinarith
    nlinarith

end GarberOLO.Alg3.Aux

open GarberOLO.Alg3.Aux in
lemma alg2_dec {d : ℕ} (S : Setting d)
    (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hOK : IsApproxOracle S OK)
    (sel : (N : ℕ) → EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → ℝ)
    (c ε : ℝ) (hε : 0 < ε) (y : EuclideanSpace ℝ (Fin d)) :
    alg2Terminates S OK c ε y ∧
    Metric.infDist (alg2 S OK sel c ε y).yt (convexHull ℝ (S.α • S.K)) ^ 2 ≤
      Metric.infDist y (convexHull ℝ (S.α • S.K)) ^ 2 -
        (((alg2 S OK sel c ε y).loops : ℝ) - 1) * ε ^ 2 := by
  classical
  set D : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Metric.infDist x (convexHull ℝ (S.α • S.K))
    with hD
  have hD0 : ∀ x, 0 ≤ D x := fun x => Metric.infDist_nonneg
  have h0 : D (alg2Iter S OK c ε y 0) ≤ D y := proj_dec hOK y
  have h02 : D (alg2Iter S OK c ε y 0) ^ 2 ≤ D y ^ 2 := pow_le_pow_left₀ (hD0 _) h0 2
  -- key: while separating, dist² decreases
  have hstep : ∀ i, (sepOrDec S OK (alg2Iter S OK c ε y i) ε
      (Nprescribed S c ε (alg2Iter S OK c ε y i))).isSep = true →
      D (alg2Iter S OK c ε y (i + 1)) ^ 2 ≤ D (alg2Iter S OK c ε y i) ^ 2 - ε ^ 2 := by
    intro i hi
    have e : alg2Iter S OK c ε y (i + 1) = alg2Iter S OK c ε y i -
        ε • (sepOrDec S OK (alg2Iter S OK c ε y i) ε
          (Nprescribed S c ε (alg2Iter S OK c ε y i))).w := by
      simp only [alg2Iter, hi, if_true]
    rw [e]
    obtain ⟨h1, h2⟩ := isSep_spec _ _ _ hi
    exact step_dec hOK _ _ _ h2 (hull_sep hOK _ _ _ h1) hε
  have hterm : alg2Terminates S OK c ε y := by
    by_contra hnt
    unfold alg2Terminates at hnt
    push_neg at hnt
    have hall : ∀ i, D (alg2Iter S OK c ε y i) ^ 2 ≤ D y ^ 2 - (i : ℝ) * ε ^ 2 := by
      intro i
      induction i with
      | zero => simpa using h02
      | succ n ih =>
        have := hstep n (by simpa using hnt n)
        push_cast
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt (D y ^ 2 / ε ^ 2)
    have := hall n
    have h3 : D y ^ 2 < n * ε ^ 2 := by
      rwa [div_lt_iff₀ (by positivity)] at hn
    nlinarith [sq_nonneg (D (alg2Iter S OK c ε y n))]
  refine ⟨hterm, ?_⟩
  have hex : ∃ i : ℕ, (sepOrDec S OK (alg2Iter S OK c ε y i) ε
      (Nprescribed S c ε (alg2Iter S OK c ε y i))).isSep = false := hterm
  have hk : alg2 S OK sel c ε y =
    { N := Nprescribed S c ε (alg2Iter S OK c ε y (Nat.find hex))
      yt := alg2Iter S OK c ε y (Nat.find hex)
      vs := (sepOrDec S OK (alg2Iter S OK c ε y (Nat.find hex)) ε
        (Nprescribed S c ε (alg2Iter S OK c ε y (Nat.find hex)))).vs
      a := sel (Nprescribed S c ε (alg2Iter S OK c ε y (Nat.find hex)))
        (alg2Iter S OK c ε y (Nat.find hex))
        (fun j => ((sepOrDec S OK (alg2Iter S OK c ε y (Nat.find hex)) ε
          (Nprescribed S c ε (alg2Iter S OK c ε y (Nat.find hex)))).vs j).1)
      loops := Nat.find hex + 1
      calls := ∑ i ∈ Finset.range (Nat.find hex + 1),
        (sepOrDec S OK (alg2Iter S OK c ε y i) ε (Nprescribed S c ε (alg2Iter S OK c ε y i))).calls } := by
    unfold alg2
    rw [dif_pos hex]
  rw [hk]
  show D (alg2Iter S OK c ε y (Nat.find hex)) ^ 2 ≤ D y ^ 2 - (((Nat.find hex + 1 : ℕ) : ℝ) - 1) * ε ^ 2
  have hall : ∀ i, i ≤ Nat.find hex → D (alg2Iter S OK c ε y i) ^ 2 ≤ D y ^ 2 - (i : ℝ) * ε ^ 2 := by
    intro i
    induction i with
    | zero => intro _; simpa using h02
    | succ n ih =>
      intro hn
      have hlt : n < Nat.find hex := hn
      have hs : (sepOrDec S OK (alg2Iter S OK c ε y n) ε
          (Nprescribed S c ε (alg2Iter S OK c ε y n))).isSep = true := by
        have := Nat.find_min hex hlt
        simpa using this
      have := hstep n hs
      have := ih hlt.le
      push_cast
      nlinarith
  have := hall _ le_rfl
  push_cast
  simpa using this

theorem solution :
    ∀ (c : ℝ), 0 < c →
    ∀ {d : ℕ} (S : Setting d) (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsApproxOracle S OK →
      ∀ (sel : (N : ℕ) → EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → ℝ),
      IsOptimalSelector sel →
      ∀ (s₁ : EuclideanSpace ℝ (Fin d)), s₁ ∈ S.K →
      ∀ (η ε : ℝ), 0 < η → 0 < ε → ε ≤ (S.α + 2) * S.R →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ (f : ℕ → EuclideanSpace ℝ (Fin d)), (∀ t ∈ Finset.Icc 1 T, f t ∈ S.Fset) →
      ∀ t ∈ Finset.Icc 1 T,
        Metric.infDist (alg3Y S OK sel c s₁ η ε f (t + 1)) (convexHull ℝ (S.α • S.K)) ^ 2 ≤
          Metric.infDist (alg3Y S OK sel c s₁ η ε f t) (convexHull ℝ (S.α • S.K)) ^ 2 +
            2 * η * S.F * Metric.infDist (alg3Y S OK sel c s₁ η ε f t) (convexHull ℝ (S.α • S.K)) +
            η ^ 2 * S.F ^ 2 - ((alg3Call S OK sel c s₁ η ε f t).loops : ℝ) * ε ^ 2 + ε ^ 2 := by
  intro c hc d S OK hOK sel hsel s₁ hs₁ η ε hη hε hεR T hT f hf t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hft := S.Fset_norm_le _ (hf t ht)
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  set u := alg3Input S OK sel c s₁ η ε f (t' + 1) with hu
  have hY : alg3Y S OK sel c s₁ η ε f (t' + 1 + 1) = (alg3Call S OK sel c s₁ η ε f (t' + 1)).yt := by
    simp only [alg3Call, alg3Input, alg3Y]
  obtain ⟨-, hdec⟩ := alg2_dec S OK hOK sel c ε hε u
  rw [hY]
  have hdu : dist u (alg3Y S OK sel c s₁ η ε f (t' + 1)) ≤ η * S.F := by
    rw [hu]; unfold alg3Input
    split_ifs
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left hft hη.le
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left hft hη.le
  have hlip := Metric.infDist_le_infDist_add_dist (x := u)
    (y := alg3Y S OK sel c s₁ η ε f (t' + 1)) (s := convexHull ℝ (S.α • S.K))
  have h0 := Metric.infDist_nonneg (x := alg3Y S OK sel c s₁ η ε f (t' + 1))
    (s := convexHull ℝ (S.α • S.K))
  have h0u := Metric.infDist_nonneg (x := u) (s := convexHull ℝ (S.α • S.K))
  have hb : Metric.infDist u (convexHull ℝ (S.α • S.K)) ≤
      Metric.infDist (alg3Y S OK sel c s₁ η ε f (t' + 1)) (convexHull ℝ (S.α • S.K)) + η * S.F :=
    hlip.trans (by linarith)
  have hsq := pow_le_pow_left₀ h0u hb 2
  show _ ≤ _ + _ + _ - ((alg3Call S OK sel c s₁ η ε f (t' + 1)).loops : ℝ) * ε ^ 2 + ε ^ 2
  have hc' : alg3Call S OK sel c s₁ η ε f (t' + 1) = alg2 S OK sel c ε u := rfl
  rw [hc'] at *
  nlinarith
