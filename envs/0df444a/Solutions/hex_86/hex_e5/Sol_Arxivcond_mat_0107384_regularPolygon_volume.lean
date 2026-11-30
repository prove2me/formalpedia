-- Prove2me | solution 1 for Arxivcond_mat_0107384.regularPolygon_volume
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:54:35.172804+00:00
-- url     : https://prove2.me/submissions/a584ac1a-630b-4cdc-8157-040e45d0b833

import Mathlib
import Definitions.hex_13.hex_19.Def_Arxivcond_mat_0107384_Basic
open MeasureTheory Set Arxivcond_mat_0107384 Real

/-- closed / open standard simplex in ℝ × ℝ -/
def Dc : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
def Do : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma Do_eq : Do = regionBetween (fun _ => (0:ℝ)) (fun x => 1 - x) (Ioo 0 1) := by
  ext ⟨x, y⟩; simp only [Do, regionBetween, mem_ofPred_eq, mem_Ioo]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, by linarith⟩

lemma int_one_sub : ∫ x in Ioo (0:ℝ) 1, ((fun x : ℝ => 1 - x) - fun _ : ℝ => (0:ℝ)) x = 1 / 2 := by
  simp only [Pi.sub_apply, sub_zero]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp; norm_num

lemma vol_Do : volume Do = ENNReal.ofReal (1 / 2) := by
  rw [Do_eq, Measure.volume_eq_prod, volume_regionBetween_eq_integral, int_one_sub]
  · exact integrableOn_const (by simp)
  · exact (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx; linarith [hx.2]

lemma vol_Dc : volume Dc = ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet Dc := by
    apply MeasurableSet.inter (measurableSet_le measurable_const measurable_fst)
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Dc) = (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]
      have : Prod.mk x ⁻¹' Dc = Icc 0 (1 - x) := by
        ext y; simp only [Dc, mem_preimage, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨_, h2, h3⟩; exact ⟨h2, by linarith⟩
        · rintro ⟨h2, h3⟩; exact ⟨hx.1, h2, by linarith⟩
      rw [this, Real.volume_Icc]; congr 1; ring
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' Dc = ∅ := by
        ext y; simp only [Dc, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioo]
    have := int_one_sub; simpa using this
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; simp only [Pi.zero_apply]; linarith [hx.2]


/-- the affine map `(s,t) ↦ c + s • u + t • w` -/
def affMap (c u w : Plane) (p : ℝ × ℝ) : Plane := c + p.1 • u + p.2 • w

lemma vol_affMap_image (c u w : Plane) (D : Set (ℝ × ℝ)) :
    volume (affMap c u w '' D) = ENNReal.ofReal |u 0 * w 1 - w 0 * u 1| * volume D := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, w 0; u 1, w 1]
  set M := Matrix.toLin' A
  have hcomp : affMap c u w '' D =
      (fun x => c + x) '' ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ''
        (M '' (MeasurableEquiv.finTwoArrow.symm '' D))) := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro p _
    simp only [affMap]
    rw [add_assoc]; congr 1
    ext i; fin_cases i <;>
      simp [M, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        MeasurableEquiv.finTwoArrow, finTwoArrowEquiv] <;> ring
  rw [hcomp, Set.image_add_left, measure_preimage_add, MeasurableEquiv.image_eq_preimage_symm,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv,
    MeasureTheory.Measure.addHaar_image_linearMap, MeasurableEquiv.image_symm,
    (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv]
  congr 2
  simp [M, A, LinearMap.det_toLin', Matrix.det_fin_two]

lemma sum_cos_sin_zero (θ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.range n, Real.cos (θ + 2 * π * j / n)) = 0 ∧
    (∑ j ∈ Finset.range n, Real.sin (θ + 2 * π * j / n)) = 0 := by
  set h := 2 * π / n with hh
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hs : Real.sin (h / 2) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · rw [hh]; positivity
    · rw [hh]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hnh : (n : ℝ) * h = 2 * π := by rw [hh]; field_simp
  have eq : ∀ j : ℕ, θ + 2 * π * j / n = θ + j * h := fun j => by rw [hh]; ring
  simp only [eq]
  constructor
  · have tel : ∀ j : ℕ, Real.cos (θ + j * h) =
        (Real.sin (θ + (j + 1 : ℕ) * h - h / 2) - Real.sin (θ + j * h - h / 2)) / (2 * Real.sin (h / 2)) := by
      intro j
      rw [eq_div_iff (by simpa using hs)]
      push_cast
      have : θ + ((j:ℝ) + 1) * h - h / 2 = (θ + j * h) + h / 2 := by ring
      rw [this, show θ + (j:ℝ) * h - h / 2 = (θ + j * h) - h / 2 by ring, Real.sin_add, Real.sin_sub]
      ring
    simp only [tel, ← Finset.sum_div]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.sin (θ + j * h - h / 2))]
    have : θ + (n : ℝ) * h - h / 2 = (θ - h / 2) + ((1 : ℤ) : ℝ) * (2 * π) := by rw [hnh]; push_cast; ring
    simp [this]
  · have tel : ∀ j : ℕ, Real.sin (θ + j * h) =
        (Real.cos (θ + j * h - h / 2) - Real.cos (θ + (j + 1 : ℕ) * h - h / 2)) / (2 * Real.sin (h / 2)) := by
      intro j
      rw [eq_div_iff (by simpa using hs)]
      push_cast
      have : θ + ((j:ℝ) + 1) * h - h / 2 = (θ + j * h) + h / 2 := by ring
      rw [this, show θ + (j:ℝ) * h - h / 2 = (θ + j * h) - h / 2 by ring, Real.cos_add, Real.cos_sub]
      ring
    simp only [tel, ← Finset.sum_div]
    rw [show (∑ j ∈ Finset.range n, (Real.cos (θ + j * h - h / 2) - Real.cos (θ + (j + 1 : ℕ) * h - h / 2)))
        = -(∑ j ∈ Finset.range n, (Real.cos (θ + (j + 1 : ℕ) * h - h / 2) - Real.cos (θ + j * h - h / 2))) by
          rw [← Finset.sum_neg_distrib]; congr 1; ext; ring]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.cos (θ + j * h - h / 2))]
    have : θ + (n : ℝ) * h - h / 2 = (θ - h / 2) + ((1 : ℤ) : ℝ) * (2 * π) := by rw [hnh]; push_cast; ring
    simp [this]

lemma centre_mem (c : Plane) (θ r : ℝ) (n : ℕ) (hn : 2 ≤ n) : c ∈ regularPolygon n c r θ := by
  obtain ⟨h1, h2⟩ := sum_cos_sin_zero θ n hn
  have hnpos : (0 : ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
  have key : (∑ k : Fin n, (1 / (n : ℝ)) • polygonVertex n c r θ k) = c := by
    ext i
    fin_cases i
    · simp [polygonVertex, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (θ + 2 * π * j / n)) n, h1]
      field_simp; ring
    · simp [polygonVertex, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin (θ + 2 * π * j / n)) n, h2]
      field_simp; ring
  have hm := (convex_convexHull ℝ (Set.range (polygonVertex n c r θ))).sum_mem
    (t := Finset.univ) (w := fun _ => 1 / (n : ℝ)) (z := polygonVertex n c r θ)
    (fun _ _ => by positivity) (by simp; field_simp) (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
  rw [key] at hm; exact hm

lemma vertex_int (c : Plane) (θ r : ℝ) (n : ℕ) (hn : 0 < n) (m : ℤ) :
    ∃ k : Fin n, polygonVertex n c r θ k =
      c + r • !₂[Real.cos (θ + m * (2 * π / n)), Real.sin (θ + m * (2 * π / n))] := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hnz
  have h1 : m % (n : ℤ) < n := Int.emod_lt_of_pos m (by exact_mod_cast hn)
  refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, ?_⟩
  have hk : (((m % (n : ℤ)).toNat : ℕ) : ℝ) = ((m % (n : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hdiv : m % (n : ℤ) = m - n * (m / n) := by rw [Int.emod_def]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ang : θ + 2 * π * (((m % (n : ℤ)).toNat : ℕ) : ℝ) / n =
      θ + m * (2 * π / n) - ((m / (n : ℤ) : ℤ) : ℝ) * (2 * π) := by
    rw [hk, hdiv]; push_cast; field_simp; ring
  simp only [polygonVertex, ang, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

lemma trig_e1 (a β : ℝ) : Real.sin (2 * a - β) + Real.sin β = 2 * Real.sin a * Real.cos (a - β) := by
  rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sub]
  linear_combination (-2 * Real.sin β) * Real.sin_sq_add_cos_sq a

lemma trig_cos (ρ α β h : ℝ) : ρ * Real.cos (α + β) * Real.sin h =
    ρ * Real.sin (h - β) * Real.cos α + ρ * Real.sin β * Real.cos (α + h) := by
  rw [Real.cos_add, Real.cos_add, Real.sin_sub]; ring

lemma trig_sin (ρ α β h : ℝ) : ρ * Real.sin (α + β) * Real.sin h =
    ρ * Real.sin (h - β) * Real.sin α + ρ * Real.sin β * Real.sin (α + h) := by
  rw [Real.sin_add, Real.sin_add, Real.sin_sub]; ring


lemma cos_bound (n : ℕ) (hn : 3 ≤ n) (z : ℤ) :
    Real.cos ((2 * z - 1) * (π / n)) ≤ Real.cos (π / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set a := π / n with ha
  have hapos : 0 < a := by positivity
  have hna : (n : ℝ) * a = π := by rw [ha]; field_simp
  have hnz : (n : ℤ) ≠ 0 := by omega
  set z' := z % (n : ℤ)
  set q := z / (n : ℤ)
  have hz : z = z' + n * q := (Int.emod_add_mul_ediv z n).symm
  have hz0 : 0 ≤ z' := Int.emod_nonneg z hnz
  have hz1 : z' < n := Int.emod_lt_of_pos z (by omega)
  have e : (2 * (z : ℝ) - 1) * a = (2 * (z' : ℝ) - 1) * a + (q : ℝ) * (2 * π) := by
    rw [hz]; push_cast; rw [← hna]; ring
  rw [e, Real.cos_add_int_mul_two_pi]
  rcases (show z' = 0 ∨ 1 ≤ z' by omega) with h0 | h1
  · rw [h0]; simp [Real.cos_neg]
  · have h1' : (1 : ℝ) ≤ z' := by exact_mod_cast h1
    have h2' : (z' : ℝ) ≤ n - 1 := by
      have : z' ≤ (n : ℤ) - 1 := by omega
      exact_mod_cast this
    set x := (2 * (z' : ℝ) - 1) * a
    have hxa : a ≤ x := by simp only [x]; nlinarith
    have hxb : x ≤ 2 * π - 3 * a := by simp only [x]; rw [← hna]; nlinarith
    by_cases hxp : x ≤ π
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hapos.le hxp hxa
    · rw [← Real.cos_two_pi_sub]
      apply Real.cos_le_cos_of_nonneg_of_le_pi hapos.le (by linarith) (by linarith)

/-- half-plane bound for the polygon -/
lemma polygon_halfplane (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 ≤ r) (i : ℤ) :
    ∀ x ∈ regularPolygon n c r θ,
      (x 0 - c 0) * Real.cos (θ + (2 * i + 1) * (π / n)) +
        (x 1 - c 1) * Real.sin (θ + (2 * i + 1) * (π / n)) ≤ r * Real.cos (π / n) := by
  set μ := θ + (2 * i + 1) * (π / n)
  have hlin : IsLinearMap ℝ (fun x : Plane => x 0 * Real.cos μ + x 1 * Real.sin μ) :=
    ⟨fun x y => by simp; ring, fun k x => by simp; ring⟩
  have hconv := convex_halfSpace_le hlin (r * Real.cos (π / n) + c 0 * Real.cos μ + c 1 * Real.sin μ)
  have hsub : regularPolygon n c r θ ⊆
      {x : Plane | x 0 * Real.cos μ + x 1 * Real.sin μ ≤
        r * Real.cos (π / n) + c 0 * Real.cos μ + c 1 * Real.sin μ} := by
    apply convexHull_min _ hconv
    rintro _ ⟨k, rfl⟩
    simp only [mem_ofPred_eq, polygonVertex]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    have hn' : (n : ℝ) ≠ 0 := by have : (3:ℝ) ≤ n := by exact_mod_cast hn
                                 positivity
    have key : Real.cos (θ + 2 * π * (k : ℕ) / n) * Real.cos μ + Real.sin (θ + 2 * π * (k : ℕ) / n) * Real.sin μ
        = Real.cos ((2 * ((k : ℕ) - i : ℤ) - 1) * (π / n)) := by
      rw [← Real.cos_sub]; congr 1; simp only [μ]; push_cast; field_simp; ring
    have hb := cos_bound n hn ((k : ℕ) - i)
    nlinarith [hb, key]
  intro x hx
  have := hsub hx
  simp only [mem_ofPred_eq] at this
  linarith

/-- the `j`-th triangle edge vectors -/
noncomputable def uvec (r θ : ℝ) (n j : ℕ) : Plane :=
  r • !₂[Real.cos (θ + j * (2 * π / n)), Real.sin (θ + j * (2 * π / n))]
noncomputable def wvec (r θ : ℝ) (n j : ℕ) : Plane :=
  r • !₂[Real.cos (θ + j * (2 * π / n) + 2 * π / n), Real.sin (θ + j * (2 * π / n) + 2 * π / n)]

lemma Tc_subset (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (j : ℕ) :
    affMap c (uvec r θ n j) (wvec r θ n j) '' Dc ⊆ regularPolygon n c r θ := by
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
  obtain ⟨k, hk⟩ := vertex_int c θ r n (by omega) j
  obtain ⟨k', hk'⟩ := vertex_int c θ r n (by omega) (j + 1)
  have hmem := (convex_convexHull ℝ (Set.range (polygonVertex n c r θ))).sum_mem
    (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![c, polygonVertex n c r θ k, polygonVertex n c r θ k'])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i
        · exact centre_mem c θ r n (by omega)
        · exact subset_convexHull ℝ _ ⟨k, rfl⟩
        · exact subset_convexHull ℝ _ ⟨k', rfl⟩)
  unfold regularPolygon
  convert hmem using 1
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hk, hk', affMap, uvec, wvec]
  have e : θ + ((j + 1 : ℤ) : ℝ) * (2 * π / n) = θ + j * (2 * π / n) + 2 * π / n := by push_cast; ring
  rw [e]
  push_cast
  module

lemma cover (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hrpos : 0 < r) :
    regularPolygon n c r θ ⊆ ⋃ j ∈ Finset.range n, affMap c (uvec r θ n j) (wvec r θ n j) '' Dc := by
  intro x hx
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set a := π / n with ha
  set h := 2 * π / n with hh
  have hha : h = 2 * a := by rw [hh, ha]; ring
  have hapos : 0 < a := by positivity
  have hale : a ≤ π / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'
  have hhpos : 0 < h := by rw [hha]; linarith
  have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hhpos (by rw [hha]; linarith [Real.pi_pos])
  have hsina : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi hapos (by linarith [Real.pi_pos])
  have hcosa : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set z : ℂ := ⟨x 0 - c 0, x 1 - c 1⟩ with hz
  set ρ := ‖z‖ with hρ
  set φ := Complex.arg z with hφ
  have hx0 : x 0 - c 0 = ρ * Real.cos φ := (Complex.norm_mul_cos_arg z).symm
  have hx1 : x 1 - c 1 = ρ * Real.sin φ := (Complex.norm_mul_sin_arg z).symm
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set m : ℤ := ⌊(φ - θ) / h⌋ with hm
  set β := φ - θ - m * h with hβ
  have hβ0 : 0 ≤ β := by
    have := Int.floor_le ((φ - θ) / h)
    rw [hβ, sub_nonneg]; rw [le_div_iff₀ hhpos] at this; linarith
  have hβh : β < h := by
    have := Int.lt_floor_add_one ((φ - θ) / h)
    rw [div_lt_iff₀ hhpos] at this; rw [hβ]; rw [← hm] at this; nlinarith
  -- reduce the sector index mod n
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hj0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hnz
  have hj1 : m % (n : ℤ) < n := Int.emod_lt_of_pos m (by omega)
  set j : ℕ := (m % (n : ℤ)).toNat with hjdef
  have hjn : j < n := by omega
  have hjm : (j : ℝ) = (m : ℝ) - n * ((m / (n : ℤ) : ℤ) : ℝ) := by
    have : ((j : ℤ) : ℝ) = ((m % (n : ℤ) : ℤ) : ℝ) := by rw [hjdef, Int.toNat_of_nonneg hj0]
    rw [Int.cast_natCast] at this
    rw [this, Int.emod_def]; push_cast; ring
  set q : ℤ := m / (n : ℤ)
  have hnh : (n : ℝ) * h = 2 * π := by rw [hh]; field_simp
  set αj := θ + j * h with hαj
  have hαm : αj = θ + m * h - q * (2 * π) := by rw [hαj, hjm, ← hnh]; ring
  have hφα : φ = αj + β + q * (2 * π) := by rw [hβ, hαm]; ring
  -- coefficients
  set s := ρ * Real.sin (h - β) / (r * Real.sin h) with hs
  set t := ρ * Real.sin β / (r * Real.sin h) with ht
  have hs0 : 0 ≤ s := by
    apply div_nonneg (mul_nonneg hρ0 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by rw [hha] at hβh ⊢; linarith [Real.pi_pos]))) (by positivity)
  have ht0 : 0 ≤ t := by
    apply div_nonneg (mul_nonneg hρ0 (Real.sin_nonneg_of_nonneg_of_le_pi hβ0
      (by rw [hha] at hβh; linarith [Real.pi_pos]))) (by positivity)
  have hst : s + t ≤ 1 := by
    have hp := polygon_halfplane c θ n hn r hrpos.le j x hx
    have eμ : θ + (2 * ((j : ℤ) : ℝ) + 1) * (π / n) = αj + a := by rw [hαj, hh, ha]; push_cast; ring
    rw [eμ, hx0, hx1] at hp
    have hcosφ : ρ * Real.cos φ * Real.cos (αj + a) + ρ * Real.sin φ * Real.sin (αj + a)
        = ρ * Real.cos (a - β) := by
      rw [mul_assoc, mul_assoc, ← mul_add, ← Real.cos_sub, hφα,
        show αj + β + q * (2 * π) - (αj + a) = -(a - β) + q * (2 * π) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [hcosφ] at hp
    rw [hs, ht, ← add_div, div_le_one (by positivity), ← mul_add]
    have e1 : Real.sin (h - β) + Real.sin β = 2 * Real.sin a * Real.cos (a - β) := by
      rw [hha]; exact trig_e1 a β
    have e2 : Real.sin h = 2 * Real.sin a * Real.cos a := by rw [hha, Real.sin_two_mul]
    rw [e1, e2]
    nlinarith
  refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjn, ⟨(s, t), ⟨hs0, ht0, hst⟩, ?_⟩⟩
  have hsr : s * r = ρ * Real.sin (h - β) / Real.sin h := by rw [hs]; field_simp
  have htr : t * r = ρ * Real.sin β / Real.sin h := by rw [ht]; field_simp
  have hcos : Real.cos φ = Real.cos (αj + β) := by
    rw [hφα, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin φ = Real.sin (αj + β) := by
    rw [hφα, Real.sin_add_int_mul_two_pi]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [affMap, uvec, wvec, ← hh, ← hαj]
    have : x 0 = c 0 + ρ * Real.cos (αj + β) := by rw [← hcos]; linarith
    rw [this]
    have key : ρ * Real.cos (αj + β) = s * r * Real.cos αj + t * r * Real.cos (αj + h) := by
      rw [hsr, htr, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsinh.ne']
      exact trig_cos ρ αj β h
    linear_combination -key
  · simp [affMap, uvec, wvec, ← hh, ← hαj]
    have : x 1 = c 1 + ρ * Real.sin (αj + β) := by rw [← hsin]; linarith
    rw [this]
    have key : ρ * Real.sin (αj + β) = s * r * Real.sin αj + t * r * Real.sin (αj + h) := by
      rw [hsr, htr, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsinh.ne']
      exact trig_sin ρ αj β h
    linear_combination -key

lemma arc (x h : ℝ) (hh0 : 0 < h) (hhπ : h < π) (h1 : 0 < Real.sin x) (h2 : 0 < Real.sin (h - x)) :
    ∃ m : ℤ, 0 < x - m * (2 * π) ∧ x - m * (2 * π) < h := by
  have h2π : 0 < 2 * π := by positivity
  set m : ℤ := ⌊x / (2 * π)⌋
  refine ⟨m, ?_⟩
  set x' := x - m * (2 * π) with hx'
  have hx0 : 0 ≤ x' := by
    have := Int.floor_le (x / (2 * π)); rw [le_div_iff₀ h2π] at this; linarith
  have hx1 : x' < 2 * π := by
    have := Int.lt_floor_add_one (x / (2 * π)); rw [div_lt_iff₀ h2π] at this; linarith
  have hs : Real.sin x' = Real.sin x := Real.sin_sub_int_mul_two_pi x m
  have hs2 : Real.sin (h - x') = Real.sin (h - x) := by
    rw [hx', show h - (x - m * (2 * π)) = (h - x) + m * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
  have hxπ : x' < π := by
    by_contra hc; push_neg at hc
    have : Real.sin x' ≤ 0 := by
      rw [show x' = (x' - π) + π by ring, Real.sin_add_pi]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x' - π) (by linarith)
      linarith
    linarith
  have hxpos : 0 < x' := by
    rcases hx0.eq_or_lt with h0 | h0
    · rw [← h0, Real.sin_zero] at hs; linarith
    · exact h0
  refine ⟨hxpos, ?_⟩
  by_contra hc; push_neg at hc
  have : Real.sin (h - x') ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  linarith

lemma cross_uw (r θ : ℝ) (n j : ℕ) :
    uvec r θ n j 0 * wvec r θ n j 1 - wvec r θ n j 0 * uvec r θ n j 1 = r ^ 2 * Real.sin (2 * π / n) := by
  simp only [uvec, wvec, PiLp.smul_apply, smul_eq_mul]
  simp
  have : Real.sin (2 * π / n) = Real.sin ((θ + j * (2 * π / n) + 2 * π / n) - (θ + j * (2 * π / n))) := by
    congr 1; ring
  rw [this, Real.sin_sub]; ring

/-- angular position of points in the open triangles -/
lemma To_angle (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) (j : ℕ) (y : Plane)
    (hy : y ∈ affMap c (uvec r θ n j) (wvec r θ n j) '' Do) :
    ∃ m : ℤ, 0 < Complex.arg ⟨y 0 - c 0, y 1 - c 1⟩ - (θ + j * (2 * π / n)) - m * (2 * π) ∧
      Complex.arg ⟨y 0 - c 0, y 1 - c 1⟩ - (θ + j * (2 * π / n)) - m * (2 * π) < 2 * π / n := by
  obtain ⟨⟨s, t⟩, ⟨hs, ht, _⟩, rfl⟩ := hy
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set h := 2 * π / n with hh
  have hhpos : 0 < h := by positivity
  have hhπ : h < π := by
    rw [hh, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hhpos hhπ
  set α := θ + j * h
  set z : ℂ := ⟨affMap c (uvec r θ n j) (wvec r θ n j) (s, t) 0 - c 0,
    affMap c (uvec r θ n j) (wvec r θ n j) (s, t) 1 - c 1⟩
  set ρ := ‖z‖
  set φ := Complex.arg z
  have hz0 : z.re = ρ * Real.cos φ := (Complex.norm_mul_cos_arg z).symm
  have hz1 : z.im = ρ * Real.sin φ := (Complex.norm_mul_sin_arg z).symm
  have hre : z.re = s * r * Real.cos α + t * r * Real.cos (α + h) := by
    simp [z, affMap, uvec, wvec, α, hh]; ring
  have him : z.im = s * r * Real.sin α + t * r * Real.sin (α + h) := by
    simp [z, affMap, uvec, wvec, α, hh]; ring
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  -- cross products
  have c1 : ρ * Real.sin (φ - α) = t * r * Real.sin h := by
    have : Real.sin h = Real.sin ((α + h) - α) := by congr 1; ring
    rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← hz1, ← hz0, hre, him, this, Real.sin_sub]
    ring_nf
  have c2 : ρ * Real.sin (h - (φ - α)) = s * r * Real.sin h := by
    have e : h - (φ - α) = (α + h) - φ := by ring
    have : Real.sin h = Real.sin ((α + h) - α) := by congr 1; ring
    rw [e, Real.sin_sub, mul_sub, mul_comm (Real.sin (α + h)), mul_comm (Real.cos (α + h)),
      ← mul_assoc, ← mul_assoc, ← hz1, ← hz0, hre, him, this, Real.sin_sub]
    ring_nf
  have p1 : 0 < Real.sin (φ - α) := by
    have : 0 < ρ * Real.sin (φ - α) := by rw [c1]; positivity
    exact pos_of_mul_pos_right this hρ0
  have p2 : 0 < Real.sin (h - (φ - α)) := by
    have : 0 < ρ * Real.sin (h - (φ - α)) := by rw [c2]; positivity
    exact pos_of_mul_pos_right this hρ0
  obtain ⟨m, hm1, hm2⟩ := arc (φ - α) h hhpos hhπ p1 p2
  exact ⟨m, hm1, hm2⟩

lemma To_disjoint (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) (j k : ℕ)
    (hj : j < n) (hk : k < n) (hjk : j ≠ k) :
    Disjoint (affMap c (uvec r θ n j) (wvec r θ n j) '' Do) (affMap c (uvec r θ n k) (wvec r θ n k) '' Do) := by
  rw [Set.disjoint_left]
  intro y hyj hyk
  obtain ⟨mj, a1, a2⟩ := To_angle c θ n hn r hr j y hyj
  obtain ⟨mk, b1, b2⟩ := To_angle c θ n hn r hr k y hyk
  set φ := Complex.arg ⟨y 0 - c 0, y 1 - c 1⟩
  have hnpos : (0 : ℝ) < n := by have : (3:ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
  set h := 2 * π / n with hh
  have hhpos : 0 < h := by positivity
  have hnh : (n : ℝ) * h = 2 * π := by rw [hh]; field_simp
  set Z : ℤ := ((k : ℤ) - j) - (mj - mk) * n
  have hZ : (Z : ℝ) * h = (φ - (θ + j * h) - mj * (2 * π)) - (φ - (θ + k * h) - mk * (2 * π)) := by
    simp only [Z]; push_cast; rw [← hnh]; ring
  have hZ1 : (Z : ℝ) < 1 := by
    have : (Z : ℝ) * h < 1 * h := by rw [hZ]; linarith
    exact lt_of_mul_lt_mul_right this hhpos.le
  have hZ2 : (-1 : ℝ) < Z := by
    have : (-1) * h < (Z : ℝ) * h := by rw [hZ]; linarith
    exact lt_of_mul_lt_mul_right this hhpos.le
  have hZ0 : Z = 0 := by
    have h1 : Z < 1 := by exact_mod_cast hZ1
    have h2 : -1 < Z := by exact_mod_cast hZ2
    omega
  simp only [Z] at hZ0
  have : ((k : ℤ) - j) = (mj - mk) * n := by linarith
  rcases lt_trichotomy (mj - mk) 0 with hd | hd | hd
  · have : (mj - mk) * (n : ℤ) ≤ -n := by nlinarith
    omega
  · rw [hd, zero_mul] at this; omega
  · have : (n : ℤ) ≤ (mj - mk) * (n : ℤ) := by nlinarith
    omega

lemma affMap_injective (c u w : Plane) (hcross : u 0 * w 1 - w 0 * u 1 ≠ 0) :
    Function.Injective (affMap c u w) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ hst
  have e0 := congrArg (fun v : Plane => v 0) hst
  have e1 := congrArg (fun v : Plane => v 1) hst
  simp [affMap] at e0 e1
  have hs : (s - s') * (u 0 * w 1 - w 0 * u 1) = 0 := by linear_combination w 1 * e0 - w 0 * e1
  have ht : (t - t') * (u 0 * w 1 - w 0 * u 1) = 0 := by linear_combination u 0 * e1 - u 1 * e0
  have := (mul_eq_zero.mp hs).resolve_right hcross
  have := (mul_eq_zero.mp ht).resolve_right hcross
  ext <;> simp <;> linarith

lemma affMap_continuous (c u w : Plane) : Continuous (affMap c u w) := by
  unfold affMap; fun_prop

theorem area (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    volume (regularPolygon n c r θ) =
      ENNReal.ofReal ((n : ℝ) * r ^ 2 * Real.sin (π / n) * Real.cos (π / n)) := by
  rcases hr.eq_or_lt with hr0 | hrpos
  · subst hr0
    have : regularPolygon n c 0 θ = {c} := by
      unfold regularPolygon
      have : Set.range (polygonVertex n c 0 θ) = {c} := by
        have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        have : polygonVertex n c 0 θ = fun _ => c := by funext k; simp [polygonVertex]
        rw [this]; exact Set.range_const
      rw [this, convexHull_singleton]
    rw [this, measure_singleton]; simp
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set h := 2 * π / n with hh
  have hhpos : 0 < h := by positivity
  have hhπ : h < π := by rw [hh, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hhpos hhπ
  set X := ENNReal.ofReal (r ^ 2 * Real.sin h) * ENNReal.ofReal (1 / 2) with hX
  have hcr : ∀ j, uvec r θ n j 0 * wvec r θ n j 1 - wvec r θ n j 0 * uvec r θ n j 1 = r ^ 2 * Real.sin h :=
    fun j => cross_uw r θ n j
  have habs : |r ^ 2 * Real.sin h| = r ^ 2 * Real.sin h := abs_of_pos (by positivity)
  have volc : ∀ j, volume (affMap c (uvec r θ n j) (wvec r θ n j) '' Dc) = X := fun j => by
    rw [vol_affMap_image, hcr, habs, vol_Dc]
  have volo : ∀ j, volume (affMap c (uvec r θ n j) (wvec r θ n j) '' Do) = X := fun j => by
    rw [vol_affMap_image, hcr, habs, vol_Do]
  have upper : volume (regularPolygon n c r θ) ≤ n * X := by
    calc volume (regularPolygon n c r θ)
        ≤ volume (⋃ j ∈ Finset.range n, affMap c (uvec r θ n j) (wvec r θ n j) '' Dc) :=
          measure_mono (cover c θ n hn r hrpos)
      _ ≤ ∑ j ∈ Finset.range n, volume (affMap c (uvec r θ n j) (wvec r θ n j) '' Dc) :=
          measure_biUnion_finset_le _ _
      _ = n * X := by simp [volc]
  have lower : (n : ENNReal) * X ≤ volume (regularPolygon n c r θ) := by
    have hmeas : ∀ j ∈ Finset.range n, MeasurableSet (affMap c (uvec r θ n j) (wvec r θ n j) '' Do) := by
      intro j _
      have hDo : MeasurableSet Do := by
        have : IsOpen Do := by
          apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
          exact (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
        exact this.measurableSet
      exact hDo.image_of_continuousOn_injOn (affMap_continuous _ _ _).continuousOn
        ((affMap_injective _ _ _ (by rw [hcr]; positivity)).injOn)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range n))
        (fun j => affMap c (uvec r θ n j) (wvec r θ n j) '' Do) := by
      intro j hj k hk hjk
      exact To_disjoint c θ n hn r hrpos j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hjk
    calc (n : ENNReal) * X = ∑ j ∈ Finset.range n, volume (affMap c (uvec r θ n j) (wvec r θ n j) '' Do) := by
          simp [volo]
      _ = volume (⋃ j ∈ Finset.range n, affMap c (uvec r θ n j) (wvec r θ n j) '' Do) :=
          (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ _ := by
          apply measure_mono
          intro y hy
          obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp hy
          obtain ⟨p, hp, rfl⟩ := hj
          exact Tc_subset c θ n hn r j ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩
  rw [le_antisymm upper lower, hX, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : Real.sin h = 2 * Real.sin (π / n) * Real.cos (π / n) := by
    rw [hh, show 2 * π / n = 2 * (π / n) by ring, Real.sin_two_mul]
  rw [this]; ring

theorem solution (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    volume (regularPolygon n c r θ) =
      ENNReal.ofReal ((n : ℝ) * r ^ 2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)) :=
  area c θ n hn r hr
