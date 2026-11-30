-- Prove2me | solution 1 for SubdetDiameter.Gauss.volume_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:57.361696+00:00
-- url     : https://prove2.me/submissions/d628ca66-de44-4cfc-a9cc-1299af82cb8c

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_80.hex_f9.Thm_SubdetDiameter_Gauss_enlargement_cover
import Theorems.hex_a1.hex_6a.Thm_SubdetDiameter_Gauss_enlargement_cheeger
import Theorems.hex_81.hex_13.Thm_SubdetDiameter_Gauss_inner_strip
import Theorems.hex_cc.hex_45.Thm_SubdetDiameter_Gauss_inradius
import Theorems.hex_e4.hex_61.Thm_SubdetDiameter_Gauss_gaussian_biUnion_normalCone
import Theorems.hex_6a.hex_cd.Thm_SubdetDiameter_Gauss_two_slab
import Theorems.hex_2b.hex_a0.Thm_SubdetDiameter_Gauss_extreme_sub_linIndep
import Theorems.hex_8d.hex_1e.Thm_SubdetDiameter_Gauss_vertices_finite
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_volume_expansion
theorem nc_closed {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    IsClosed (FirstOrderOpt.ConvexTheory.normalCone P v) := by
  have : FirstOrderOpt.ConvexTheory.normalCone P v = ⋂ y ∈ P, {w | ⟪w, y - v⟫ ≤ 0} := by
    ext w; simp [FirstOrderOpt.ConvexTheory.normalCone]
  rw [this]
  exact isClosed_biInter fun y _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const
theorem nc_smul {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    ∀ x ∈ FirstOrderOpt.ConvexTheory.normalCone P v, ∀ t : ℝ, 0 ≤ t →
      t • x ∈ FirstOrderOpt.ConvexTheory.normalCone P v := by
  intro x hx t ht y hy
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hx y hy)
theorem nc_add {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    ∀ x ∈ FirstOrderOpt.ConvexTheory.normalCone P v,
      ∀ y ∈ FirstOrderOpt.ConvexTheory.normalCone P v,
      x + y ∈ FirstOrderOpt.ConvexTheory.normalCone P v := by
  intro x hx y hy z hz
  rw [inner_add_left]
  exact add_nonpos (hx z hz) (hy z hz)
theorem bad_bound {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (hV : V.Finite)
    (hext : ∀ r ∈ V, ∀ v ∈ V, ∀ z ∈ V, r ≠ v → r ≠ z → v ≠ z →
      LinearIndependent ℝ ![r - v, r - z]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ →
      stdGaussian (EuclideanSpace ℝ (Fin n))
        {x | ∃ r ∈ V, ∃ v ∈ V, ∃ z ∈ V, r ≠ v ∧ r ≠ z ∧ v ≠ z ∧
          |⟪x, r - v⟫| ≤ δ ∧ |⟪x, r - z⟫| ≤ δ} ≤ ENNReal.ofReal (C * δ ^ 2) := by
  classical
  set T := (hV.toFinset ×ˢ hV.toFinset ×ˢ hV.toFinset).filter
    (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) with hT
  have h : ∀ t ∈ T, ∃ K : ℝ, ∀ δ : ℝ, 0 ≤ δ →
      stdGaussian (EuclideanSpace ℝ (Fin n))
        {x | |⟪x, t.1 - t.2.1⟫| ≤ δ ∧ |⟪x, t.1 - t.2.2⟫| ≤ δ} ≤ ENNReal.ofReal (K * δ ^ 2) := by
    intro t ht
    simp only [hT, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at ht
    exact SubdetDiameter.Gauss.two_slab n _ _
      (hext _ ht.1.1 _ ht.1.2.1 _ ht.1.2.2 ht.2.1 ht.2.2.1 ht.2.2.2)
  choose! Kf hKf using h
  refine ⟨∑ t ∈ T, max (Kf t) 0, Finset.sum_nonneg fun t _ => le_max_right _ _, fun δ hδ => ?_⟩
  calc stdGaussian (EuclideanSpace ℝ (Fin n))
        {x | ∃ r ∈ V, ∃ v ∈ V, ∃ z ∈ V, r ≠ v ∧ r ≠ z ∧ v ≠ z ∧
          |⟪x, r - v⟫| ≤ δ ∧ |⟪x, r - z⟫| ≤ δ}
      ≤ stdGaussian (EuclideanSpace ℝ (Fin n))
          (⋃ t ∈ T, {x | |⟪x, t.1 - t.2.1⟫| ≤ δ ∧ |⟪x, t.1 - t.2.2⟫| ≤ δ}) := by
        apply measure_mono
        intro x hx
        obtain ⟨r, hr, v, hv, z, hz, h1, h2, h3, h4, h5⟩ := hx
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨(r, v, z), ?_, h4, h5⟩
        simp only [hT, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
        exact ⟨⟨hr, hv, hz⟩, h1, h2, h3⟩
    _ ≤ ∑ t ∈ T, stdGaussian (EuclideanSpace ℝ (Fin n))
          {x | |⟪x, t.1 - t.2.1⟫| ≤ δ ∧ |⟪x, t.1 - t.2.2⟫| ≤ δ} := measure_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ T, ENNReal.ofReal (max (Kf t) 0 * δ ^ 2) := by
        apply Finset.sum_le_sum
        intro t ht
        refine (hKf t ht δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = ENNReal.ofReal ((∑ t ∈ T, max (Kf t) 0) * δ ^ 2) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
        intro t _
        exact mul_nonneg (le_max_right _ _) (by positivity)
theorem rpow_five_halves (n : ℕ) : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * Real.sqrt n := by
  rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add' (by positivity) (by norm_num),
    Real.rpow_two, Real.sqrt_eq_rpow]
end SubdetDiameter.Gauss.Aux_volume_expansion
open SubdetDiameter.Gauss.Aux_volume_expansion in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (Δ : ℕ)
    (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hn : 1 ≤ n) (I : Set (EuclideanSpace ℝ (Fin n)))
    (hI : I ⊆ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ I,
      FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal)
    (hhalf : (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ I,
      FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal ≤ 1 / 2) :
    Real.sqrt (2 / Real.pi) / ((Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2)) *
        (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ I,
          FirstOrderOpt.ConvexTheory.normalCone
            (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n)) (⋃ v ∈ SubdetDiameter.Polytope.nbhd
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) I,
        FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v)).toReal := by
  classical
  set P := Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b with hP
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hγ
  set U := ⋃ v ∈ I, FirstOrderOpt.ConvexTheory.normalCone P v with hU
  set W := ⋃ v ∈ SubdetDiameter.Polytope.nbhd P I,
    FirstOrderOpt.ConvexTheory.normalCone P v with hW
  have hVfin := SubdetDiameter.Gauss.vertices_finite A b
  have hIfin : I.Finite := hVfin.subset hI
  have hNsub : SubdetDiameter.Polytope.nbhd P I ⊆ Set.extremePoints ℝ P := fun u hu => hu.1
  have hNfin : (SubdetDiameter.Polytope.nbhd P I).Finite := hVfin.subset hNsub
  have hIne : I.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [hU, h] at hpos
  obtain ⟨v0, hv0⟩ := hIne
  have hΔ1 : 1 ≤ Δ := (SubdetDiameter.Gauss.inradius A b Δ hΔ hn v0 (hI hv0)).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  set ρ : ℝ := 1 / ((n : ℝ) ^ 2 * (Δ : ℝ) ^ 2) with hρdef
  have hρ : 0 < ρ := by positivity
  have hUclosed : IsClosed U := hIfin.isClosed_biUnion fun v _ => nc_closed P v
  obtain ⟨K, hK, hcov⟩ := SubdetDiameter.Gauss.enlargement_cover A b hbdd I hI ⟨v0, hv0⟩
  obtain ⟨C, hC, hbad⟩ := bad_bound (Set.extremePoints ℝ P) hVfin
    (fun r hr v hv z hz h1 h2 h3 =>
      SubdetDiameter.Gauss.extreme_sub_linIndep P r v z hr hv hz h1 h2 h3)
  have hWsum : γ W = ∑ w ∈ hNfin.toFinset, γ (FirstOrderOpt.ConvexTheory.normalCone P w) := by
    have : W = ⋃ w ∈ hNfin.toFinset, FirstOrderOpt.ConvexTheory.normalCone P w := by
      simp [hW]
    rw [this]
    refine SubdetDiameter.Gauss.gaussian_biUnion_normalCone P _ ?_
    intro x hx
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    exact (hNsub hx).1
  set p := (γ U).toReal with hp
  set q := (γ W).toReal with hq
  set s := Real.sqrt (2 / Real.pi) with hs
  have key : ∀ ε : ℝ, 0 < ε →
      ε * s * p * Real.exp (-ε ^ 2 / 2) ≤
        (ε / ρ * Real.sqrt n + (ε / ρ) ^ 2 / 2) * q + C * (K * ε) ^ 2 := by
    intro ε hε
    set S := ⋃ w ∈ hNfin.toFinset,
      {x | x ∈ FirstOrderOpt.ConvexTheory.normalCone P w ∧
        ¬ Metric.ball x ε ⊆ FirstOrderOpt.ConvexTheory.normalCone P w} with hS
    set B := {x : EuclideanSpace ℝ (Fin n) | ∃ r ∈ Set.extremePoints ℝ P,
      ∃ v ∈ Set.extremePoints ℝ P, ∃ z ∈ Set.extremePoints ℝ P, r ≠ v ∧ r ≠ z ∧ v ≠ z ∧
        |⟪x, r - v⟫| ≤ K * ε ∧ |⟪x, r - z⟫| ≤ K * ε} with hB
    have hincl : {x | Metric.infDist x U < ε} ⊆ U ∪ S ∪ B := by
      intro x hx
      rcases hcov ε hε x hx with h | ⟨w, hw, hxw, hball⟩ |
          ⟨r, hr, v, hv, z, hz, h1, h2, h3, h4, h5⟩
      · exact Or.inl (Or.inl h)
      · refine Or.inl (Or.inr ?_)
        simp only [hS, Set.mem_iUnion, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
        exact ⟨w, hw, hxw, hball⟩
      · exact Or.inr ⟨r, hr, v, hv, z, hz, h1, h2, h3, h4, h5⟩
    set c := ε / ρ * Real.sqrt n + (ε / ρ) ^ 2 / 2 with hc
    have hSb : γ S ≤ ENNReal.ofReal c * γ W := by
      calc γ S ≤ ∑ w ∈ hNfin.toFinset, γ {x | x ∈ FirstOrderOpt.ConvexTheory.normalCone P w ∧
            ¬ Metric.ball x ε ⊆ FirstOrderOpt.ConvexTheory.normalCone P w} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ w ∈ hNfin.toFinset,
            ENNReal.ofReal c * γ (FirstOrderOpt.ConvexTheory.normalCone P w) := by
            apply Finset.sum_le_sum
            intro w hw
            simp only [Set.Finite.mem_toFinset] at hw
            obtain ⟨-, u, hu, hb⟩ := SubdetDiameter.Gauss.inradius A b Δ hΔ hn w (hNsub hw)
            exact SubdetDiameter.Gauss.inner_strip n _ (nc_closed P w) (nc_smul P w)
              (nc_add P w) u hu ρ hρ hb ε hε
        _ = ENNReal.ofReal c * γ W := by rw [← Finset.mul_sum, hWsum]
    have hmeas : γ {x | Metric.infDist x U < ε} ≤
        γ U + ENNReal.ofReal c * γ W + ENNReal.ofReal (C * (K * ε) ^ 2) := by
      calc γ {x | Metric.infDist x U < ε} ≤ γ (U ∪ S ∪ B) := measure_mono hincl
        _ ≤ γ U + γ S + γ B :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ ≤ _ := add_le_add (add_le_add le_rfl hSb) (hbad _ (by positivity))
    have hch := SubdetDiameter.Gauss.enlargement_cheeger n U hUclosed hpos hhalf ε hε
    have h1 : γ U ≠ ⊤ := measure_ne_top _ _
    have h2 : γ W ≠ ⊤ := measure_ne_top _ _
    have hfin : γ U + ENNReal.ofReal c * γ W + ENNReal.ofReal (C * (K * ε) ^ 2) ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h1, ?_⟩, ENNReal.ofReal_ne_top⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2
    have hreal := ENNReal.toReal_mono hfin hmeas
    have hc0 : 0 ≤ c := by positivity
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2⟩)
        ENNReal.ofReal_ne_top, ENNReal.toReal_add h1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0,
      ENNReal.toReal_ofReal (by positivity)] at hreal
    have : ε * s * p * Real.exp (-ε ^ 2 / 2) =
        p + ε * s * p * Real.exp (-ε ^ 2 / 2) - p := by ring
    linarith
  have key2 : ∀ ε : ℝ, 0 < ε →
      s * p * Real.exp (-ε ^ 2 / 2) ≤
        (Real.sqrt n / ρ + ε / (2 * ρ ^ 2)) * q + C * K ^ 2 * ε := by
    intro ε hε
    have h := key ε hε
    have e1 : (ε / ρ * Real.sqrt n + (ε / ρ) ^ 2 / 2) * q + C * (K * ε) ^ 2 =
        ε * ((Real.sqrt n / ρ + ε / (2 * ρ ^ 2)) * q + C * K ^ 2 * ε) := by
      field_simp
    rw [e1, show ε * s * p * Real.exp (-ε ^ 2 / 2) = ε * (s * p * Real.exp (-ε ^ 2 / 2)) by ring]
      at h
    exact le_of_mul_le_mul_left h hε
  have hlim : s * p ≤ Real.sqrt n / ρ * q := by
    have hf : Filter.Tendsto (fun ε : ℝ => s * p * Real.exp (-ε ^ 2 / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (s * p)) := by
      have hc : Continuous (fun ε : ℝ => s * p * Real.exp (-ε ^ 2 / 2)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have hg : Filter.Tendsto
        (fun ε : ℝ => (Real.sqrt n / ρ + ε / (2 * ρ ^ 2)) * q + C * K ^ 2 * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt n / ρ * q)) := by
      have hc : Continuous
          (fun ε : ℝ => (Real.sqrt n / ρ + ε / (2 * ρ ^ 2)) * q + C * K ^ 2 * ε) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact le_of_tendsto_of_tendsto hf hg
      (eventually_nhdsWithin_of_forall fun ε hε => key2 ε hε)
  have hsq : Real.sqrt n / ρ = (Δ : ℝ) ^ 2 * ((n : ℝ) ^ 2 * Real.sqrt n) := by
    rw [hρdef]; field_simp
  rw [rpow_five_halves, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [hsq] at hlim
  linarith
