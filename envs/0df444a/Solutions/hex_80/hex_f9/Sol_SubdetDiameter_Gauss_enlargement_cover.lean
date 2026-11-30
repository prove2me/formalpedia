-- Prove2me | solution 1 for SubdetDiameter.Gauss.enlargement_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:37:31.81952+00:00
-- url     : https://prove2.me/submissions/badec152-8b23-47e9-a369-8d5247b3266c

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_8d.hex_1e.Thm_SubdetDiameter_Gauss_vertices_finite
import Theorems.hex_71.hex_03.Thm_SubdetDiameter_Gauss_normalCone_cover
import Theorems.hex_d0.hex_80.Thm_SubdetDiameter_Gauss_mem_normalCone_iff
import Theorems.hex_6f.hex_2b.Thm_SubdetDiameter_Gauss_adj_of_unique_pair
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_cover
theorem exists_sep {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n))) (hV : V.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ V, ∀ z' ∈ V, z ≠ z' → δ ≤ ‖z - z'‖ := by
  classical
  have key : ∀ (s : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      (∀ p ∈ s, p.1 ≠ p.2) → ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s, δ ≤ ‖p.1 - p.2‖ := by
    intro s hs
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by simp [h] at hp⟩
    · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => ‖p.1 - p.2‖) h
      have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 (hs p hp)
      exact ⟨‖p.1 - p.2‖, norm_pos_iff.2 hne, hmin⟩
  obtain ⟨δ, hδ, h⟩ := key ((hV.toFinset ×ˢ hV.toFinset).filter (fun p => p.1 ≠ p.2))
    (fun p hp => (Finset.mem_filter.1 hp).2)
  refine ⟨δ, hδ, fun z hz z' hz' hzz' => h (z, z') ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hV.mem_toFinset.2 hz, hV.mem_toFinset.2 hz'⟩, hzz'⟩
theorem mem_nc {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (x c : EuclideanSpace ℝ (Fin n)) :
    c ∈ FirstOrderOpt.ConvexTheory.normalCone X x ↔ ∀ y ∈ X, ⟪c, y - x⟫ ≤ 0 := Iff.rfl
theorem corr_bound (s dn rz q D δ ε : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 2 * D * ε) (hdn : δ ≤ dn)
    (hδ : 0 < δ) (hq : |q| ≤ dn * rz) (hrz : rz ≤ 2 * D) (hrz0 : 0 ≤ rz) (hD : 0 ≤ D)
    (hε : 0 < ε) : |s / dn ^ 2 * q| ≤ 4 * D ^ 2 / δ * ε := by
  have hdn0 : 0 < dn := lt_of_lt_of_le hδ hdn
  rw [abs_mul, abs_of_nonneg (div_nonneg hs0 (sq_nonneg _))]
  calc s / dn ^ 2 * |q| ≤ s / dn ^ 2 * (dn * rz) :=
        mul_le_mul_of_nonneg_left hq (div_nonneg hs0 (sq_nonneg _))
    _ = s * rz / dn := by field_simp
    _ ≤ (2 * D * ε) * (2 * D) / δ := by
        rw [div_le_div_iff₀ hdn0 hδ]
        have h1 : s * rz ≤ (2 * D * ε) * (2 * D) :=
          mul_le_mul hs hrz hrz0 (by positivity)
        have h2 : (2 * D * ε) * (2 * D) * δ ≤ (2 * D * ε) * (2 * D) * dn :=
          mul_le_mul_of_nonneg_left hdn (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
    _ = 4 * D ^ 2 / δ * ε := by ring
end SubdetDiameter.Gauss.Aux_cover
open SubdetDiameter.Gauss.Aux_cover in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (I : Set (EuclideanSpace ℝ (Fin n)))
    (hI : I ⊆ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b))
    (hIne : I.Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin n),
      Metric.infDist x (⋃ v ∈ I, FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v) < ε →
      x ∈ (⋃ v ∈ I, FirstOrderOpt.ConvexTheory.normalCone
        (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v) ∨
      (∃ w ∈ SubdetDiameter.Polytope.nbhd (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) I,
        x ∈ FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) w ∧
        ¬ Metric.ball x ε ⊆ FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) w) ∨
      (∃ r ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        ∃ v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        ∃ z ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b),
        r ≠ v ∧ r ≠ z ∧ v ≠ z ∧ |⟪x, r - v⟫| ≤ K * ε ∧ |⟪x, r - z⟫| ≤ K * ε) := by
  classical
  set P := Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b with hP
  set V := Set.extremePoints ℝ P with hVdef
  have hVfin : V.Finite := SubdetDiameter.Gauss.vertices_finite A b
  obtain ⟨D, hDb⟩ : ∃ D, ∀ z ∈ V, ‖z‖ ≤ D := by
    obtain ⟨C, hC⟩ := hVfin.isBounded.exists_norm_le
    exact ⟨C, hC⟩
  obtain ⟨v₀', hv₀'⟩ := hIne
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hDb v₀' (hI hv₀'))
  obtain ⟨δ, hδ, hsep⟩ := exists_sep V hVfin
  have hVP : ∀ z ∈ V, z ∈ P := fun z hz => hz.1
  refine ⟨2 * D + 4 * D ^ 2 / δ + 1, by positivity, ?_⟩
  intro ε hε x hx
  set U := ⋃ v ∈ I, FirstOrderOpt.ConvexTheory.normalCone P v with hU
  by_cases hxU : x ∈ U
  · exact Or.inl hxU
  right
  have hUne : U.Nonempty := ⟨0, by
    rw [hU, Set.mem_iUnion₂]
    exact ⟨v₀', hv₀', fun y _ => by simp⟩⟩
  obtain ⟨y, hyU, hxy⟩ := (Metric.infDist_lt_iff hUne).1 hx
  rw [hU, Set.mem_iUnion₂] at hyU
  obtain ⟨v₀, hv₀I, hyv⟩ := hyU
  have hv₀V : v₀ ∈ V := hI hv₀I
  have hPne : P.Nonempty := ⟨v₀, hVP v₀ hv₀V⟩
  obtain ⟨r, hrV, hxr⟩ := SubdetDiameter.Gauss.normalCone_cover A b hbdd hPne x
  have hrI : r ∉ I := by
    intro hrI
    apply hxU
    rw [hU, Set.mem_iUnion₂]
    exact ⟨r, hrI, hxr⟩
  have hrv : r ≠ v₀ := fun h => hrI (h ▸ hv₀I)
  by_cases hrN : r ∈ SubdetDiameter.Polytope.nbhd P I
  · left
    refine ⟨r, hrN, hxr, fun hball => ?_⟩
    set d := v₀ - r with hd
    have hdpos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hrv))
    set η := ε - dist y x with hη
    have hηpos : 0 < η := by rw [dist_comm] at hxy; linarith
    set t := η / (2 * (‖d‖ + 1)) with ht
    have htpos : 0 < t := by positivity
    have hty : t * ‖d‖ < η := by
      rw [ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hmem : y + t • d ∈ Metric.ball x ε := by
      rw [Metric.mem_ball]
      calc dist (y + t • d) x ≤ dist (y + t • d) y + dist y x := dist_triangle _ _ _
        _ = t * ‖d‖ + dist y x := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
        _ < ε := by linarith
    have h1 := (mem_nc _ _ _).1 (hball hmem) v₀ (hVP v₀ hv₀V)
    have h2 := (mem_nc _ _ _).1 hyv r (hVP r hrV)
    have h3 : ⟪y + t • d, v₀ - r⟫ = ⟪y, v₀ - r⟫ + t * ‖d‖ ^ 2 := by
      rw [inner_add_left, inner_smul_left, hd, real_inner_self_eq_norm_sq]
      simp
    have h4 : ⟪y, v₀ - r⟫ = -⟪y, r - v₀⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [h3, h4] at h1
    nlinarith [mul_pos htpos (pow_pos hdpos 2)]
  · right
    have hnoadj : ¬ Hirsch.Adj P r v₀ := fun hadj =>
      hrN ⟨hrV, hrI, v₀, hv₀I, hadj⟩
    have hxr' : ∀ w ∈ V, ⟪x, w⟫ ≤ ⟪x, r⟫ :=
      (SubdetDiameter.Gauss.mem_normalCone_iff A b hbdd r (hVP r hrV) x).1 hxr
    have hyv' : ∀ w ∈ V, ⟪y, w⟫ ≤ ⟪y, v₀⟫ :=
      (SubdetDiameter.Gauss.mem_normalCone_iff A b hbdd v₀ (hVP v₀ hv₀V) y).1 hyv
    have hdiff : ∀ z ∈ V, ∀ z' ∈ V, ‖z - z'‖ ≤ 2 * D := fun z hz z' hz' => by
      calc ‖z - z'‖ ≤ ‖z‖ + ‖z'‖ := norm_sub_le _ _
        _ ≤ 2 * D := by linarith [hDb z hz, hDb z' hz']
    set d := r - v₀ with hd
    set s := ⟪x, d⟫ with hs
    have hs0 : 0 ≤ s := by
      have := hxr' v₀ hv₀V
      rw [hs, hd, inner_sub_right]; linarith
    have hs1 : s ≤ 2 * D * ε := by
      have e1 : s = ⟪x - y, d⟫ + ⟪y, d⟫ := by
        rw [hs, inner_sub_left]; ring
      have e2 : ⟪y, d⟫ ≤ 0 := by
        have := hyv' r hrV
        rw [hd, inner_sub_right]; linarith
      have e3 : ⟪x - y, d⟫ ≤ ‖x - y‖ * ‖d‖ := real_inner_le_norm _ _
      have e4 : ‖x - y‖ < ε := by rw [← dist_eq_norm]; exact hxy
      have e5 : ‖d‖ ≤ 2 * D := hdiff r hrV v₀ hv₀V
      have e6 : ‖x - y‖ * ‖d‖ ≤ ε * (2 * D) :=
        mul_le_mul e4.le e5 (norm_nonneg _) hε.le
      linarith
    have hdδ : δ ≤ ‖d‖ := hsep r hrV v₀ hv₀V hrv
    have hdpos : 0 < ‖d‖ := lt_of_lt_of_le hδ hdδ
    have hK1 : 2 * D * ε ≤ (2 * D + 4 * D ^ 2 / δ + 1) * ε := by
      have : 0 ≤ 4 * D ^ 2 / δ := by positivity
      nlinarith
    have hz : ∃ z ∈ V, z ≠ r ∧ z ≠ v₀ ∧ ⟪x, r - z⟫ ≤ (2 * D + 4 * D ^ 2 / δ + 1) * ε := by
      by_contra hcon
      push Not at hcon
      set x' := x - (s / ‖d‖ ^ 2) • d with hx'
      have hx'd : ⟪x', d⟫ = 0 := by
        rw [hx', inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        field_simp
        ring
      have hx'rv : ⟪x', v₀⟫ = ⟪x', r⟫ := by
        have : ⟪x', r⟫ - ⟪x', v₀⟫ = 0 := by rw [← inner_sub_right]; exact hx'd
        linarith
      have hother : ∀ z ∈ V, z ≠ r → z ≠ v₀ → ⟪x', z⟫ < ⟪x', r⟫ := by
        intro z hzV hzr hzv
        have hbig := hcon z hzV hzr hzv
        have hexp : ⟪x', r - z⟫ = ⟪x, r - z⟫ - s / ‖d‖ ^ 2 * ⟪d, r - z⟫ := by
          rw [hx', inner_sub_left, inner_smul_left]; simp
        have hq : |⟪d, r - z⟫| ≤ ‖d‖ * ‖r - z‖ := abs_real_inner_le_norm _ _
        have hcb := corr_bound s ‖d‖ ‖r - z‖ ⟪d, r - z⟫ D δ ε hs0 hs1 hdδ hδ hq
          (hdiff r hrV z hzV) (norm_nonneg _) hD0 hε
        have hle := le_abs_self (s / ‖d‖ ^ 2 * ⟪d, r - z⟫)
        have : 0 < ⟪x', r - z⟫ := by
          rw [hexp]
          have : 0 ≤ D * ε := mul_nonneg hD0 hε.le
          nlinarith
        rw [inner_sub_right] at this
        linarith
      have hmax : ∀ w ∈ V, ⟪x', w⟫ ≤ ⟪x', r⟫ := by
        intro w hw
        by_cases hwr : w = r
        · rw [hwr]
        by_cases hwv : w = v₀
        · rw [hwv, hx'rv]
        exact (hother w hw hwr hwv).le
      have hx'r : x' ∈ FirstOrderOpt.ConvexTheory.normalCone P r :=
        (SubdetDiameter.Gauss.mem_normalCone_iff A b hbdd r (hVP r hrV) x').2 hmax
      have hx'v : x' ∈ FirstOrderOpt.ConvexTheory.normalCone P v₀ :=
        (SubdetDiameter.Gauss.mem_normalCone_iff A b hbdd v₀ (hVP v₀ hv₀V) x').2
          (fun w hw => hx'rv ▸ hmax w hw)
      have huniq : ∀ z ∈ V, x' ∈ FirstOrderOpt.ConvexTheory.normalCone P z →
          z = r ∨ z = v₀ := by
        intro z hzV hzc
        by_contra hne
        push Not at hne
        have h1 := (SubdetDiameter.Gauss.mem_normalCone_iff A b hbdd z (hVP z hzV) x').1
          hzc r hrV
        have h2 := hother z hzV hne.1 hne.2
        linarith
      exact hnoadj (SubdetDiameter.Gauss.adj_of_unique_pair A b hbdd r v₀ hrV hv₀V hrv x'
        hx'r hx'v huniq)
    obtain ⟨z, hzV, hzr, hzv, hzb⟩ := hz
    refine ⟨r, hrV, v₀, hv₀V, z, hzV, hrv, Ne.symm hzr, Ne.symm hzv, ?_, ?_⟩
    · rw [abs_of_nonneg hs0]; linarith
    · have : 0 ≤ ⟪x, r - z⟫ := by
        have := hxr' z hzV
        rw [inner_sub_right]; linarith
      rw [abs_of_nonneg this]; exact hzb
