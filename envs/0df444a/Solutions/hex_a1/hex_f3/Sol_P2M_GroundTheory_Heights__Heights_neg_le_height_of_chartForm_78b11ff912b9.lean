-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_neg_le_height_of_chartForm_78b11ff912b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:09:49.918793+00:00
-- url     : https://prove2.me/submissions/1d8f102b-49c5-4e55-a19f-2e8301e3d51f

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
import Theorems.hex_36.hex_26.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_evalCone_le_9ece4bca17d2
import Theorems.hex_a8.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_sum_log_finitePlace_add_sum_log_embedding_863363b0ac2a
import Theorems.hex_87.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_chartForm_agree_2e132de37848
import Theorems.hex_49.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_coordVec_mem_points_59cd5335941c
import Theorems.hex_9c.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_evalCone_chartMonomial_fd0871b69c38
import Theorems.hex_7c.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_evalCone_map_d62ae25f8d4a
import Theorems.hex_f4.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_finite_support_height_77d8b03ed41f
import Theorems.hex_ef.hex_71.Thm_P2M_GroundTheory_Heights__Heights_sigma_mem_points_5c3b047266ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {P : ArithVariety n} {A : HermLine n}
    (s : IntegralSection P A.deg) {C : ℝ} (hs : s.SupNormLE A C) {x : Cone n (AlgebraicClosure ℚ)}
    (hx : x ∈ P.points (AlgebraicClosure ℚ)) {c : (k : ι) → Fin (n k + 1)} {d : ι → ℕ}
    {e : MvPolynomial (Coord n) ℤ} (he : IsChartForm P A.deg s.num s.den c d e)
    (hc : ∀ k, x k (c k) ≠ 0) (hex : evalCone x e ≠ 0) : -C ≤ height A x := by
  set K := coordField x
  set y := coordVec x with hydef
  have hy : y ∈ P.points K := coordVec_mem_points hx
  have hval : ∀ f, K.val.toRingHom (evalCone y f) = evalCone x f :=
    fun f ↦ (evalCone_map K.val.toRingHom y f).symm
  have hyc : ∀ k, y k (c k) ≠ 0 := fun k h ↦ hc k (congrArg Subtype.val h)
  have hey : evalCone y e ≠ 0 := fun h ↦ hex (by rw [← hval, h, map_zero])
  have hmy : evalCone y (chartMonomial c d) ≠ 0 := by
    rw [evalCone_chartMonomial]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hyc k)
  set t : K := evalCone y e / evalCone y (chartMonomial c d) with htdef
  have ht : t ≠ 0 := div_ne_zero hey hmy

  have hfin : ∀ v : FinitePlace K, Real.log (v t) ≤
      ∑ k, (A.deg k : ℝ) * Real.log (⨆ i, v (y k i)) := by
    intro v
    have hM : ∀ k, ∃ i, v (y k i) = ⨆ i, v (y k i) := fun k ↦ exists_eq_ciSup_of_finite
    choose c' hc' using hM
    have hMpos : ∀ k, 0 < ⨆ i, v (y k i) := by
      intro k
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hy.1 k)
      exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi)
        (le_ciSup (f := fun i ↦ v (y k i)) (Set.finite_range _).bddAbove i)
    have hyc' : ∀ k, y k (c' k) ≠ 0 := by
      intro k h
      have := hc' k
      rw [h, map_zero] at this
      exact (hMpos k).ne this
    have hX : ∀ k, (X ⟨k, c' k⟩ : MvPolynomial (Coord n) ℤ) ∉ P.ideal := by
      intro k hk
      apply hyc' k
      have := hy.2 _ hk
      simpa [evalCone] using this
    obtain ⟨d', e', he'⟩ := s.regular c' hX
    have hagree := chartForm_agree s.den_not_mem he he' hy
    have hm'y : evalCone y (chartMonomial c' d') ≠ 0 := by
      rw [evalCone_chartMonomial]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hyc' k)
    have ht' : t = evalCone y e' / evalCone y (chartMonomial c' d') := by
      rw [htdef, div_eq_div_iff hmy hm'y, hagree]
    have he'y : evalCone y e' ≠ 0 := by
      intro h
      rw [ht', h, zero_div] at ht
      exact ht rfl
    obtain ⟨⟨δ, hδ, hδa⟩, _⟩ := he'
    have hvm : v (evalCone y (chartMonomial c' d')) = ∏ k, (⨆ i, v (y k i)) ^ d' k := by
      rw [evalCone_chartMonomial, map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_pow, hc' k]
    have hve := finitePlace_evalCone_le v y hδ
    have hpos_e : 0 < v (evalCone y e') := FinitePlace.pos_iff.mpr he'y
    rw [ht', map_div₀, Real.log_div hpos_e.ne'
      ((FinitePlace.pos_iff.mpr hm'y).ne'), hvm,
      Real.log_prod (fun k _ ↦ (pow_pos (hMpos k) _).ne')]
    have hle : Real.log (v (evalCone y e')) ≤ ∑ k, (δ k : ℝ) * Real.log (⨆ i, v (y k i)) := by
      refine (Real.log_le_log hpos_e hve).trans ?_
      rw [Real.log_prod (fun k _ ↦ (pow_pos (hMpos k) _).ne')]
      simp only [Real.log_pow, le_refl]
    simp only [Real.log_pow]
    rw [← sub_nonneg]
    have hsum : ∑ k, (A.deg k : ℝ) * Real.log (⨆ i, v (y k i)) -
        (Real.log (v (evalCone y e')) - ∑ k, (d' k : ℝ) * Real.log (⨆ i, v (y k i))) =
        ∑ k, (δ k : ℝ) * Real.log (⨆ i, v (y k i)) - Real.log (v (evalCone y e')) := by
      have hd : ∀ k, (δ k : ℝ) = (A.deg k : ℝ) + (d' k : ℝ) := fun k ↦ by exact_mod_cast hδa k
      simp only [hd, add_mul, Finset.sum_add_distrib]
      ring
    rw [hsum]
    exact sub_nonneg.mpr hle

  have harch : ∀ σ : K →+* ℂ, Real.log ‖σ t‖ ≤ C + Real.log (A.metric fun k i ↦ σ (y k i)) := by
    intro σ
    set z : Cone n ℂ := fun k i ↦ σ (y k i)
    have hz : z ∈ P.points ℂ := sigma_mem_points P hx σ
    have hzc : ∀ k, z k (c k) ≠ 0 := fun k ↦ (map_ne_zero σ).mpr (hyc k)
    have hb := hs z hz c d e he hzc
    have hez : evalCone z e = σ (evalCone y e) := evalCone_map σ y e
    have hmz : evalCone z (chartMonomial c d) = σ (evalCone y (chartMonomial c d)) :=
      evalCone_map σ y _
    have hmet : 0 < A.metric z := A.metric_pos z hz.1
    have hmn : 0 < ‖σ (evalCone y (chartMonomial c d))‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hmy)
    have htn : 0 < ‖σ t‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ht)
    have hst : ‖σ t‖ = ‖σ (evalCone y e)‖ / ‖σ (evalCone y (chartMonomial c d))‖ := by
      rw [htdef, map_div₀, norm_div]
    have h1 : ‖σ t‖ ≤ Real.exp C * A.metric z := by
      rw [hez, hmz] at hb
      rw [hst, div_le_iff₀ hmn]
      rw [div_le_iff₀ (mul_pos hmn hmet)] at hb
      linarith
    calc Real.log ‖σ t‖ ≤ Real.log (Real.exp C * A.metric z) := Real.log_le_log htn h1
      _ = C + Real.log (A.metric z) := by rw [Real.log_mul (Real.exp_pos C).ne' hmet.ne', Real.log_exp]

  have hPF := sum_log_finitePlace_add_sum_log_embedding ht
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hsupp1 : (Function.support fun v : FinitePlace K ↦ Real.log (v t)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport ht).subset fun v hv h1 ↦ hv ?_
    have h1' : v t = 1 := h1
    show Real.log (v t) = 0
    rw [h1', Real.log_one]
  have hsupp2 := finite_support_height A x hx.1
  have hF : (∑ᶠ v : FinitePlace K, Real.log (v t)) ≤
      ∑ᶠ v : FinitePlace K, ∑ k, (A.deg k : ℝ) * Real.log (⨆ i, v (y k i)) :=
    finsum_le_finsum' hsupp1 hsupp2 hfin
  have hA : ∑ σ : K →+* ℂ, Real.log ‖σ t‖ ≤
      ∑ σ : K →+* ℂ, (C + Real.log (A.metric fun k i ↦ σ (y k i))) :=
    Finset.sum_le_sum fun σ _ ↦ harch σ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul] at hA
  have key : -(Module.finrank ℚ K : ℝ) * C ≤
      (∑ᶠ v : FinitePlace K, ∑ k, (A.deg k : ℝ) * Real.log (⨆ i, v (y k i))) +
        ∑ σ : K →+* ℂ, Real.log (A.metric fun k i ↦ σ (y k i)) := by
    linarith
  unfold height
  rw [le_inv_mul_iff₀ hdeg]
  have h2 : (Module.finrank ℚ K : ℝ) * -C = -(Module.finrank ℚ K : ℝ) * C := by ring
  rw [h2]
  exact key
end GroundTheory.Heights₂.Heights
