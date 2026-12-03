-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__ptsIntegral_map_b0b604a893c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:33:43.135583+00:00
-- url     : https://prove2.me/submissions/1728e24b-13c6-4ff2-b1bf-6e7b9c3632cc

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Theorems.hex_4a.hex_4f.Thm_P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8
import Theorems.hex_30.hex_df.Thm_P2M_CoverDenseAlt_Rename__out_eq_2208c1f4a791
import Theorems.hex_e2.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_homogProof_96456b6f5381


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
namespace CoverDenseAlt.Rename₂
theorem _root_.solution [Nonempty K] (V : Ideal (MRing ι)) (hV : IsMultiHomogIdeal V)
    (hfin : Finite (projPts V)) (g : ((Σ k, ι k) → ℂ) → ℝ) (g' : ((Σ k, ι' k) → ℂ) → ℝ)
    (hg : ∀ (c : K → ℂ) (z : (Σ k, ι' k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts (V.map (ren e)) →
      g' (fun p => c p.1 * z p) = g' z)
    (hgg : ∀ z ∈ mcPts (V.map (ren e)), g' z = g (pull e z)) :
    ptsIntegral (V.map (ren e)) (Fin.elim0 : Fin 0 → ((Σ k, ι' k) → ℂ) → ℝ) g' =
      ptsIntegral V (Fin.elim0 : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ) g := by
  have hg0 : ∀ (c : K → ℂ) (z : (Σ k, ι k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts V →
      g (fun p => c p.1 * z p) = g z := by
    intro c z hc hz
    obtain ⟨z', hz'⟩ := (ptsEquiv e V).surjective ⟨z, hz⟩
    have hz'' : pull e z'.1 = z := congrArg Subtype.val hz'
    have hmem : (fun p : Σ k, ι' k => c p.1 * z'.1 p) ∈ mcPts (V.map (ren e)) := by
      obtain ⟨S, hS, hVS⟩ := homogIdeal_map e hV
      refine ⟨fun k => ?_, fun f hf => ?_⟩
      · obtain ⟨i, hi⟩ := z'.2.1 k
        exact ⟨i, mul_ne_zero (hc k) hi⟩
      · have hle : Ideal.span S ≤ RingHom.ker ((eval fun p : Σ k, ι' k => c p.1 * z'.1 p).comp
            (map (Int.castRingHom ℂ))) := by
          refine Ideal.span_le.2 fun t ht => ?_
          obtain ⟨a, ha⟩ := hS t ht
          have h0 := z'.2.2 t (hVS ▸ Ideal.subset_span ht)
          change eval _ (map _ t) = 0
          rw [eval_map, eval₂_eq'] at h0 ⊢
          have : ∀ m ∈ t.support, (Int.castRingHom ℂ) (coeff m t) * ∏ p : Σ k, ι' k, (c p.1 * z'.1 p) ^ m p =
              (∏ k, c k ^ a k) * ((Int.castRingHom ℂ) (coeff m t) * ∏ p, z'.1 p ^ m p) := by
            intro m hm
            have h1 : ∏ p : Σ k, ι' k, c p.1 ^ m p = ∏ k, c k ^ a k := by
              rw [Fintype.prod_sigma]
              refine Finset.prod_congr rfl fun k _ => ?_
              show ∏ i, c k ^ m ⟨k, i⟩ = _
              rw [Finset.prod_pow_eq_pow_sum, ha m hm k]
            simp only [mul_pow, Finset.prod_mul_distrib, h1]
            ring
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
        exact hle (hVS ▸ hf)
    rw [← hz'', ← hgg _ z'.2, ← hg c _ hc z'.2, hgg _ hmem]
    rfl
  haveI := hfin
  rw [PtsIntegralPoints.homogProof K ι V g hV hfin hg0,
    PtsIntegralPoints.homogProof K ι' _ g' (homogIdeal_map e hV) (Finite.of_equiv _ (projEquiv e V).symm) hg,
    ← finsum_comp_equiv (projEquiv e V)]
  refine finsum_congr fun q => ?_
  induction q using Quot.ind with
  | mk z =>
    rw [out_eq _ g' hg z, hgg _ z.2]
    exact (out_eq V g hg0 (ptsEquiv e V z)).symm
end CoverDenseAlt.Rename₂
