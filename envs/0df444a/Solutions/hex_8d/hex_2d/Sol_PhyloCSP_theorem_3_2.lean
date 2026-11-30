-- Prove2me | solution 1 for PhyloCSP.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:24:36.933995+00:00
-- url     : https://prove2.me/submissions/1d120631-78b4-442b-840e-c0d5a3820a25

import Theorems.hex_c5.hex_cb.Thm_PhyloCSP_theorem_3_2_i
import Theorems.hex_15.hex_2e.Thm_PhyloCSP_theorem_3_2_ii_approx
import Theorems.hex_21.hex_1a.Thm_PhyloCSP_proposition_3_4
import Theorems.hex_7d.hex_5a.Thm_PhyloCSP_equation_2

set_option autoImplicit false

open scoped ENNReal

namespace PhyloCSP.MainAux
open PhyloCSP

theorem mixture_consistent (G : TreeTransformation) (m maxV : ℕ)
    (h : IsMixtureOfBasic G m maxV) : Consistent G := by
  obtain ⟨w, B, p, ν, -, -, hν, hlaw⟩ := h
  intro S T A hA hne
  ext Q'
  rw [PMF.map_apply]
  set g : (↥S → ↥S → ↥S → Bool) → ℝ≥0∞ := fun R => ∑ i, w i * basicRawLaw (B i) (p i) (ν i) T.1 R
    with hg
  have hgtree : ∀ R, ¬ IsTreeRel R → g R = 0 := by
    intro R hR; have := hlaw S T R; rw [dif_neg hR] at this; exact this
  set restr : (↥S → ↥S → ↥S → Bool) → (↥A → ↥A → ↥A → Bool) :=
    fun R a b c => R (inclEmb hA a) (inclEmb hA b) (inclEmb hA c) with hrestr
  -- rewrite the left side as a sum over raw relations
  have h1 : (∑' Q : Pattern ↥S, if Q' = Pattern.comap (inclEmb hA) Q then G.law S T Q else 0) =
      ∑ R ∈ Finset.univ.filter (fun R => restr R = Q'.1), g R := by
    rw [tsum_fintype, Finset.sum_filter]
    have hsplit : (∑ R : (↥S → ↥S → ↥S → Bool), if restr R = Q'.1 then g R else 0) =
        ∑ R ∈ Finset.univ.filter (fun R => IsTreeRel R), (if restr R = Q'.1 then g R else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun R _ => ?_)
      by_cases hR : IsTreeRel R
      · simp [hR]
      · simp [hR, hgtree R hR]
    rw [hsplit, Finset.sum_subtype (p := fun R => IsTreeRel R) _ (fun R => by simp)]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    have hQ := hlaw S T Q.1
    rw [dif_pos Q.2] at hQ
    have hiff : (Q' = Pattern.comap (inclEmb hA) Q) ↔ restr Q.1 = Q'.1 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; apply Subtype.ext; rw [← h]; rfl
    by_cases hc : restr Q.1 = Q'.1
    · rw [if_pos (hiff.2 hc), if_pos hc]
      show _ = ∑ i, w i * basicRawLaw (B i) (p i) (ν i) T.1 Q.1
      rw [hQ]
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
  refine Eq.trans ?_ (h1.trans ?_)
  · exact tsum_congr (fun Q => by congr)
  simp only [hg]
  rw [Finset.sum_comm]
  have h2 : ∀ i, (∑ R ∈ Finset.univ.filter (fun R => restr R = Q'.1),
      w i * basicRawLaw (B i) (p i) (ν i) T.1 R) =
      w i * basicRawLaw (B i) (p i) (ν i) (T.comap (inclEmb hA)).1 Q'.1 := by
    intro i
    rw [← Finset.mul_sum]
    congr 1
    exact proposition_3_4 (B i) (p i) (ν i) (hν i) S T A hA hne Q'.1
  simp only [h2]
  have hQ := hlaw A (T.comap (inclEmb hA)) Q'.1
  rw [dif_pos Q'.2] at hQ
  rw [hQ]

theorem toOuterMeasure_le_add_tv {β : Type} [Fintype β] (μ ν : PMF β) (E : Set β) :
    μ.toOuterMeasure E ≤ ν.toOuterMeasure E + ENNReal.ofReal (SamplingAC0.tvDist μ ν) := by
  classical
  have hμE : μ.toOuterMeasure E = ∑ x, E.indicator μ x := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hνE : ν.toOuterMeasure E = ∑ x, E.indicator ν x := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hμfin : ∀ x, μ x ≠ ⊤ := fun x => PMF.apply_ne_top μ x
  have hνfin : ∀ x, ν x ≠ ⊤ := fun x => PMF.apply_ne_top ν x
  have hsumμ : ∑ x, (μ x).toReal = 1 := by
    have h := PMF.tsum_coe μ; rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun x _ => hμfin x), h]; simp
  have hsumν : ∑ x, (ν x).toReal = 1 := by
    have h := PMF.tsum_coe ν; rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun x _ => hνfin x), h]; simp
  -- real inequality
  set a : β → ℝ := fun x => (μ x).toReal
  set b : β → ℝ := fun x => (ν x).toReal
  have key : ∑ x, E.indicator a x ≤ ∑ x, E.indicator b x + (1/2) * ∑ x, |a x - b x| := by
    have hE : ∑ x, E.indicator a x - ∑ x, E.indicator b x =
        ∑ x, E.indicator (fun x => a x - b x) x := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
    have hEc : ∑ x, E.indicator (fun x => a x - b x) x =
        - ∑ x, Eᶜ.indicator (fun x => a x - b x) x := by
      have htot : ∑ x, (a x - b x) = 0 := by
        rw [Finset.sum_sub_distrib]; simp only [a, b]; rw [hsumμ, hsumν]; ring
      have hs : ∑ x, (a x - b x) = ∑ x, E.indicator (fun x => a x - b x) x +
          ∑ x, Eᶜ.indicator (fun x => a x - b x) x := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
      linarith
    have h1 : ∑ x, E.indicator (fun x => a x - b x) x ≤ ∑ x, E.indicator (fun x => |a x - b x|) x :=
      Finset.sum_le_sum (fun x _ => by by_cases hx : x ∈ E <;> simp [Set.indicator, hx, le_abs_self])
    have h2 : - ∑ x, Eᶜ.indicator (fun x => a x - b x) x ≤
        ∑ x, Eᶜ.indicator (fun x => |a x - b x|) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun x _ => by
        by_cases hx : x ∈ E
        · simp [Set.indicator, hx]
        · simp only [Set.indicator, Set.mem_compl_iff, hx, not_false_eq_true, if_true]
          rw [neg_sub]; exact (le_abs_self _).trans (abs_sub_comm _ _).le)
    have h3 : ∑ x, E.indicator (fun x => |a x - b x|) x +
        ∑ x, Eᶜ.indicator (fun x => |a x - b x|) x = ∑ x, |a x - b x| := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
    linarith
  have hconvμ : ∑ x, E.indicator μ x = ENNReal.ofReal (∑ x, E.indicator a x) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      by_cases hx : x ∈ E <;> simp [Set.indicator, hx, a])]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx, a, ENNReal.ofReal_toReal (hμfin x)]
  have hconvν : ∑ x, E.indicator ν x = ENNReal.ofReal (∑ x, E.indicator b x) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by
      by_cases hx : x ∈ E <;> simp [Set.indicator, hx, b])]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx, b, ENNReal.ofReal_toReal (hνfin x)]
  rw [hμE, hνE, hconvμ, hconvν, ← ENNReal.ofReal_add
    (Finset.sum_nonneg (fun x _ => by by_cases hx : x ∈ E <;> simp [Set.indicator, hx, b]))
    (by unfold SamplingAC0.tvDist; positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold SamplingAC0.tvDist
  exact key

theorem pPred_sub_le (F G : TreeTransformation) (hF : Consistent F) (hG : Consistent G)
    (k : ℕ) (δ : ℝ)
    (htv : ∀ (S : Finset ℕ), S.card ≤ k → ∀ P : Pattern ↥S,
      SamplingAC0.tvDist (F.law S P) (G.law S P) ≤ δ)
    {n : ℕ} (hn : n ≤ k) (φ : Predicate n) :
    pPred F φ - ENNReal.ofReal δ ≤ pPred G φ := by
  set S : Finset ℕ := Finset.range n
  have hS : S.card = n := Finset.card_range n
  let e : Fin n ≃ ↥S := (Finset.equivFinOfCardEq hS).symm
  rw [equation_2 F hF φ S e, equation_2 G hG φ S e]
  refine le_iInf₂ (fun P hP => ?_)
  calc (⨅ P ∈ canonRelax φ, (F.law S (P.relabel e)).toOuterMeasure {Q | Q.relabel e.symm ∈ φ})
        - ENNReal.ofReal δ
      ≤ (F.law S (P.relabel e)).toOuterMeasure {Q | Q.relabel e.symm ∈ φ} - ENNReal.ofReal δ :=
        tsub_le_tsub_right (iInf₂_le P hP) _
    _ ≤ (G.law S (P.relabel e)).toOuterMeasure {Q | Q.relabel e.symm ∈ φ} := by
        rw [tsub_le_iff_right]
        calc _ ≤ (G.law S (P.relabel e)).toOuterMeasure {Q | Q.relabel e.symm ∈ φ} +
              ENNReal.ofReal (SamplingAC0.tvDist (F.law S (P.relabel e)) (G.law S (P.relabel e))) :=
              toOuterMeasure_le_add_tv _ _ _
          _ ≤ _ := by
              gcongr
              exact htv S (by rw [hS]; exact hn) _

end PhyloCSP.MainAux

open PhyloCSP PhyloCSP.MainAux in
theorem solution :
    (∀ F : TreeTransformation, ∃ Fh : TreeTransformation, Consistent Fh ∧
      ∀ L : ConstraintLanguage, pLang F L ≤ pLang Fh L) ∧
    (∀ F : TreeTransformation, Consistent F → ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ →
      ∃ G : TreeTransformation, (∃ m maxV : ℕ, IsMixtureOfBasic G m maxV) ∧
        (∀ (S : Finset ℕ), S.card ≤ k → ∀ P : Pattern ↥S,
          SamplingAC0.tvDist (F.law S P) (G.law S P) ≤ δ) ∧
        ∀ L : ConstraintLanguage, (∀ i, L.arity i ≤ k) →
          pLang F L - ENNReal.ofReal δ ≤ pLang G L) := by
  refine ⟨theorem_3_2_i, ?_⟩
  intro F hF k _ δ hδ
  obtain ⟨G, ⟨m, maxV, hmix⟩, htv⟩ := theorem_3_2_ii_approx F hF k δ hδ
  refine ⟨G, ⟨m, maxV, hmix⟩, htv, ?_⟩
  intro L hL
  have hG := mixture_consistent G m maxV hmix
  unfold pLang
  refine le_iInf (fun i => ?_)
  calc (⨅ j, pPred F (L.sat j)) - ENNReal.ofReal δ ≤ pPred F (L.sat i) - ENNReal.ofReal δ :=
        tsub_le_tsub_right (iInf_le _ i) _
    _ ≤ pPred G (L.sat i) := pPred_sub_le F G hF hG k δ htv (hL i) (L.sat i)
