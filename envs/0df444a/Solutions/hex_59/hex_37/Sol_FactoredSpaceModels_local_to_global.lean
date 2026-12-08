-- Prove2me | solution 1 for FactoredSpaceModels.local_to_global
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:20:33.636484+00:00
-- url     : https://prove2.me/submissions/1d2b469d-ee7e-4576-8352-8b1989d43e9b

import Mathlib
import Definitions.hex_73.hex_22.Def_FactoredSpaceModels_FactorizingDistributions

open Classical Finset BigOperators FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

/-- The finite-sum presentation used by coordinate and polynomial proofs. -/
private lemma PMF.toOuterMeasure_apply_eq_sum_filter {Ω : Type*} [Fintype Ω] (P : PMF Ω) (S : Set Ω) :
    P.toOuterMeasure S = ∑ ω ∈ Finset.univ.filter (· ∈ S), P ω := by
  simp [PMF.toOuterMeasure_apply_fintype, Finset.sum_filter, Set.indicator_apply]

private lemma PMF.toOuterMeasure_apply_ne_top {Ω : Type*} (p : PMF Ω) (S : Set Ω) :
    p.toOuterMeasure S ≠ ⊤ := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  exact ne_top_of_le_ne_top (huniv.trans_ne ENNReal.one_ne_top)
    (p.toOuterMeasure.mono (Set.subset_univ S))

/-- Build a factorizing PMF from a family of marginals. -/
private noncomputable def mkProdPMF (m : ∀ i : I, PMF (Ω.Factor i)) : PMF Ω :=
  PMF.ofFintype (fun ω => ∏ i, m i (ω i)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => by
      have := (m i).tsum_coe; rw [tsum_fintype] at this; exact this))

private lemma mkProdPMF_apply (m : ∀ i : I, PMF (Ω.Factor i)) (ω : Ω) :
    mkProdPMF m ω = ∏ i, m i (ω i) := by
  simp [mkProdPMF, PMF.ofFintype_apply]

private lemma mkProdPMF_marginal (m : ∀ i : I, PMF (Ω.Factor i)) (i₀ : I) :
    marginal (mkProdPMF m) i₀ = m i₀ := by
  ext x
  simp only [marginal, PMF.ofFintype_apply]
  simp_rw [mkProdPMF_apply m]
  let f : (i : I) → Ω.Factor i → ENNReal :=
    fun i y => if h : i = i₀ then (if h ▸ y = x then m i₀ (h ▸ y) else 0) else m i y
  have hf : ∀ ω : Ω, (if ω i₀ = x then ∏ i, m i (ω i) else 0) = ∏ i, f i (ω i) := by
    intro ω; simp only [f]; split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [dif_neg hi]
    · symm; apply Finset.prod_eq_zero (Finset.mem_univ i₀); simp [h]
  simp_rw [hf, ← Fintype.prod_sum]
  have norm0 : ∑ y : Ω.Factor i₀, f i₀ y = m i₀ x := by
    simp only [f, dif_pos rfl]; exact Finset.sum_ite_eq' Finset.univ x (m i₀) |>.trans (by simp)
  have norm_ne : ∀ i, i ≠ i₀ → ∑ y : Ω.Factor i, f i y = 1 := by
    intro i hi; simp only [f, dif_neg hi]
    have := (m i).tsum_coe; rwa [tsum_fintype] at this
  rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [norm_ne i hi]) (by simp)]
  exact norm0

private theorem mkProdPMF_factorizes (m : ∀ i : I, PMF (Ω.Factor i)) :
    Factorizes (mkProdPMF m) := by
  intro ω
  rw [mkProdPMF_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [mkProdPMF_marginal]

/-- The interpolated marginals `(1-λ)·m_i + λ·m'_i`, for `λ ∈ [0,1]`. -/
private noncomputable def interpMarg (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1)
    (i : I) : PMF (Ω.Factor i) :=
  PMF.ofFintype (fun y => (1 - lam) * m i y + lam * m' i y) (by
    have h1 : ∑ y, m i y = 1 := by have := (m i).tsum_coe; rwa [tsum_fintype] at this
    have h2 : ∑ y, m' i y = 1 := by have := (m' i).tsum_coe; rwa [tsum_fintype] at this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, mul_one, mul_one,
      tsub_add_cancel_of_le hlam])

/-- The interpolated product distribution `R^λ = ⨂_i ((1-λ)·m_i + λ·m'_i)`. -/
private noncomputable def interpPMF (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) :
    PMF Ω := mkProdPMF (interpMarg m m' lam hlam)

private lemma interpPMF_factorizes (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) :
    Factorizes (interpPMF m m' lam hlam) := mkProdPMF_factorizes _

open Polynomial in
/-- `R^λ(S)`, viewed as a real polynomial in `λ` (`lemma:obtain_polynomial`). -/
private noncomputable def interpPoly (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω) :
    Polynomial ℝ :=
  ∑ ω ∈ Finset.univ.filter (· ∈ S),
    ∏ i : I, ((1 - Polynomial.X) * Polynomial.C ((m i (ω i)).toReal)
      + Polynomial.X * Polynomial.C ((m' i (ω i)).toReal))
private lemma interpPoly_eval (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (interpPoly m m' S).eval t
      = ((interpPMF m m' (ENNReal.ofReal t) hlam1).toOuterMeasure S).toReal := by
  have hlamR : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht0
  have hsubR : (1 - ENNReal.ofReal t).toReal = 1 - t := by
    rw [ENNReal.toReal_sub_of_le hlam1 ENNReal.one_ne_top, hlamR, ENNReal.toReal_one]
  have hpt : ∀ ω : Ω,
      (interpPMF m m' (ENNReal.ofReal t) hlam1 ω).toReal
        = ∏ i : I, ((1 - t) * (m i (ω i)).toReal + t * (m' i (ω i)).toReal) := by
    intro ω
    rw [interpPMF, mkProdPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [interpMarg, PMF.ofFintype_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hsubR, hlamR]
  simp only [interpPoly, PMF.toOuterMeasure_apply_eq_sum_filter, Polynomial.eval_finsetSum]
  rw [ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [hpt ω]
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]

private lemma toOuterMeasure_mkProdPMF_marginal (P : PMF Ω) (hP : Factorizes P)
    (S : Set Ω) : (mkProdPMF (marginal P)).toOuterMeasure S = P.toOuterMeasure S := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  exact Finset.sum_congr rfl (fun ω _ => by rw [mkProdPMF_apply, ← hP])

private lemma interpPMF_congr_lam (m m' : ∀ i : I, PMF (Ω.Factor i)) {lam lam' : ENNReal}
    (h : lam ≤ 1) (h' : lam' ≤ 1) (heq : lam = lam') :
    interpPMF m m' lam h = interpPMF m m' lam' h' := by subst heq; rfl

private lemma interpPMF_zero (m m' : ∀ i : I, PMF (Ω.Factor i)) (h : (0 : ENNReal) ≤ 1) :
    interpPMF m m' 0 h = mkProdPMF m := by
  ext ω
  rw [interpPMF, mkProdPMF_apply, mkProdPMF_apply]
  exact Finset.prod_congr rfl (fun i _ => by simp [interpMarg, PMF.ofFintype_apply])

private lemma interpPMF_one (m m' : ∀ i : I, PMF (Ω.Factor i)) (h : (1 : ENNReal) ≤ 1) :
    interpPMF m m' 1 h = mkProdPMF m' := by
  ext ω
  rw [interpPMF, mkProdPMF_apply, mkProdPMF_apply]
  exact Finset.prod_congr rfl (fun i _ => by simp [interpMarg, PMF.ofFintype_apply])

private lemma toReal_mul_eq_iff {a b c d : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) : a.toReal * b.toReal = c.toReal * d.toReal ↔ a * b = c * d := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ha hb) (ENNReal.mul_ne_top hc hd)

/-- The conditional-independence defect `P(A∩C)P(B∩C) − P(A∩B∩C)P(C)` along the interpolation,
    as a real polynomial in `λ` (`lemma:obtain_polynomial`, ~1125). -/
private noncomputable def indepPoly (m m' : ∀ i : I, PMF (Ω.Factor i)) (A B C : Set Ω) :
    Polynomial ℝ :=
  interpPoly m m' (A ∩ C) * interpPoly m m' (B ∩ C)
    - interpPoly m m' (A ∩ B ∩ C) * interpPoly m m' C

private lemma indepPoly_eval_eq_zero_iff (m m' : ∀ i : I, PMF (Ω.Factor i)) (A B C : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (indepPoly m m' A B C).eval t = 0 ↔
      CondIndepEvents (interpPMF m m' (ENNReal.ofReal t) hlam1) A B C := by
  rw [indepPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, interpPoly_eval m m' _ t ht0 hlam1]
  rw [sub_eq_zero]
  apply toReal_mul_eq_iff <;> apply PMF.toOuterMeasure_apply_ne_top

private lemma local_to_global_coordinates {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Q : PMF Ω) (hQ : Factorizes Q) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ P : PMF Ω, Factorizes P →
      (∀ ω, |(P ω).toReal - (Q ω).toReal| < ε) →
      CondIndep P X Y Z) :
    ∀ P : PMF Ω, Factorizes P → CondIndep P X Y Z := by
  intro P hP x y z
  set q := marginal Q with hqdef
  set p := marginal P with hpdef
  set A : Set Ω := {ω | X ω = x} with hA
  set B : Set Ω := {ω | Y ω = y} with hB
  set Cc : Set Ω := {ω | Z ω = z} with hC
  have hpt : ∀ (t : ℝ) (ht0 : 0 ≤ t) (h1 : ENNReal.ofReal t ≤ 1) (ω : Ω),
      (interpPoly q p {ω}).eval t = (interpPMF q p (ENNReal.ofReal t) h1 ω).toReal := by
    intro t ht0 h1 ω
    rw [interpPoly_eval q p {ω} t ht0 h1, PMF.toOuterMeasure_apply_singleton]
  -- A continuity modulus: the total deviation from `Q` is continuous and vanishes at `λ = 0`.
  set F : ℝ → ℝ :=
    fun t => ∑ ω : Ω, |(interpPoly q p {ω}).eval t - (Q ω).toReal| with hF
  have hFcont : Continuous F :=
    continuous_finsetSum _ (fun ω _ => ((Polynomial.continuous _).sub continuous_const).abs)
  have hz : ENNReal.ofReal (0 : ℝ) = 0 := by simp
  have h0le : ENNReal.ofReal (0 : ℝ) ≤ 1 := by simp
  have hF0 : F 0 = 0 := by
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    rw [hpt 0 le_rfl h0le ω,
      (interpPMF_congr_lam q p h0le zero_le_one hz).trans (interpPMF_zero q p zero_le_one),
      mkProdPMF_apply, hqdef, ← hQ, sub_self, abs_zero]
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.continuous_iff.mp hFcont) 0 ε hε
  set ρ : ℝ := min δ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hδ0 one_pos
  -- On the interval `(0, ρ)` the defect polynomial vanishes.
  have hroot : ∀ t ∈ Set.Ioo (0 : ℝ) ρ, (indepPoly q p A B Cc).IsRoot t := by
    rintro t ⟨ht0, htρ⟩
    have ht0' : 0 ≤ t := le_of_lt ht0
    have ht1 : t ≤ 1 := le_trans (le_of_lt htρ) (min_le_right _ _)
    have h1 : ENNReal.ofReal t ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal ht1
    have hclose : ∀ ω, |(interpPMF q p (ENNReal.ofReal t) h1 ω).toReal - (Q ω).toReal| < ε := by
      intro ω
      have hd : dist (F t) (F 0) < ε :=
        hδ t (by simpa [Real.dist_eq, abs_of_pos ht0] using lt_of_lt_of_le htρ (min_le_left _ _))
      rw [hF0, Real.dist_eq, sub_zero] at hd
      have hle : |(interpPoly q p {ω}).eval t - (Q ω).toReal| ≤ F t := by
        simp only [hF]
        exact Finset.single_le_sum
          (f := fun a => |(interpPoly q p {a}).eval t - (Q a).toReal|)
          (fun a _ => abs_nonneg _) (Finset.mem_univ ω)
      rw [← hpt t ht0' h1 ω]
      exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hd)
    exact (indepPoly_eval_eq_zero_iff q p A B Cc t ht0' h1).mpr
      (hLocal _ (interpPMF_factorizes q p _ h1) hclose x y z)
  have hzero : indepPoly q p A B Cc = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hρ0).mono hroot)
  -- Evaluate at `λ = 1`, which is `P` itself.
  have ho : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  have h1le : ENNReal.ofReal (1 : ℝ) ≤ 1 := le_of_eq ho
  have hfin := (indepPoly_eval_eq_zero_iff q p A B Cc 1 zero_le_one h1le).mp (by
    rw [hzero]; simp)
  rw [(interpPMF_congr_lam q p h1le le_rfl ho).trans (interpPMF_one q p le_rfl)] at hfin
  dsimp only [CondIndepEvents] at hfin
  rw [toOuterMeasure_mkProdPMF_marginal P hP, toOuterMeasure_mkProdPMF_marginal P hP, toOuterMeasure_mkProdPMF_marginal P hP,
    toOuterMeasure_mkProdPMF_marginal P hP] at hfin
  exact hfin

/-- Paper Lemma 6.5, with its Euclidean neighborhood of a factorizing distribution. -/
theorem solution {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Q : FactorizingDistribution (Ω := Ω)) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ Q' : FactorizingDistribution (Ω := Ω),
      dist (WithLp.toLp 2 Q.coordinates) (WithLp.toLp 2 Q'.coordinates) < ε →
        CondIndep Q'.pmf X Y Z) :
    ∀ P : FactorizingDistribution (Ω := Ω), CondIndep P.pmf X Y Z := by
  have hc : Continuous (fun f : Ω → ℝ =>
      (WithLp.toLp 2 f : EuclideanSpace ℝ Ω)) :=
    PiLp.continuous_toLp _ _
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuous_iff.mp hc) Q.coordinates ε hε
  intro P
  apply local_to_global_coordinates X Y Z Q.pmf Q.factorizes δ hδ _ P.pmf P.factorizes
  intro R hR hclose
  apply hLocal ⟨R, hR⟩
  rw [dist_comm]
  apply hball
  exact (dist_pi_lt_iff hδ).mpr (fun ω => by
    simpa [Real.dist_eq, FactorizingDistribution.coordinates] using hclose ω)
