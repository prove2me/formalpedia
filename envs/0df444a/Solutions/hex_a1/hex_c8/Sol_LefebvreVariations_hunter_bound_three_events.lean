-- Prove2me | solution 1 for LefebvreVariations.hunter_bound_three_events
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:04:38.637656+00:00
-- url     : https://prove2.me/submissions/278ba120-c23e-4ed1-9232-26cde28634e3

import Mathlib

set_option autoImplicit false

open MeasureTheory


/-- The case `r = 3` events of `KallMayerSLP.Bonferroni.eq_3_16_hunter_bound` (Hunter's bound): for events
`B₀, B₁, B₂` and any choice of "parents" `parent j < j` for `j = 1, 2` (so `parent 1 = 0` and `parent 2 ∈ {0, 1}`),
`P(B₀ ∪ B₁ ∪ B₂) = P(B₀) + Σ_{j=1,2} P(B₀ᶜ ∩ ⋯ ∩ B_{j−1}ᶜ ∩ B_j) ≤ P(B₀) + Σ_{j=1,2} P(B_{parent j}ᶜ ∩ B_j)
= Σ_j P(B_j) − Σ_{j=1,2} P(B_{parent j} ∩ B_j)`.
Source: D. Hunter, *An upper bound for the probability of a union*, J. Appl. Probability 13 (1976), 597–603 (cited from
memory); the statement is the parent's (eq. (3.16) of Kall–Mayer, *Stochastic Linear Programming*, 2005) for `r = 3`. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Fin 3 → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (parent : Fin 3 → Fin 3) (hparent : ∀ j : Fin 3, 0 < (j : ℕ) → parent j < j) :
    μ.real (⋃ i, B i) =
        μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) ∧
      μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) ≤
        μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((B (parent j))ᶜ ∩ B j) ∧
      μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((B (parent j))ᶜ ∩ B j) =
        ∑ j, μ.real (B j) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real (B (parent j) ∩ B j) := by
  rw [show B ⟨0, by norm_num⟩ = B (0 : Fin 3) from rfl]
  have hB0 : MeasurableSet (B 0) := hB 0
  have hB1 : MeasurableSet (B 1) := hB 1
  have hB2 : MeasurableSet (B 2) := hB 2
  have hsum : ∀ f : Fin 3 → ℝ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)), f j = f 1 + f 2 := by
    intro f
    have h : Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)) = {1, 2} := by decide
    rw [h]
    simp
  have hsum_all : ∀ f : Fin 3 → ℝ, ∑ j, f j = f 0 + f 1 + f 2 := by
    intro f
    rw [Fin.sum_univ_three]
  have hinter1 : (⋂ i, ⋂ (_ : i < (1 : Fin 3)), (B i)ᶜ) = (B 0)ᶜ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro h
      exact h 0 (by norm_num)
    · intro h i hi
      have hii : i = 0 := by
        fin_cases i
        · rfl
        · norm_num at hi
        · norm_num at hi
      subst hii
      exact h
  have hinter2 : (⋂ i, ⋂ (_ : i < (2 : Fin 3)), (B i)ᶜ) = (B 0)ᶜ ∩ (B 1)ᶜ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h 0 (by decide), h 1 (by decide)⟩
    · rintro ⟨h0, h1⟩ i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact absurd hi (by decide)
  have hp1 : parent 1 = 0 := by
    have h1 : (parent 1).val < 1 := hparent 1 (by decide)
    apply Fin.ext
    simp
    omega
  have hp2or : parent 2 = 0 ∨ parent 2 = 1 := by
    have h2 : (parent 2).val < 2 := hparent 2 (by decide)
    have hv : (parent 2).val = 0 ∨ (parent 2).val = 1 := by omega
    rcases hv with h | h
    · left
      apply Fin.ext
      simp [h]
    · right
      apply Fin.ext
      simp [h]
  have hcompl : ∀ p j : Fin 3,
      μ.real ((B p)ᶜ ∩ B j) = μ.real (B j) - μ.real (B p ∩ B j) := by
    intro p j
    have hunion : B j = (B p ∩ B j) ∪ ((B p)ᶜ ∩ B j) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint (B p ∩ B j) ((B p)ᶜ ∩ B j) := by
      rw [Set.disjoint_left]
      rintro x ⟨hx, -⟩ ⟨hx2, -⟩
      exact hx2 hx
    have hmeas : μ.real (B j) = μ.real (B p ∩ B j) + μ.real ((B p)ᶜ ∩ B j) := by
      conv_lhs => rw [hunion]
      exact measureReal_union hdisj ((hB p).compl.inter (hB j))
    linarith
  have hA1meas : MeasurableSet ((B 0)ᶜ ∩ B 1) := hB0.compl.inter hB1
  have hA2meas : MeasurableSet (((B 0)ᶜ ∩ (B 1)ᶜ) ∩ B 2) :=
    (hB0.compl.inter hB1.compl).inter hB2
  have hu : (⋃ i, B i) = B 0 ∪ ((B 0)ᶜ ∩ B 1) ∪ (((B 0)ᶜ ∩ (B 1)ᶜ) ∩ B 2) := by
    have hu1 : (⋃ i, B i) = B 0 ∪ B 1 ∪ B 2 := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> simp_all
      · rintro ((h | h) | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
    rw [hu1]
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hd01 : Disjoint (B 0) ((B 0)ᶜ ∩ B 1) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx2, -⟩
    exact hx2 hx
  have hd2 : Disjoint (B 0 ∪ ((B 0)ᶜ ∩ B 1)) (((B 0)ᶜ ∩ (B 1)ᶜ) ∩ B 2) := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx2
    · exact hx2.1.1 hx
    · exact hx2.1.2 hx.2
  have hmeasure_union :
      μ.real (⋃ i, B i) =
        μ.real (B 0) + μ.real ((B 0)ᶜ ∩ B 1) + μ.real (((B 0)ᶜ ∩ (B 1)ᶜ) ∩ B 2) := by
    rw [hu, measureReal_union hd2 hA2meas, measureReal_union hd01 hA1meas]
  have hmono2 : μ.real (((B 0)ᶜ ∩ (B 1)ᶜ) ∩ B 2) ≤ μ.real ((B (parent 2))ᶜ ∩ B 2) := by
    rcases hp2or with h | h
    · rw [h]
      exact measureReal_mono (fun x hx => ⟨hx.1.1, hx.2⟩)
    · rw [h]
      exact measureReal_mono (fun x hx => ⟨hx.1.2, hx.2⟩)
  refine ⟨?_, ?_, ?_⟩
  · simp only [hsum]
    rw [hinter1, hinter2]
    linarith [hmeasure_union]
  · simp only [hsum]
    rw [hinter1, hinter2, hp1]
    linarith [hmono2]
  · simp only [hsum, hsum_all]
    rw [hcompl (parent 1) 1, hcompl (parent 2) 2]
    ring

