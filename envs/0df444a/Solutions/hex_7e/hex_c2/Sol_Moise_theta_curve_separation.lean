-- Prove2me | solution 1 for Moise.theta_curve_separation
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:48:30.390167+00:00
-- url     : https://prove2.me/submissions/3a8a579f-81f2-49f5-891d-be18094f6340

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Theorems.hex_d3.hex_ac.Thm_JordanCurve_jordan_curve_theorem
import Theorems.hex_87.hex_b2.Thm_DiestelGraphTheory_components_after_adding_Jordan_curve

open Set

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I01" => Set.Icc (0 : ℝ) 1

private def i0 : I01 := ⟨0, by norm_num⟩
private def i1 : I01 := ⟨1, by norm_num⟩

private lemma sphere_sq (p : Metric.sphere (0 : E2) 1) : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 := by
  have h := p.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private noncomputable def mkPt (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Metric.sphere (0 : E2) 1 :=
  ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using h⟩

@[simp] private lemma mkPt_0 (x y : ℝ) (h) : (mkPt x y h).1 0 = x := by simp [mkPt]
@[simp] private lemma mkPt_1 (x y : ℝ) (h) : (mkPt x y h).1 1 = y := by simp [mkPt]

private lemma sphere_ext {p q : Metric.sphere (0 : E2) 1} (h0 : p.1 0 = q.1 0)
    (h1 : p.1 1 = q.1 1) : p = q := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- the parameter `(1 - x)/2` clamped to `[0,1]` -/
private noncomputable def tt (x : ℝ) : I01 := Set.projIcc 0 1 zero_le_one ((1 - x) / 2)

private lemma tt_val {x : ℝ} (hx : x ^ 2 ≤ 1) : (tt x).1 = (1 - x) / 2 := by
  have h1 : -1 ≤ x := by nlinarith
  have h2 : x ≤ 1 := by nlinarith
  rw [tt, Set.projIcc_of_mem]
  constructor <;> linarith

private lemma mem_Ioo_iff (s : I01) : s ∈ Set.Ioo i0 i1 ↔ 0 < s.1 ∧ s.1 < 1 := Iff.rfl

private lemma not_mem_Ioo (s : I01) (h : s ∉ Set.Ioo i0 i1) : s = i0 ∨ s = i1 := by
  rw [mem_Ioo_iff] at h
  have := s.2
  by_cases h0 : s.1 = 0
  · exact Or.inl (Subtype.ext h0)
  · right
    apply Subtype.ext
    change s.1 = 1
    by_contra h1
    exact h ⟨lt_of_le_of_ne this.1 (Ne.symm h0), lt_of_le_of_ne this.2 h1⟩

/-- Two arcs with common endpoints and disjoint interiors form a Jordan curve. -/
private lemma exists_jordan_of_arcs (α β : I01 → E2) (hα : Continuous α) (hβ : Continuous β)
    (hiα : Function.Injective α) (hiβ : Function.Injective β)
    (h0 : α i0 = β i0) (h1 : α i1 = β i1)
    (hdisj : Disjoint (α '' Set.Ioo i0 i1) (β '' Set.Ioo i0 i1)) :
    ∃ γ : Metric.sphere (0 : E2) 1 → E2, Continuous γ ∧ Function.Injective γ ∧
      Set.range γ = Set.range α ∪ Set.range β := by
  classical
  have hend : ∀ s, s ∉ Set.Ioo i0 i1 → α s = β s := fun s hs => by
    rcases not_mem_Ioo s hs with rfl | rfl
    · exact h0
    · exact h1
  have cross : ∀ s s', α s = β s' → s = s' ∧ s ∉ Set.Ioo i0 i1 := by
    intro s s' h
    by_cases hs : s ∈ Set.Ioo i0 i1
    · by_cases hs' : s' ∈ Set.Ioo i0 i1
      · exact (Set.disjoint_left.mp hdisj ⟨s, hs, rfl⟩ ⟨s', hs', h.symm⟩).elim
      · have := hiα (h.trans (hend s' hs').symm)
        exact ⟨this, this ▸ hs'⟩
    · exact ⟨hiβ ((hend s hs).symm.trans h), hs⟩
  let T : Metric.sphere (0 : E2) 1 → I01 := fun p => tt (p.1 0)
  have hx2 (p : Metric.sphere (0 : E2) 1) : (p.1 0) ^ 2 ≤ 1 := by
    nlinarith [sphere_sq p, sq_nonneg (p.1 1)]
  have hT (p) : (T p).1 = (1 - p.1 0) / 2 := tt_val (hx2 p)
  have hTeq {p q} (h : T p = T q) : p.1 0 = q.1 0 := by
    have := congrArg Subtype.val h
    rw [hT, hT] at this
    linarith
  have hTIoo (p) (h : T p ∉ Set.Ioo i0 i1) : p.1 1 = 0 := by
    rw [mem_Ioo_iff, hT] at h
    have hs := sphere_sq p
    by_contra hy
    have hy2 : 0 < (p.1 1) ^ 2 := by positivity
    apply h
    constructor <;> nlinarith
  let γ : Metric.sphere (0 : E2) 1 → E2 := fun p =>
    if 0 ≤ p.1 1 then α (T p) else β (T p)
  have hc0 : Continuous fun p : Metric.sphere (0 : E2) 1 => p.1 0 := by fun_prop
  have hc1 : Continuous fun p : Metric.sphere (0 : E2) 1 => p.1 1 := by fun_prop
  have hTc : Continuous T := (continuous_projIcc).comp (by fun_prop)
  have hnotIoo (p) (hy : p.1 1 = 0) : T p ∉ Set.Ioo i0 i1 := by
    rw [mem_Ioo_iff, hT]
    have hs := sphere_sq p
    rw [hy] at hs
    rintro ⟨h1, h2⟩
    nlinarith
  have hyeq {p q : Metric.sphere (0 : E2) 1} (h0 : p.1 0 = q.1 0) :
      (p.1 1) ^ 2 = (q.1 1) ^ 2 := by
    have := sphere_sq p
    have := sphere_sq q
    rw [h0] at *
    linarith
  refine ⟨γ, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hα.comp hTc) (hβ.comp hTc) continuous_const hc1 ?_
    intro p hp
    exact hend (T p) (hnotIoo p hp.symm)
  · intro p q hpq
    simp only [γ] at hpq
    split_ifs at hpq with hp hq hq
    · have h0 := hTeq (hiα hpq)
      exact sphere_ext h0 (by nlinarith [hyeq h0])
    · obtain ⟨he, hn⟩ := cross _ _ hpq
      exact absurd (hTIoo q (he ▸ hn)) (by linarith)
    · obtain ⟨he, hn⟩ := cross _ _ hpq.symm
      exact absurd (hTIoo p (he ▸ hn)) (by linarith)
    · have h0 := hTeq (hiβ hpq)
      exact sphere_ext h0 (by nlinarith [hyeq h0])
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      simp only [γ]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · -- points above / below
      have hpt : ∀ s : I01, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          ∃ p : Metric.sphere (0 : E2) 1, T p = s ∧
            p.1 1 = sgn * Real.sqrt (1 - (1 - 2 * s.1) ^ 2) := by
        intro s sgn hsgn
        have hs := s.2
        have hnn : 0 ≤ 1 - (1 - 2 * s.1) ^ 2 := by nlinarith [hs.1, hs.2]
        have hsq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        refine ⟨mkPt (1 - 2 * s.1) (sgn * Real.sqrt (1 - (1 - 2 * s.1) ^ 2)) ?_, ?_, ?_⟩
        · rw [mul_pow, hsq, one_mul, Real.sq_sqrt hnn]; ring
        · apply Subtype.ext
          rw [hT, mkPt_0]; ring
        · rw [mkPt_1]
      rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · obtain ⟨p, hps, hpy⟩ := hpt s 1 (Or.inl rfl)
        refine ⟨p, ?_⟩
        simp only [γ, hpy, one_mul, Real.sqrt_nonneg, if_true, hps]
      · by_cases hs : s ∈ Set.Ioo i0 i1
        · obtain ⟨p, hps, hpy⟩ := hpt s (-1) (Or.inr rfl)
          refine ⟨p, ?_⟩
          have hpos : 0 < Real.sqrt (1 - (1 - 2 * s.1) ^ 2) := by
            rw [mem_Ioo_iff] at hs
            apply Real.sqrt_pos.mpr
            nlinarith [hs.1, hs.2]
          have hneg : ¬ (0 ≤ p.1 1) := by rw [hpy]; linarith
          simp only [γ, if_neg hneg, hps]
        · obtain ⟨p, hps, hpy⟩ := hpt s 1 (Or.inl rfl)
          refine ⟨p, ?_⟩
          simp only [γ, hpy, one_mul, Real.sqrt_nonneg, if_true, hps]
          exact hend s hs

private lemma arcs_end {α β : I01 → E2} (h0 : α i0 = β i0) (h1 : α i1 = β i1) :
    ∀ s, s ∉ Set.Ioo i0 i1 → α s = β s := fun s hs => by
  rcases not_mem_Ioo s hs with rfl | rfl
  · exact h0
  · exact h1

private lemma arcs_cross {α β : I01 → E2}
    (hiα : Function.Injective α) (hiβ : Function.Injective β)
    (h0 : α i0 = β i0) (h1 : α i1 = β i1)
    (hdisj : Disjoint (α '' Set.Ioo i0 i1) (β '' Set.Ioo i0 i1)) :
    ∀ s s', α s = β s' → s = s' ∧ s ∉ Set.Ioo i0 i1 := by
  intro s s' h
  by_cases hs : s ∈ Set.Ioo i0 i1
  · by_cases hs' : s' ∈ Set.Ioo i0 i1
    · exact (Set.disjoint_left.mp hdisj ⟨s, hs, rfl⟩ ⟨s', hs', h.symm⟩).elim
    · have := hiα (h.trans (arcs_end h0 h1 s' hs').symm)
      exact ⟨this, this ▸ hs'⟩
  · exact ⟨hiβ ((arcs_end h0 h1 s hs).symm.trans h), hs⟩

/-- In a set split into two disjoint open preconnected pieces, components are the pieces. -/
private lemma comp_eq_of_split {X : Type*} [TopologicalSpace X] {T A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hAc : IsPreconnected A) (hBc : IsPreconnected B)
    (hAB : Disjoint A B) (hcov : A ∪ B = T) {p : X} (hp : p ∈ A) :
    connectedComponentIn T p = A := by
  subst hcov
  apply Set.Subset.antisymm
  · rcases isPreconnected_connectedComponentIn.subset_or_subset hA hB hAB
      (connectedComponentIn_subset _ p) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hAB hp (h (mem_connectedComponentIn (Or.inl hp)))).elim
  · exact hAc.subset_connectedComponentIn hp subset_union_left

private lemma disjoint_comp {X : Type*} [TopologicalSpace X] {T : Set X} {p q : X}
    (h : connectedComponentIn T p ≠ connectedComponentIn T q) :
    Disjoint (connectedComponentIn T p) (connectedComponentIn T q) := by
  rw [Set.disjoint_left]
  intro z hzp hzq
  exact h ((connectedComponentIn_eq hzp).trans (connectedComponentIn_eq hzq).symm)

theorem solution
    (α₁ α₂ α₃ : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (h₁ : Continuous α₁) (h₂ : Continuous α₂) (h₃ : Continuous α₃)
    (hinj₁ : Function.Injective α₁) (hinj₂ : Function.Injective α₂) (hinj₃ : Function.Injective α₃)
    (h0₁₂ : α₁ ⟨0, by norm_num⟩ = α₂ ⟨0, by norm_num⟩)
    (h0₂₃ : α₂ ⟨0, by norm_num⟩ = α₃ ⟨0, by norm_num⟩)
    (h1₁₂ : α₁ ⟨1, by norm_num⟩ = α₂ ⟨1, by norm_num⟩)
    (h1₂₃ : α₂ ⟨1, by norm_num⟩ = α₃ ⟨1, by norm_num⟩)
    (hdisj₁₂ : Disjoint (α₁ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
      (α₂ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩))
    (hdisj₂₃ : Disjoint (α₂ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
      (α₃ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩))
    (hdisj₁₃ : Disjoint (α₁ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
      (α₃ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)) :
    ∃ U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U₁ ∧ IsOpen U₂ ∧ IsOpen U₃ ∧
      _root_.IsConnected U₁ ∧ _root_.IsConnected U₂ ∧ _root_.IsConnected U₃ ∧
      Disjoint U₁ U₂ ∧ Disjoint U₂ U₃ ∧ Disjoint U₁ U₃ ∧
      U₁ ∪ U₂ ∪ U₃ = (Set.range α₁ ∪ Set.range α₂ ∪ Set.range α₃)ᶜ := by
  classical
  have h0₁₃ : α₁ i0 = α₃ i0 := h0₁₂.trans h0₂₃
  have h1₁₃ : α₁ i1 = α₃ i1 := h1₁₂.trans h1₂₃
  -- two Jordan curves
  obtain ⟨γ₁₂, hγ₁₂c, hγ₁₂i, hγ₁₂r⟩ :=
    exists_jordan_of_arcs α₁ α₂ h₁ h₂ hinj₁ hinj₂ h0₁₂ h1₁₂ hdisj₁₂
  obtain ⟨γ₁₃, hγ₁₃c, hγ₁₃i, hγ₁₃r⟩ :=
    exists_jordan_of_arcs α₁ α₃ h₁ h₃ hinj₁ hinj₃ h0₁₃ h1₁₃ hdisj₁₃
  obtain ⟨A, B, hAo, hBo, hAc, hBc, -, -, hAB, hABcov, -, -⟩ :=
    JordanCurve.jordan_curve_theorem γ₁₂ hγ₁₂c hγ₁₂i
  obtain ⟨I, J, hIo, hJo, hIc, hJc, -, -, hIJ, hIJcov, hIfr, hJfr⟩ :=
    JordanCurve.jordan_curve_theorem γ₁₃ hγ₁₃c hγ₁₃i
  rw [hγ₁₂r] at hABcov
  rw [hγ₁₃r] at hIJcov hIfr hJfr
  set K := range α₁ ∪ range α₂ with hKdef
  set C := range α₁ ∪ range α₃ with hCdef
  -- `K ∩ C = range α₁`
  have hKC : K ∩ C = range α₁ := by
    apply Set.Subset.antisymm
    · rintro z ⟨hzK, hzC⟩
      rcases hzK with hz | ⟨s, rfl⟩
      · exact hz
      rcases hzC with hz | ⟨s', hs'⟩
      · exact hz
      obtain ⟨rfl, hn⟩ := arcs_cross hinj₂ hinj₃ h0₂₃ h1₂₃ hdisj₂₃ s s' hs'.symm
      exact ⟨s, arcs_end h0₁₂ h1₁₂ s hn⟩
    · exact fun z hz => ⟨Or.inl hz, Or.inl hz⟩
  -- `C \ K = α₃ '' (0,1)`
  have hCK : C \ K = α₃ '' Set.Ioo i0 i1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨hzC, hzK⟩
      rcases hzC with hz | ⟨s, rfl⟩
      · exact (hzK (Or.inl hz)).elim
      by_cases hs : s ∈ Set.Ioo i0 i1
      · exact ⟨s, hs, rfl⟩
      · exact (hzK (Or.inl ⟨s, arcs_end h0₁₃ h1₁₃ s hs⟩)).elim
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨Or.inr ⟨s, rfl⟩, ?_⟩
      rintro (⟨s', hs'⟩ | ⟨s', hs'⟩)
      · obtain ⟨rfl, hn⟩ := arcs_cross hinj₁ hinj₃ h0₁₃ h1₁₃ hdisj₁₃ s' s hs'
        exact hn hs
      · obtain ⟨rfl, hn⟩ := arcs_cross hinj₂ hinj₃ h0₂₃ h1₂₃ hdisj₂₃ s' s hs'
        exact hn hs
  -- transport to `ℂ`
  let φ : E2 ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have hKcpt : IsCompact K := (isCompact_range h₁).union (isCompact_range h₂)
  have hCcpt : IsCompact C := (isCompact_range h₁).union (isCompact_range h₃)
  have hres := DiestelGraphTheory.components_after_adding_Jordan_curve
    (φ '' K) (φ '' C) (φ '' I) (φ '' J)
    (hKcpt.image φ.continuous) (hCcpt.image φ.continuous)
    (by
      rw [← Set.image_inter φ.injective, hKC]
      exact (isPreconnected_range h₁).image _ φ.continuous.continuousOn)
    (by
      rw [← Set.image_sdiff φ.injective, hCK]
      exact (isPreconnected_Ioo.image _ h₃.continuousOn).image _ φ.continuous.continuousOn)
    (by
      rw [← Set.image_sdiff φ.injective, hCK]
      have hne : (Set.Ioo i0 i1).Nonempty := ⟨⟨1/2, by norm_num, by norm_num⟩,
        (mem_Ioo_iff _).mpr ⟨by norm_num, by norm_num⟩⟩
      exact Set.Nonempty.image φ (Set.Nonempty.image α₃ hne))
    (φ.isOpenMap _ hIo) (φ.isOpenMap _ hJo)
    (hIc.isPreconnected.image _ φ.continuous.continuousOn)
    (hJc.isPreconnected.image _ φ.continuous.continuousOn)
    ((Set.disjoint_image_iff φ.injective).mpr hIJ)
    (by rw [← Set.image_union, hIJcov, φ.image_compl])
    (by rw [← φ.image_frontier, hIfr])
    (by rw [← φ.image_frontier, hJfr])
  dsimp only at hres
  obtain ⟨D, ⟨pD, hpD, rfl⟩, hafter, hneq, hDI, hDJ⟩ := hres
  set T := (φ '' K ∪ φ '' C)ᶜ with hTdef
  have hTo : IsOpen T := ((hKcpt.image φ.continuous).union
    (hCcpt.image φ.continuous)).isClosed.isOpen_compl
  -- the two components before adding `C`
  set A' := φ '' A
  set B' := φ '' B
  have hA'o : IsOpen A' := φ.isOpenMap _ hAo
  have hB'o : IsOpen B' := φ.isOpenMap _ hBo
  have hA'c : IsConnected A' := hAc.image _ φ.continuous.continuousOn
  have hB'c : IsConnected B' := hBc.image _ φ.continuous.continuousOn
  have hA'B' : Disjoint A' B' := (Set.disjoint_image_iff φ.injective).mpr hAB
  have hcovK : A' ∪ B' = (φ '' K)ᶜ := by rw [← Set.image_union, hABcov, φ.image_compl]
  have hcompA : ∀ p ∈ A', connectedComponentIn (φ '' K)ᶜ p = A' := fun p hp =>
    comp_eq_of_split hA'o hB'o hA'c.isPreconnected hB'c.isPreconnected hA'B' hcovK hp
  have hcompB : ∀ p ∈ B', connectedComponentIn (φ '' K)ᶜ p = B' := fun p hp =>
    comp_eq_of_split hB'o hA'o hB'c.isPreconnected hA'c.isPreconnected hA'B'.symm
      ((Set.union_comm _ _).trans hcovK) hp
  have hbefore : ∀ F, F ∈ {F | ∃ p ∈ (φ '' K)ᶜ, F = connectedComponentIn (φ '' K)ᶜ p} →
      F = A' ∨ F = B' := by
    rintro F ⟨p, hp, rfl⟩
    rw [← hcovK] at hp
    rcases hp with hp | hp
    · exact Or.inl (hcompA p hp)
    · exact Or.inr (hcompB p hp)
  have hA'mem : A' ∈ {F | ∃ p ∈ (φ '' K)ᶜ, F = connectedComponentIn (φ '' K)ᶜ p} := by
    obtain ⟨p, hp⟩ := hA'c.nonempty
    exact ⟨p, hcovK ▸ Or.inl hp, (hcompA p hp).symm⟩
  have hB'mem : B' ∈ {F | ∃ p ∈ (φ '' K)ᶜ, F = connectedComponentIn (φ '' K)ᶜ p} := by
    obtain ⟨p, hp⟩ := hB'c.nonempty
    exact ⟨p, hcovK ▸ Or.inr hp, (hcompB p hp).symm⟩
  have hA'B'ne : A' ≠ B' := by
    intro h
    obtain ⟨p, hp⟩ := hA'c.nonempty
    exact Set.disjoint_left.mp hA'B' hp (h ▸ hp)
  -- the other component `Eo`
  obtain ⟨Eo, hEomem, hEoD, hEo⟩ : ∃ Eo,
      Eo ∈ {F | ∃ p ∈ (φ '' K)ᶜ, F = connectedComponentIn (φ '' K)ᶜ p} ∧
      Eo ≠ connectedComponentIn (φ '' K)ᶜ pD ∧
      ∀ F ∈ {F | ∃ p ∈ (φ '' K)ᶜ, F = connectedComponentIn (φ '' K)ᶜ p},
        F ≠ connectedComponentIn (φ '' K)ᶜ pD → F = Eo := by
    rcases hbefore _ ⟨pD, hpD, rfl⟩ with hD | hD
    · refine ⟨B', hB'mem, hD ▸ hA'B'ne.symm, fun F hF hFD => ?_⟩
      rcases hbefore F hF with h | h
      · exact (hFD (h.trans hD.symm)).elim
      · exact h
    · refine ⟨A', hA'mem, hD ▸ hA'B'ne, fun F hF hFD => ?_⟩
      rcases hbefore F hF with h | h
      · exact h
      · exact (hFD (h.trans hD.symm)).elim
  set D := connectedComponentIn (φ '' K)ᶜ pD
  have hafter' : ∀ F, F ∈ {F | ∃ p ∈ T, F = connectedComponentIn T p} ↔
      F = Eo ∨ F = D ∩ φ '' I ∨ F = D ∩ φ '' J := by
    intro F
    rw [hafter]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (⟨hF, hFD⟩ | h | h)
      · exact Or.inl (hEo F hF hFD)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl ⟨h ▸ hEomem, h ▸ hEoD⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hcompT : ∀ V, V = Eo ∨ V = D ∩ φ '' I ∨ V = D ∩ φ '' J →
      ∃ q ∈ T, V = connectedComponentIn T q := fun V hV => (hafter' V).mpr hV
  obtain ⟨q₁, hq₁, hV₁⟩ := hcompT Eo (Or.inl rfl)
  obtain ⟨q₂, hq₂, hV₂⟩ := hcompT (D ∩ φ '' I) (Or.inr (Or.inl rfl))
  obtain ⟨q₃, hq₃, hV₃⟩ := hcompT (D ∩ φ '' J) (Or.inr (Or.inr rfl))
  have hne12 : Eo ≠ D ∩ φ '' I := fun h => hDI (h ▸ hEomem)
  have hne13 : Eo ≠ D ∩ φ '' J := fun h => hDJ (h ▸ hEomem)
  have hcovT : Eo ∪ (D ∩ φ '' I) ∪ (D ∩ φ '' J) = T := by
    apply Set.Subset.antisymm
    · rw [hV₁, hV₂, hV₃]
      exact Set.union_subset (Set.union_subset (connectedComponentIn_subset _ _)
        (connectedComponentIn_subset _ _)) (connectedComponentIn_subset _ _)
    · intro x hx
      have hxc := mem_connectedComponentIn hx
      rcases (hafter' _).mp ⟨x, hx, rfl⟩ with h | h | h
      · exact Or.inl (Or.inl (h ▸ hxc))
      · exact Or.inl (Or.inr (h ▸ hxc))
      · exact Or.inr (h ▸ hxc)
  -- map back to the plane
  refine ⟨φ.symm '' Eo, φ.symm '' (D ∩ φ '' I), φ.symm '' (D ∩ φ '' J), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hV₁]; exact φ.symm.isOpenMap _ (hTo.connectedComponentIn)
  · rw [hV₂]; exact φ.symm.isOpenMap _ (hTo.connectedComponentIn)
  · rw [hV₃]; exact φ.symm.isOpenMap _ (hTo.connectedComponentIn)
  · rw [hV₁]
    exact (isConnected_connectedComponentIn_iff.mpr hq₁).image _ φ.symm.continuous.continuousOn
  · rw [hV₂]
    exact (isConnected_connectedComponentIn_iff.mpr hq₂).image _ φ.symm.continuous.continuousOn
  · rw [hV₃]
    exact (isConnected_connectedComponentIn_iff.mpr hq₃).image _ φ.symm.continuous.continuousOn
  · apply (Set.disjoint_image_iff φ.symm.injective).mpr
    rw [hV₁, hV₂]; exact disjoint_comp (hV₁ ▸ hV₂ ▸ hne12)
  · apply (Set.disjoint_image_iff φ.symm.injective).mpr
    rw [hV₂, hV₃]; exact disjoint_comp (hV₂ ▸ hV₃ ▸ hneq)
  · apply (Set.disjoint_image_iff φ.symm.injective).mpr
    rw [hV₁, hV₃]; exact disjoint_comp (hV₁ ▸ hV₃ ▸ hne13)
  · rw [← Set.image_union, ← Set.image_union, hcovT, hTdef, ← Set.image_union,
      ← φ.image_compl, show φ.symm '' (φ '' (K ∪ C)ᶜ) = (K ∪ C)ᶜ from φ.symm_image_image _]
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union, hKdef, hCdef]
    tauto
