-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_strong_markov_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:48:45.02634+00:00
-- url     : https://prove2.me/submissions/a0cfbe9a-45bb-4d53-8c20-7fe4151c81b8

import Theorems.hex_2d.hex_40.Thm_MFIrrev_Equilibrium_Xbar_markov

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevXSM
open MFIrrev.Equilibrium Function

theorem xsm_main (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (p : ℕ) (x : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ)
    (hτd : ∀ ω (s : ℝ≥0), τ ω = s → ∃ k : ℕ, s = (k : ℝ≥0) / 2 ^ p)
    {γ : Type} [MeasurableSpace γ] (Z : Ω → γ) (hZ : Measurable[hτ.measurableSpace] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Φ (Z ω) (fun r => Xbar m S x ((τ ω).untopD 0 + r) ω)
        (fun r => S.ε ((τ ω).untopD 0 + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in {ω | τ ω ≠ ⊤ ∧ S.ε ((τ ω).untopD 0) ω = j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((τ ω).untopD 0) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by
  classical
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨z0⟩⟩
  · haveI : IsEmpty Ω := ⟨fun ω => hγ.elim (Z ω)⟩
    simp [Measure.eq_zero_of_isEmpty P]
  set t : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) / 2 ^ p with ht
  set A : ℕ → Set Ω := fun k => {ω | τ ω = ((t k : ℝ≥0) : WithTop ℝ≥0)} with hA
  have hAm : ∀ k, MeasurableSet[S.ℱ (t k)] (A k) := fun k => hτ.measurableSet_eq (t k)
  have hAm' : ∀ k, MeasurableSet (A k) := fun k => S.ℱ.le _ _ (hAm k)
  have ht_inj : ∀ k k', t k = t k' → k = k' := by
    intro k k' h
    simp only [ht] at h
    rw [div_left_inj' (pow_ne_zero _ two_ne_zero)] at h
    exact_mod_cast h
  have hdisj : Pairwise (Disjoint on A) := by
    intro k k' hkk'
    refine Set.disjoint_left.mpr fun ω h1 h2 => hkk' (ht_inj k k' ?_)
    simp only [hA, mem_setOf_eq] at h1 h2
    rw [h1] at h2
    exact_mod_cast h2
  have hunt : ∀ k, ∀ ω ∈ A k, (τ ω).untopD 0 = t k := by
    intro k ω hω
    simp only [hA, mem_setOf_eq] at hω
    rw [hω, WithTop.untopD_coe]
  have hεm : ∀ k (j : Fin 2), MeasurableSet (S.ε (t k) ⁻¹' {j}) := fun k j =>
    S.ℱ.le _ _ ((hS.2.2.2.1.1 (t k)) (measurableSet_singleton j))
  -- the union decompositions
  have hunion : {ω | τ ω ≠ ⊤} = ⋃ k, A k := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, hA]
    constructor
    · intro h
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp h
      obtain ⟨k, hk⟩ := hτd ω s hs.symm
      exact ⟨k, by rw [← hs, hk]⟩
    · rintro ⟨k, hk⟩
      rw [hk]
      exact WithTop.coe_ne_top
  have hunionj : ∀ j : Fin 2, {ω | τ ω ≠ ⊤ ∧ S.ε ((τ ω).untopD 0) ω = j} =
      ⋃ k, (A k ∩ S.ε (t k) ⁻¹' {j}) := by
    intro j
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h, hj⟩
      have h' : ω ∈ {ω | τ ω ≠ ⊤} := h
      rw [hunion, mem_iUnion] at h'
      obtain ⟨k, hk⟩ := h'
      exact ⟨k, hk, by rw [← hunt k ω hk]; exact hj⟩
    · rintro ⟨k, hk, hj⟩
      refine ⟨?_, by rw [hunt k ω hk]; exact hj⟩
      have hk' : τ ω = ((t k : ℝ≥0) : WithTop ℝ≥0) := hk
      rw [hk']
      exact WithTop.coe_ne_top
  -- the per-value identity
  have hk : ∀ k, ∫⁻ ω in A k, Φ (Z ω) (fun r => Xbar m S x ((τ ω).untopD 0 + r) ω)
        (fun r => S.ε ((τ ω).untopD 0 + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in A k ∩ S.ε (t k) ⁻¹' {j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((τ ω).untopD 0) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by
    intro k
    set Zk : Ω → γ × Bool := fun ω => (if ω ∈ A k then Z ω else z0, decide (ω ∈ A k)) with hZk
    have hZkm : Measurable[S.ℱ (t k)] Zk := by
      refine Measurable.prodMk ?_ ?_
      · intro U hU
        have he : (fun ω => if ω ∈ A k then Z ω else z0) ⁻¹' U =
            (Z ⁻¹' U ∩ {ω | τ ω ≤ ((t k : ℝ≥0) : WithTop ℝ≥0)} ∩ A k) ∪ ((A k)ᶜ ∩ {_ω | z0 ∈ U}) := by
          ext ω
          by_cases h : ω ∈ A k
          · have h' : τ ω = ((t k : ℝ≥0) : WithTop ℝ≥0) := h
            simp [h, h']
            exact fun _ => le_rfl
          · simp [h]
        rw [he]
        exact ((((hτ.measurableSet _).mp (hZ hU)).2 (t k)).inter (hAm k)).union
          ((hAm k).compl.inter (MeasurableSet.const _))
      · refine @measurable_to_countable' _ _ _ _ (S.ℱ (t k)) _ fun b => ?_
        cases b
        · have : (fun ω => decide (ω ∈ A k)) ⁻¹' {false} = (A k)ᶜ := by ext ω; simp
          rw [this]; exact (hAm k).compl
        · have : (fun ω => decide (ω ∈ A k)) ⁻¹' {true} = A k := by ext ω; simp
          rw [this]; exact hAm k
    set Φ' : γ × Bool → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞ :=
      fun zb w e => if zb.2 then Φ zb.1 w e else 0 with hΦ'
    have hΦ'm : Measurable fun q : (γ × Bool) × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) =>
        Φ' q.1 q.2.1 q.2.2 := by
      refine Measurable.ite ?_
        (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
      exact (measurable_snd.comp measurable_fst) (measurableSet_singleton true)
    have hmk := Xbar_markov m P S hS k p x Zk hZkm Φ' hΦ'm
    have hL : ∫⁻ ω, Φ' (Zk ω) (fun r => Xbar m S x (t k + r) ω)
        (fun r => S.ε (t k + r) ω) ∂P = ∫⁻ ω in A k, Φ (Z ω)
          (fun r => Xbar m S x ((τ ω).untopD 0 + r) ω)
          (fun r => S.ε ((τ ω).untopD 0 + r) ω) ∂P := by
      rw [← lintegral_indicator (hAm' k)]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ A k
      · rw [indicator_of_mem h]
        simp [hΦ', hZk, h, hunt k ω h]
      · rw [indicator_of_notMem h]
        simp [hΦ', hZk, h]
    refine hL.symm.trans (hmk.trans ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Measure.restrict_restrict (hAm' k), ← lintegral_indicator (hAm' k)]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ A k
    · rw [indicator_of_mem h]
      simp [hΦ', hZk, h, hunt k ω h]
      rfl
    · rw [indicator_of_notMem h]
      simp [hΦ', hZk, h]
  rw [hunion, lintegral_iUnion hAm' hdisj]
  simp_rw [hk]
  rw [Summable.tsum_finsetSum (fun j _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hunionj j, lintegral_iUnion (fun k => (hAm' k).inter (hεm k j))
    (hdisj.mono fun k k' h => Disjoint.mono inter_subset_left inter_subset_left h)]

end MFIrrevXSM

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (p : ℕ) (x : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ)
    (hτd : ∀ ω (s : ℝ≥0), τ ω = s → ∃ k : ℕ, s = (k : ℝ≥0) / 2 ^ p)
    {γ : Type} [MeasurableSpace γ] (Z : Ω → γ) (hZ : Measurable[hτ.measurableSpace] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Φ (Z ω) (fun r => Xbar m S x ((τ ω).untopD 0 + r) ω)
        (fun r => S.ε ((τ ω).untopD 0 + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in {ω | τ ω ≠ ⊤ ∧ S.ε ((τ ω).untopD 0) ω = j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((τ ω).untopD 0) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P :=
  MFIrrevXSM.xsm_main m P S hS p x τ hτ hτd Z hZ Φ hΦ
