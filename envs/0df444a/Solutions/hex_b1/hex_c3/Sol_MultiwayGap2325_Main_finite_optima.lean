-- Prove2me | solution 1 for MultiwayGap2325.Main.finite_optima
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:08:03.608723+00:00
-- url     : https://prove2.me/submissions/f661c68e-4459-4346-8077-fff32dfe808f

import Definitions.hex_ac.hex_b0.Def_MultiwayGap2325_Main_FiniteGap
open MultiwayGap2325.Main

lemma halfL1_single {k : ℕ} (a b : Fin k) :
    MultiwayCut.halfL1 (Pi.single a (1:ℝ)) (Pi.single b 1) = if a = b then 0 else 1 := by
  unfold MultiwayCut.halfL1
  split_ifs with h
  · subst h; simp
  · have : ∀ l : Fin k, |(Pi.single a (1:ℝ) : Fin k → ℝ) l - (Pi.single b (1:ℝ) : Fin k → ℝ) l| =
        (Pi.single a (1:ℝ) : Fin k → ℝ) l + (Pi.single b (1:ℝ) : Fin k → ℝ) l := by
      intro l
      by_cases ha : l = a
      · subst ha; simp [Pi.single_apply, h]
      · by_cases hb : l = b
        · subst hb; simp [Pi.single_apply, ha]
        · simp [Pi.single_apply, ha, hb]
    simp only [this, Finset.sum_add_distrib, Finset.sum_pi_single']
    simp; norm_num

theorem solution {n k : ℕ} (hk : 2 ≤ k)
    (I : MultiwayCut.Instance (Fin n) k) :
    (integralValues I).Nonempty ∧ BddBelow (integralValues I) ∧
    (fractionalValues I).Nonempty ∧ BddBelow (fractionalValues I) ∧
    (∃ c : Fin n → Fin k, MultiwayCut.IsFeasibleLabeling I c ∧
      MultiwayCut.cutWeight I c = integralOpt I) ∧
    (∃ x : Fin n → Fin k → ℝ, MultiwayCut.IsFeasibleEmbedding I x ∧
      MultiwayCut.relaxValue I x = fractionalOpt I) ∧
    0 ≤ fractionalOpt I ∧ fractionalOpt I ≤ integralOpt I ∧
    (fractionalOpt I = 0 → integralOpt I = 0) := by
  classical
  -- a feasible labeling
  let c0 : Fin n → Fin k := fun v => if h : ∃ i, I.t i = v then h.choose else ⟨0, by omega⟩
  have hc0 : MultiwayCut.IsFeasibleLabeling I c0 := by
    intro i
    have h : ∃ j, I.t j = I.t i := ⟨i, rfl⟩
    simp only [c0, dif_pos h]
    exact I.t_injective h.choose_spec
  have hcw0 : ∀ c, 0 ≤ MultiwayCut.cutWeight I c := fun c =>
    Finset.sum_nonneg fun e he => I.w_nonneg e (Finset.mem_filter.mp he).1
  have hrv0 : ∀ x, 0 ≤ MultiwayCut.relaxValue I x := fun x =>
    Finset.sum_nonneg fun e he => mul_nonneg (I.w_nonneg e he)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  -- embedding from a labeling
  have hemb : ∀ c, MultiwayCut.IsFeasibleLabeling I c →
      MultiwayCut.IsFeasibleEmbedding I (fun v => Pi.single (c v) 1) ∧
      MultiwayCut.relaxValue I (fun v => Pi.single (c v) 1) = MultiwayCut.cutWeight I c := by
    intro c hc
    refine ⟨⟨fun v => single_mem_stdSimplex ℝ (c v), fun i => by simp only [hc i]⟩, ?_⟩
    simp only [MultiwayCut.relaxValue, halfL1_single, MultiwayCut.cutWeight, Finset.sum_filter,
      mul_ite, mul_zero, mul_one]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : c e.1 = c e.2 <;> simp [h]
  have hIne : (integralValues I).Nonempty := ⟨_, c0, hc0, rfl⟩
  have hIbdd : BddBelow (integralValues I) := ⟨0, by rintro r ⟨c, _, rfl⟩; exact hcw0 c⟩
  have hFne : (fractionalValues I).Nonempty := ⟨_, _, (hemb c0 hc0).1, rfl⟩
  have hFbdd : BddBelow (fractionalValues I) := ⟨0, by rintro r ⟨x, _, rfl⟩; exact hrv0 x⟩
  -- integral minimizer
  have hIfin : (integralValues I).Finite := by
    apply (Set.finite_range (fun c : Fin n → Fin k => MultiwayCut.cutWeight I c)).subset
    rintro r ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  obtain ⟨cm, hcm, hcmv⟩ := hIne.csInf_mem hIfin
  -- fractional minimizer
  let F : Set (Fin n → Fin k → ℝ) := {x | MultiwayCut.IsFeasibleEmbedding I x}
  have hFc : IsCompact F := by
    have hK : IsCompact (Set.univ.pi fun _ : Fin n => stdSimplex ℝ (Fin k)) :=
      isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ (Fin k)
    refine hK.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {x : Fin n → Fin k → ℝ | ∀ v, x v ∈ stdSimplex ℝ (Fin k)} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun v => (isClosed_stdSimplex ℝ (Fin k)).preimage (continuous_apply v)
      have h2 : IsClosed {x : Fin n → Fin k → ℝ | ∀ i, x (I.t i) = Pi.single i 1} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const
      exact h1.inter h2
    · intro x hx; simpa [Set.mem_pi] using hx.1
  have hcont : Continuous (fun x : Fin n → Fin k → ℝ => MultiwayCut.relaxValue I x) := by
    unfold MultiwayCut.relaxValue MultiwayCut.halfL1
    fun_prop
  obtain ⟨xm, hxm, hxmin⟩ := hFc.exists_isMinOn ⟨_, (hemb c0 hc0).1⟩ hcont.continuousOn
  have hfrac : fractionalOpt I = MultiwayCut.relaxValue I xm := by
    apply IsLeast.csInf_eq
    refine ⟨⟨xm, hxm, rfl⟩, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact hxmin hy
  have hint : integralOpt I = MultiwayCut.cutWeight I cm := hcmv
  refine ⟨hIne, hIbdd, hFne, hFbdd, ⟨cm, hcm, hint.symm⟩, ⟨xm, hxm, hfrac.symm⟩,
    hfrac ▸ hrv0 xm, ?_, ?_⟩
  · rw [hfrac, hint]
    exact (hxmin (hemb cm hcm).1).trans (hemb cm hcm).2.le
  · intro h0
    rw [hfrac] at h0
    have hterm : ∀ e ∈ I.E, I.w e * MultiwayCut.halfL1 (xm e.1) (xm e.2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e he => mul_nonneg (I.w_nonneg e he)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).mp h0
    let g : (Fin k → ℝ) → Fin k := fun y => if h : ∃ i, y i = 1 then h.choose else ⟨0, by omega⟩
    have hg : ∀ i, g (Pi.single i 1) = i := by
      intro i
      have h : ∃ j, (Pi.single i (1:ℝ) : Fin k → ℝ) j = 1 := ⟨i, by simp⟩
      simp only [g, dif_pos h]
      have := h.choose_spec
      by_contra hne
      rw [Pi.single_apply, if_neg hne] at this
      norm_num at this
    let c : Fin n → Fin k := fun v => g (xm v)
    have hc : MultiwayCut.IsFeasibleLabeling I c := by
      intro i; simp only [c, hxm.2 i, hg]
    have hcz : MultiwayCut.cutWeight I c = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [Finset.mem_filter] at he
      rcases (I.w_nonneg e he.1).lt_or_eq with hw | hw
      · exfalso
        have hh := hterm e he.1
        rcases mul_eq_zero.mp hh with h | h
        · linarith
        · have : xm e.1 = xm e.2 := by
            unfold MultiwayCut.halfL1 at h
            have hs : ∑ l, |xm e.1 l - xm e.2 l| = 0 := by linarith
            funext l
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => abs_nonneg _)).mp hs l
              (Finset.mem_univ l)
            linarith [abs_eq_zero.mp this]
          exact he.2 (by simp only [c, this])
      · exact hw.symm
    apply le_antisymm
    · rw [← hcz]; exact csInf_le hIbdd ⟨c, hc, rfl⟩
    · rw [hint]; exact hcw0 cm
