-- Prove2me | solution 1 for ShrinkingUCB.eq_5_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:24:13.401913+00:00
-- url     : https://prove2.me/submissions/51f7090b-3e30-44d4-af92-a20d4641b18e

import Definitions.hex_0a.hex_f3.Def_ShrinkingUCB_ConfidenceBounds

open ShrinkingUCB

namespace ShrinkingUCBAux

open Matrix

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem cross {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← mulVec_eq_vecMul R hR, dotProduct_comm]

theorem expand {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ)
    (t : ℝ) :
    (v + t • x) ⬝ᵥ (R *ᵥ (v + t • x)) =
      v ⬝ᵥ (R *ᵥ v) + 2 * t * (v ⬝ᵥ (R *ᵥ x)) + t ^ 2 * (x ⬝ᵥ (R *ᵥ x)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross R hR x v]
  ring

theorem nonneg_qf {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg y
  simpa using h

theorem inv_anti {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ y : Fin d → ℝ, y ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) (x : Fin d → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hdA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hdB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hAz : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdA, Matrix.one_mulVec]
  have hBy : B *ᵥ (B⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdB, Matrix.one_mulVec]
  have h0 := nonneg_qf A hA (A⁻¹ *ᵥ x + (-1 : ℝ) • (B⁻¹ *ᵥ x))
  rw [expand A hA, cross A hA (A⁻¹ *ᵥ x) (B⁻¹ *ᵥ x), hAz] at h0
  have h1 := hle (B⁻¹ *ᵥ x)
  rw [hBy] at h1
  rw [dotProduct_comm x (B⁻¹ *ᵥ x), dotProduct_comm x (A⁻¹ *ᵥ x)]
  linarith

theorem outer_qf {d : ℕ} (u y : Fin d → ℝ) : 0 ≤ y ⬝ᵥ (Matrix.vecMulVec u u *ᵥ y) := by
  rw [outer_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm y u]
  exact mul_self_nonneg _

theorem outer_psd {d : ℕ} (u : Fin d → ℝ) : (Matrix.vecMulVec u u).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star u
  simpa using this

theorem pd_add_sum {d N : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef)
    (x : Fin N → Fin d → ℝ) (S : Finset (Fin N)) :
    (A + ∑ i ∈ S, Matrix.vecMulVec (x i) (x i)).PosDef := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hA
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, add_comm (Matrix.vecMulVec (x a) (x a)), ← add_assoc]
    exact ih.add_posSemidef (outer_psd (x a))

theorem sel_succ {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) :
    (selections I tb α s (k + 1)).A = (selections I tb α s k).A +
        Matrix.vecMulVec (I.x (nextPick I tb α s (selections I tb α s k)))
          (I.x (nextPick I tb α s (selections I tb α s k))) ∧
      (selections I tb α s (k + 1)).sel = (selections I tb α s k).sel ++
        [nextPick I tb α s (selections I tb α s k)] := ⟨rfl, rfl⟩

theorem sel_pd {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (hs : s.A.PosDef) (k : ℕ) : (selections I tb α s k).A.PosDef := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [(sel_succ I tb α s k).1]
    exact ih.add_posSemidef (outer_psd _)

theorem sel_mono {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k m : ℕ) (y : Fin d → ℝ) :
    y ⬝ᵥ ((selections I tb α s k).A *ᵥ y) ≤ y ⬝ᵥ ((selections I tb α s (k + m)).A *ᵥ y) := by
  induction m with
  | zero => exact le_refl _
  | succ m ih =>
    have e : k + (m + 1) = (k + m) + 1 := rfl
    rw [e, (sel_succ I tb α s (k + m)).1, Matrix.add_mulVec, dotProduct_add]
    linarith [outer_qf (I.x (nextPick I tb α s (selections I tb α s (k + m)))) y]

theorem sel_sum {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) (hk : k ≤ N) :
    (selections I tb α s k).sel.toFinset.card = k ∧
      (selections I tb α s k).A = s.A + ∑ i ∈ (selections I tb α s k).sel.toFinset,
        Matrix.vecMulVec (I.x i) (I.x i) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    show s.A = s.A + ∑ i ∈ ([] : List (Fin N)).toFinset, _
    simp
  | succ k ih =>
    obtain ⟨hc, hA⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨eA, eS⟩ := sel_succ I tb α s k
    have hne : (Finset.univ \ (selections I tb α s k).sel.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have hsub : (Finset.univ : Finset (Fin N)) ⊆ (selections I tb α s k).sel.toFinset :=
        Finset.sdiff_eq_empty_iff_subset.mp he
      have := Finset.card_le_card hsub
      rw [hc, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hmem : nextPick I tb α s (selections I tb α s k) ∈
        Finset.univ \ (selections I tb α s k).sel.toFinset := by
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _
        (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)) hne
      have harg : (argmaxOn (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b))
          (Finset.univ \ (selections I tb α s k).sel.toFinset)).Nonempty := by
        refine ⟨i, ?_⟩
        unfold argmaxOn
        exact Finset.mem_filter.mpr ⟨hi, hmax⟩
      have h := tb.choose_mem s.hist (selections I tb α s k).sel _ harg
      unfold argmaxOn at h
      exact (Finset.mem_filter.mp h).1
    have hnot : nextPick I tb α s (selections I tb α s k) ∉
        (selections I tb α s k).sel.toFinset := (Finset.mem_sdiff.mp hmem).2
    have hfin : (selections I tb α s (k + 1)).sel.toFinset =
        insert (nextPick I tb α s (selections I tb α s k))
          (selections I tb α s k).sel.toFinset := by
      rw [eS]
      ext a
      simp [or_comm]
    refine ⟨?_, ?_⟩
    · rw [hfin, Finset.card_insert_of_notMem hnot, hc]
    · rw [hfin, Finset.sum_insert hnot, eA, hA]
      abel

theorem run_pd {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ) (K : ℕ)
    (o : OutcomeTable N) (t : ℕ) : (runState I tb α K o t).A.PosDef := by
  induction t with
  | zero => exact Matrix.PosDef.one
  | succ t ih => exact pd_add_sum _ ih I.x _

theorem delta_anti {d N : ℕ} (K : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    (α : ℝ) (o : OutcomeTable N) (t : ℕ) (ht : 1 ≤ t) (k : ℕ) (hk : k ∈ Finset.Icc 1 K)
    (i : Fin N) :
    Delta I tb α K o (t + 1) 0 i ≤ Delta I tb α K o t (k - 1) i := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hk' := Finset.mem_Icc.mp hk
  have hs := run_pd I tb α K o t'
  have hB : innerA I tb α K o (t' + 1 + 1) 0 =
      (selections I tb α (runState I tb α K o t') K).A := by
    rw [(sel_sum I tb α (runState I tb α K o t') K hKN).2]
    rfl
  have hA : innerA I tb α K o (t' + 1) (k - 1) =
      (selections I tb α (runState I tb α K o t') (k - 1)).A := rfl
  unfold Delta
  rw [hB, hA]
  apply Real.sqrt_le_sqrt
  apply inv_anti _ _ (sel_pd I tb α _ hs _) (sel_pd I tb α _ hs _)
  intro y
  have := sel_mono I tb α (runState I tb α K o t') (k - 1) (K - (k - 1)) y
  rwa [show k - 1 + (K - (k - 1)) = K by omega] at this

theorem pick_arg {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) (hk : k < N) (i' : Fin N)
    (hi' : i' ∉ (selections I tb α s k).sel.toFinset) :
    score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b) i' ≤
      score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)
        (nextPick I tb α s (selections I tb α s k)) := by
  classical
  have hc := (sel_sum I tb α s k hk.le).1
  have hne : (Finset.univ \ (selections I tb α s k).sel.toFinset).Nonempty :=
    ⟨i', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _
    (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)) hne
  have harg : (argmaxOn (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b))
      (Finset.univ \ (selections I tb α s k).sel.toFinset)).Nonempty := by
    refine ⟨i, ?_⟩
    unfold argmaxOn
    exact Finset.mem_filter.mpr ⟨hi, hmax⟩
  have h := tb.choose_mem s.hist (selections I tb α s k).sel _ harg
  unfold argmaxOn at h
  exact (Finset.mem_filter.mp h).2 i' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩)

theorem sel_subset {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k m : ℕ) :
    (selections I tb α s k).sel.toFinset ⊆ (selections I tb α s (k + m)).sel.toFinset := by
  classical
  induction m with
  | zero => exact Finset.Subset.refl _
  | succ m ih =>
    have e : k + (m + 1) = (k + m) + 1 := rfl
    rw [e, (sel_succ I tb α s (k + m)).2, List.toFinset_append]
    exact ih.trans Finset.subset_union_left

end ShrinkingUCBAux

open Matrix in
theorem solution {d N : ℕ} (K T : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    {α : ℝ} (hα : 0 ≤ α) (o : OutcomeTable N) (Sstar : Finset (Fin N))
    (h4 : ConfidenceHolds I tb α K o T) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 K) :
    (pick I tb α K o t k ∉ Sstar → ∀ istar ∈ Sstar \ offered I tb α K o t,
        I.μ istar - I.μ (pick I tb α K o t k) ≤
          LCB I tb α K o (t + 1) istar - LCB I tb α K o t istar +
            2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k)) ∧
      (pick I tb α K o t k ∈ Sstar →
        0 ≤ LCB I tb α K o (t + 1) (pick I tb α K o t k) -
            LCB I tb α K o t (pick I tb α K o t k) +
          2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k)) := by
  classical
  open ShrinkingUCBAux in
  have ht' := Finset.mem_Icc.mp ht
  have hk' := Finset.mem_Icc.mp hk
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hanti : ∀ i, Delta I tb α K o (t' + 1 + 1) 0 i ≤ Delta I tb α K o (t' + 1) k' i :=
    fun i => delta_anti K hKN I tb α o (t' + 1) ht'.1 (k' + 1) hk i
  have hU : ∀ t i, UCB I tb α K o t i = LCB I tb α K o t i + 2 * α * Delta I tb α K o t 0 i := by
    intro t i
    unfold UCB LCB
    ring
  have hc1 := h4 (t' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hc2 := h4 (t' + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hscore : ∀ i, score I α (runState I tb α K o t').A
      (selections I tb α (runState I tb α K o t') k').A
      ((runState I tb α K o t').A⁻¹ *ᵥ (runState I tb α K o t').b) i =
      LCB I tb α K o (t' + 1) i + 2 * α * Delta I tb α K o (t' + 1) k' i := fun i => rfl
  have hpick : pick I tb α K o (t' + 1) (k' + 1) =
      nextPick I tb α (runState I tb α K o t')
        (selections I tb α (runState I tb α K o t') k') := rfl
  constructor
  · intro _ istar hi
    have hi' : istar ∉ (selections I tb α (runState I tb α K o t') k').sel.toFinset := by
      intro h
      have hsub := sel_subset I tb α (runState I tb α K o t') k' (K - k') h
      rw [show k' + (K - k') = K by omega] at hsub
      exact (Finset.mem_sdiff.mp hi).2 hsub
    have harg := pick_arg I tb α (runState I tb α K o t') k' (by omega) istar hi'
    rw [hscore, hscore, ← hpick] at harg
    have h1 := (hc2 istar).2
    rw [hU] at h1
    have h2 := mul_le_mul_of_nonneg_left (hanti istar) hα
    have h3 := (hc1 (pick I tb α K o (t' + 1) (k' + 1))).1
    linarith
  · intro _
    have h1 := (hc2 (pick I tb α K o (t' + 1) (k' + 1))).2
    rw [hU] at h1
    have h2 := mul_le_mul_of_nonneg_left (hanti (pick I tb α K o (t' + 1) (k' + 1))) hα
    have h3 := (hc1 (pick I tb α K o (t' + 1) (k' + 1))).1
    linarith
