-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.central_character_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:53:40.360468+00:00
-- url     : https://prove2.me/submissions/4263dd93-9717-4a55-b02e-9c8c312c80eb

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped Matrix BigOperators
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace CentralCharacterMoment
attribute [local instance] Classical.propDecidable

private lemma size_eq_sum_rows (L : YoungDiagram) : L.rowLens.sum = L.card := by
  rw [YoungDiagram.rowLens, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, YoungDiagram.card]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (L.colLen 0))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [L.rowLen_eq_card]
    rfl
  · intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (L.up_left_mem le_rfl (Nat.zero_le _) hc))

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

private lemma spechtCharacter_one {d n : ℕ} (Y : Partition d n) :
    spechtCharacter Y 1 = (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : G n) = 1 := by
    apply Matrix.ext
    intro g h
    simp [leftRegular, Matrix.one_apply]
  rw [hL, Matrix.one_mul]
  let K := spechtSpace Y
  let P : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) := K.starProjection.toLinearMap
  have htrace : LinearMap.trace ℂ _ P = (Module.finrank ℂ K : ℂ) := by
    have hP : P = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap := rfl
    rw [hP, LinearMap.trace_comp_comm']
    have hid : K.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
      ext x
      simp
    rw [hid, LinearMap.trace_id]
  rw [← htrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (G n) ℂ)]
  simp [Matrix.trace, spechtProjection, P, K, ket, EuclideanSpace.basisFun_apply]

private lemma partition_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) : Nonempty (Partition d n) := by
  let L := YoungDiagram.ofRowLens [n] ((List.pairwise_singleton (· ≥ ·) n).sortedGE)
  have hmem (i j : ℕ) : (i, j) ∈ L ↔ i = 0 ∧ j < n := by
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨hi, hj⟩
      have h : i = 0 := by simpa using hi
      subst i
      exact ⟨rfl, hj⟩
    · rintro ⟨rfl, hj⟩
      exact ⟨by simp, hj⟩
  refine ⟨⟨L, ?_, ?_⟩⟩
  · change L.cells.card = n
    rw [← Finset.card_range n]
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.mpr ((hmem c.1 c.2).mp hc).2
    · intro c hc c' hc' h
      exact Prod.ext (((hmem c.1 c.2).mp hc).1.trans ((hmem c'.1 c'.2).mp hc').1.symm) h
    · intro j hj
      exact ⟨(0, j), (hmem 0 j).mpr ⟨rfl, Finset.mem_range.mp hj⟩, rfl⟩
  · by_contra! h
    have hb : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
    exact hd.ne' ((hmem d 0).mp hb).1

open Equiv.Perm in
private def cycleIndex {n : ℕ} (p : G n) (i : Fin n) :
    p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
  if hi : i ∈ p.support then
    Sum.inl ⟨p.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
  else Sum.inr ⟨i, notMem_support.mp hi⟩

open Equiv.Perm in
private lemma cycleIndex_eq {n : ℕ} (p : G n) (i j : Fin n) :
    cycleIndex p i = cycleIndex p j ↔ p.SameCycle i j := by
  by_cases hi : i ∈ p.support <;> by_cases hj : j ∈ p.support
  · simp only [cycleIndex, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact (sameCycle_iff_cycleOf_eq_of_mem_support hi hj).symm
  · simp only [cycleIndex, dif_pos hi, dif_neg hj, reduceCtorEq, false_iff]
    exact fun h => hj (h.mem_support_iff.mp hi)
  · simp only [cycleIndex, dif_pos hj, dif_neg hi, reduceCtorEq, false_iff]
    exact fun h => hi (h.mem_support_iff.mpr hj)
  · simp only [cycleIndex, dif_neg hi, dif_neg hj, Sum.inr.injEq, Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (notMem_support.mp hi)⟩

private noncomputable def cycleRepresentative {n : ℕ} (p : G n) :
    (p.cycleFactorsFinset ⊕ Function.fixedPoints p) → Fin n := by
  intro c
  rcases c with (⟨w, hw⟩ | ⟨i, _⟩)
  · exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose
  · exact i

private lemma cycleRepresentative_spec {n : ℕ} (p : G n)
    (c : p.cycleFactorsFinset ⊕ Function.fixedPoints p) : cycleIndex p (cycleRepresentative p c) = c := by
  rcases c with (⟨w, hw⟩ | ⟨i, hi⟩)
  · let j := cycleRepresentative p (Sum.inl ⟨w, hw⟩)
    have hm : w j ≠ j := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose_spec.1
    have h := Equiv.Perm.cycle_is_cycleOf (Equiv.Perm.mem_support.mpr hm) hw
    have hj : j ∈ p.support := Equiv.Perm.support_cycleOf_le p j (h ▸ Equiv.Perm.mem_support.mpr hm)
    change cycleIndex p j = Sum.inl ⟨w, hw⟩
    simp only [cycleIndex, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact h.symm
  · have hn : i ∉ p.support := Equiv.Perm.notMem_support.mpr hi
    simp [cycleRepresentative, cycleIndex, hn]

private def wordEquiv {d n : ℕ} (p : G n) :
    {x : Fin n → Fin d // x ∘ p = x} ≃
      (p.cycleFactorsFinset ⊕ Function.fixedPoints p → Fin d) := by
  have hconst (x : {x : Fin n → Fin d // x ∘ p = x}) (i j : Fin n)
      (h : p.SameCycle i j) : x.val i = x.val j := by
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq p h
    have he (k : ℕ) : x.val ((p ^ k) i) = x.val i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrFun x.property ((p ^ k) i)).trans ih
    rw [← hm.2.2, he m]
  refine ⟨fun x c => x.val (cycleRepresentative p c), fun f => ⟨fun i => f (cycleIndex p i), ?_⟩, ?_, ?_⟩
  · funext i
    exact congrArg f ((cycleIndex_eq p _ _).mpr ((Equiv.Perm.SameCycle.refl p i).apply_left))
  · intro x
    apply Subtype.ext
    funext i
    exact hconst x _ _ ((cycleIndex_eq p _ _).mp (cycleRepresentative_spec p (cycleIndex p i)))
  · intro f
    funext c
    exact congrArg f (cycleRepresentative_spec p c)

private lemma fullCycle_perm (m : Multiset ℕ) (n : ℕ) (hsize : m.sum = n)
    (hpos : ∀ k ∈ m, 0 < k) : ∃ p : G n, fullCycle p = m := by
  let nontriv := m.filter (fun k => 1 < k)
  let triv := m.filter (fun k => ¬ 1 < k)
  have hm : nontriv + triv = m := Multiset.filter_add_not _ _
  have ht : triv = Multiset.replicate triv.card 1 := by
    apply Multiset.eq_replicate_of_mem
    intro k hk
    obtain ⟨hkm, hk1⟩ := Multiset.mem_filter.mp hk
    have := hpos k hkm
    omega
  have hsum : nontriv.sum + triv.card = n := by
    have hts : triv.sum = triv.card := by nth_rw 1 [ht]; simp
    rw [← hts, ← Multiset.sum_add, hm, hsize]
  obtain ⟨p, hp⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n) (m := nontriv)).mpr
    ⟨by rw [Fintype.card_fin]; omega, fun k hk => (Multiset.mem_filter.mp hk).2⟩
  refine ⟨p, ?_⟩
  have hsupp : p.support.card = nontriv.sum := by rw [← Equiv.Perm.sum_cycleType, hp]
  have hc : n - p.support.card = triv.card := by omega
  rw [fullCycle, hp, hc, ← ht, hm]

private lemma uniform_tensor (d n : ℕ) :
    piKron n (Matrix.diagonal fun _ : Fin d => (↑(1 / (d : ℝ)) : ℂ)) =
      ((d : ℂ)^n)⁻¹ • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [piKron, one_div]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := Function.ne_iff.mp h
    simp only [piKron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The trace counts words constant on each cycle, including fixed points. -/
private lemma trace_tensor_perm {d n : ℕ} (p : G n) :
    (tensorPermutation d n p).trace = (d : ℂ)^(fullCycle p).card := by
  have he (x : Fin n → Fin d) : x = x ∘ p.symm ↔ x ∘ p = x := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (p i)
    · simpa using congrFun h (p.symm i)
  have hcount : Fintype.card {x : Fin n → Fin d // x ∘ p = x} = d^(fullCycle p).card := by
    rw [Fintype.card_congr (wordEquiv p), Fintype.card_fun, Fintype.card_fin, Fintype.card_sum,
      Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType]
    simp [fullCycle, Equiv.Perm.cycleType_def]
  simp only [Matrix.trace, Matrix.diag_apply, tensorPermutation, Matrix.of_apply, he,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (((Finset.univ.filter fun x : Fin n → Fin d => x ∘ p = x).card : ℕ) : ℂ) = _
  rw [← Fintype.card_subtype, hcount, Nat.cast_pow]

private lemma cast_dim_add {n m l : ℕ} (hm : m ≤ n) (d : ℕ) (hd : 0 < d) :
    ((d : ℝ)^n)⁻¹ * (d : ℝ)^(l + (n - m)) = (d : ℝ)^((l : ℤ) - (m : ℤ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [zpow_sub₀ hd0, zpow_natCast, zpow_natCast, pow_add, pow_sub₀ _ hd0 hm]
  field_simp

/-- Uniform Schur expectation of a normalized central character. -/
private lemma uniform_moment (d n : ℕ) (hd : 0 < d) (L : YoungDiagram) :
    expect (n := n) (unif d) (sharp L) =
      falling n L.card * (d : ℝ)^((L.colLen 0 : ℤ) - (L.card : ℤ)) := by
  classical
  by_cases hsize : L.card ≤ n
  · let cycle : Multiset ℕ := (L.rowLens : Multiset ℕ) + Multiset.replicate (n - L.card) 1
    let S : Finset (G n) := Finset.univ.filter (fun p => fullCycle p = cycle)
    have hc : ∃ p : G n, fullCycle p = cycle := fullCycle_perm cycle n (by
      simp [cycle, size_eq_sum_rows, Nat.add_sub_of_le hsize]) (by
      intro k hk
      rcases Multiset.mem_add.mp hk with h | h
      · exact L.pos_of_mem_rowLens k h
      · obtain rfl := Multiset.eq_of_mem_replicate h
        exact Nat.one_pos)
    have hS : (S.card : ℝ) ≠ 0 := by
      obtain ⟨p, hp⟩ := hc
      have hp' : p ∈ S := by simp [S, hp]
      exact_mod_cast (Finset.card_pos.mpr ⟨p, hp'⟩).ne'
    have hcard (p : G n) (hp : p ∈ S) : (fullCycle p).card = L.colLen 0 + (n - L.card) := by
      rw [(Finset.mem_filter.mp hp).2]
      simp [cycle]
    let m := falling n L.card * ((d : ℝ)^n)⁻¹
    -- The Specht dimension cancels against the trace of the projector.
    have hy (Y : Schur.Partition d n) : swSpectrum (unif d) Y * sharp L Y.val =
        m * ((∑ p ∈ S, (tensorPermutation d n p * isotypicProjector Y).trace.re) / S.card) := by
      dsimp only [m, S, cycle]
      obtain ⟨M, hM, hdM⟩ := Y
      subst n
      let Y : Schur.Partition d M.card := ⟨M, rfl, hdM⟩
      let T : Finset (G M.card) := Finset.univ.filter (fun p =>
        fullCycle p = (L.rowLens : Multiset ℕ) + Multiset.replicate (M.card - L.card) 1)
      change swSpectrum (unif d) Y * sharp L M =
        (falling M.card L.card * ((d : ℝ)^M.card)⁻¹) *
          ((∑ p ∈ T, (tensorPermutation d M.card p * isotypicProjector Y).trace.re) / T.card)
      have hs : (T.card : ℝ) ≠ 0 := hS
      have ht := (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.2.2.2
      have h1 := ht (1 : G M.card)
      have he : tensorPermutation d M.card 1 = 1 := by ext x y; rfl
      rw [he, one_mul, spechtCharacter_one] at h1
      have hD : Module.finrank ℂ (spechtSpace Y) = dim M := rfl
      rw [hD] at h1
      have hdim : (dim M : ℝ) ≠ 0 := by
        intro hz
        have hn : Module.finrank ℂ (spechtSpace Y) = 0 := by
          rw [hD]; exact_mod_cast hz
        exact (KWSpectrum.Estimator.eq_2_4_projections Y).1 (by simp [isotypicProjector, hn])
      have hh : (L.rowLens : Multiset ℕ).sum = L.card := size_eq_sum_rows L
      simp only [swSpectrum, sw, unif, effectProb, uniform_tensor, Matrix.mul_smul, mul_one,
        Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul, sharp, sharpParts, hh, if_pos hsize, ht]
      change _ * (falling M.card L.card * ((∑ p ∈ T, (spechtCharacter Y p).re) / T.card) / dim M) = _
      rw [h1]
      simp only [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.ofReal_re, ← Finset.mul_sum]
      field_simp
    -- Summing over the shape projectors recovers the full permutation trace.
    have hcomp : (∑ Y : Schur.Partition d n, isotypicProjector Y) = 1 := by
      obtain ⟨Y⟩ := partition_nonempty hd n
      exact (KWSpectrum.Estimator.eq_2_4_projections Y).2.2.2.2.1
    unfold expect
    simp_rw [hy]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
    have htrace (p : G n) : (∑ Y : Schur.Partition d n,
        (tensorPermutation d n p * isotypicProjector Y).trace.re) = ((d : ℂ)^(fullCycle p).card).re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hcomp, mul_one, trace_tensor_perm]
    simp_rw [htrace]
    rw [Finset.sum_congr rfl (fun p hp => by rw [hcard p hp]), Finset.sum_const,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hS]
    dsimp only [m]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re,
      mul_assoc, cast_dim_add hsize d hd]
  · have hfall : falling n L.card = 0 := by
      simp [falling, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hsize)]
    simp only [hfall, zero_mul, expect]
    apply Finset.sum_eq_zero
    intro Y _
    have hs : ¬ (L.rowLens : Multiset ℕ).sum ≤ Y.val.card := by
      rw [show (L.rowLens : Multiset ℕ).sum = L.card from size_eq_sum_rows L, Y.property.1]
      exact hsize
    rw [sharp, sharpParts, if_neg hs, mul_zero]

end CentralCharacterMoment

/-- Quantum Spectrum Testing, Lemma 5.6. -/
theorem solution (r n : ℕ) (omega : ℝ) (hregime : RankRegime r n omega)
    (mu : YoungDiagram) :
    0 ≤ expect (n := n) (unif r) (sharp mu) ∧
      expect (n := n) (unif r) (sharp mu) ≤
        (r : ℝ) ^ observableWeight mu * (1 / omega ^ 2) ^ mu.card := by
  obtain ⟨hr, _, homega, _, hn⟩ := hregime
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have homega' : 0 < omega := by linarith
  have hf : falling n mu.card ≤ (n : ℝ)^mu.card := by
    unfold falling
    exact_mod_cast Nat.descFactorial_le_pow n mu.card
  rw [CentralCharacterMoment.uniform_moment r n hr mu]
  constructor
  · unfold falling
    positivity
  · apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq
    rw [hn, zpow_sub₀ hr'.ne', zpow_natCast, zpow_natCast, div_pow, ← pow_mul,
      observableWeight, pow_add, one_div, inv_pow]
    rw [show 2 * mu.card = mu.card + mu.card by omega, pow_add]
    field_simp
