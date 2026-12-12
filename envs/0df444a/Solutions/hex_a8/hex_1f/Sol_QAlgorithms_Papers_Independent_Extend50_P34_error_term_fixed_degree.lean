-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.error_term_fixed_degree
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:22:09.349349+00:00
-- url     : https://prove2.me/submissions/4faa5317-4b42-43c9-a681-e96090cbea2f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_d2.hex_e8.Thm_QAlgorithms_Papers_Independent_Extend50_P34_star_power_central_expansion

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped Matrix BigOperators
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34

namespace ErrorTermMoments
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

private lemma moment_bound {r n : ℕ} {w : ℝ} (hw : RankRegime r n w) (L : YoungDiagram) :
    0 ≤ expect (n := n) (unif r) (sharp L) ∧
    expect (n := n) (unif r) (sharp L) ≤ (r : ℝ)^observableWeight L * (1/w^2)^L.card := by
  obtain ⟨hr, _, hw0, _, hn⟩ := hw
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hw' : 0 < w := by linarith
  have hf : falling n L.card ≤ (n : ℝ)^L.card := by
    unfold falling
    exact_mod_cast Nat.descFactorial_le_pow n L.card
  rw [uniform_moment r n hr L]
  exact ⟨by unfold falling; positivity, (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by
    rw [hn, zpow_sub₀ hr'.ne', zpow_natCast, zpow_natCast, div_pow, ← pow_mul, observableWeight, pow_add, one_div, inv_pow]
    rw [show 2 * L.card = L.card + L.card by omega, pow_add]
    field_simp)⟩

end ErrorTermMoments

namespace QAlgorithms.Papers.Independent.Extend50.P34

attribute [local instance] Classical.propDecidable

@[local simp] private lemma bot_height : (⊥ : YoungDiagram).colLen 0 = 0 := by
  rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, YoungDiagram.cells_bot, Finset.filter_empty, Finset.card_empty]

@[local simp] private lemma bot_size : (⊥ : YoungDiagram).card = 0 := by
  simp [YoungDiagram.card]

private lemma pos_size {L : YoungDiagram} (hL : L ≠ ⊥) : 0 < L.card := by
  by_contra! hz
  apply hL
  apply YoungDiagram.ext
  simpa [YoungDiagram.card, Nat.le_zero.mp hz] using Finset.card_eq_zero.mp (Nat.le_zero.mp hz)

private lemma zero_specht {d : ℕ} (Y : Partition d 0) : spechtSpace Y = ⊤ := by
  have hp : ∀ (p : Equiv.Perm (Fin 0)), p = 1 := fun p => Subsingleton.elim _ _
  have hr : rowPermutations Y = {1} := by
    ext p
    simp [hp p, rowPermutations]
  have hc : columnPermutations Y = {1} := by
    ext p
    simp [hp p, columnPermutations]
  have hm : youngRightOperator Y = 1 := by
    ext g h
    rw [hp g, hp h]
    simp only [youngRightOperator, Matrix.of_apply, hr, hc, Finset.sum_singleton,
      one_mul, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, if_true, Matrix.one_apply_eq]
  rw [spechtSpace, hm]
  simp

private lemma sharp_bot_bot : sharp ⊥ ⊥ = 1 := by
  have hS : Subsingleton (Equiv.Perm (Fin (⊥ : YoungDiagram).card)) := by
    rw [bot_size]
    infer_instance
  let Y := ownShape (⊥ : YoungDiagram)
  have hy : spechtSpace Y = ⊤ := by
    have H (m : ℕ) (hm : m = 0) (Z : Partition ((⊥ : YoungDiagram).colLen 0) m) :
        spechtSpace Z = ⊤ := by subst m; exact zero_specht Z
    exact H _ bot_size Y
  have hcard : Fintype.card (Equiv.Perm (Fin (⊥ : YoungDiagram).card)) = 1 := by
    rw [bot_size]; simp
  have hc : spechtCharacter Y 1 = 1 := by
    have hp : spechtProjection Y = 1 := by
      ext g h
      simp [spechtProjection, hy, Submodule.starProjection_top, ket, Matrix.one_apply,
        EuclideanSpace.inner_single_left]
    have hl : leftRegular (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).card)) = 1 := by
      ext g h
      simp [leftRegular, Matrix.one_apply]
    rw [spechtCharacter, hl, hp, mul_one, Matrix.trace_one, hcard, Nat.cast_one]
  have hd : dim ⊥ = 1 := by
    change Module.finrank ℂ (spechtSpace Y) = 1
    rw [hy, finrank_top, finrank_euclideanSpace, hcard]
  have hv (p : Equiv.Perm (Fin (⊥ : YoungDiagram).card)) : character ⊥ p = 1 := by
    change (spechtCharacter Y p).re = 1
    rw [show p = 1 from Subsingleton.elim _ _, hc]
    exact Complex.one_re
  have hcy (p : Equiv.Perm (Fin (⊥ : YoungDiagram).card)) : fullCycle p = 0 := by
    rw [show p = 1 from Subsingleton.elim _ _]
    simp [fullCycle]
  simp [sharp, sharpParts, YoungDiagram.rowLens, falling, classCharacter, hcy, hv, hd]

private lemma sharp_at_bot {L : YoungDiagram} (hL : L ≠ ⊥) : sharp L ⊥ = 0 := by
  simp [sharp, sharpParts, ErrorTermMoments.size_eq_sum_rows, not_le.mpr (pos_size hL)]

private lemma remainder_at_bot (k : ℕ) : remainder k ⊥ = 0 := by
  have hlead : leading k ⊥ = 0 := by
    unfold leading
    apply Finset.sum_eq_zero
    intro L hL
    have hLne : L ≠ ⊥ := by
      intro he
      simpa [he, observableWeight] using (Finset.mem_filter.mp hL).2
    rw [sharp_at_bot hLne, mul_zero]
  simp [remainder, starPower, starShift, hlead]

private lemma coeff_bot_eq_zero {k : ℕ} {a : YoungDiagram →₀ ℚ}
    (ha : ∀ L, remainder k L = observable a L) : a ⊥ = 0 := by
  have heval : observable a ⊥ = (a ⊥ : ℝ) := by
    rw [observable, Finsupp.sum]
    by_cases hbot : ⊥ ∈ a.support
    · rw [Finset.sum_eq_single_of_mem ⊥ hbot, sharp_bot_bot, mul_one]
      intro L _ hL
      rw [sharp_at_bot hL, mul_zero]
    · have haz := Finsupp.notMem_support_iff.mp hbot
      rw [haz, Rat.cast_zero]
      apply Finset.sum_eq_zero
      intro L hL
      have hLb : L ≠ ⊥ := fun h => hbot (h ▸ hL)
      rw [sharp_at_bot hLb, mul_zero]
  have hz := (remainder_at_bot k).symm.trans (ha ⊥)
  rw [heval] at hz
  exact_mod_cast hz.symm

private lemma expect_expansion {r n k : ℕ} {a : YoungDiagram →₀ ℚ}
    (ha : ∀ L, remainder k L = observable a L) :
    expect (n := n) (unif r) (remainder k) =
      ∑ L ∈ a.support, (a L : ℝ) * expect (n := n) (unif r) (sharp L) := by
  simp only [expect, ha, observable, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  apply Finset.sum_congr rfl
  intro Y _
  ring

private lemma fixed_degree_bound
    (expansion : ∀ k : ℕ, 2 ≤ k → ∃ a : YoungDiagram →₀ ℚ,
      (∀ L ∈ a.support, observableWeight L ≤ k) ∧ (∀ L, remainder k L = observable a L))
    (moment : ∀ {r n : ℕ} {w : ℝ}, RankRegime r n w → ∀ L : YoungDiagram,
      0 ≤ expect (n := n) (unif r) (sharp L) ∧
      expect (n := n) (unif r) (sharp L) ≤ (r : ℝ)^observableWeight L * (1/w^2)^L.card)
    (C : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ r n : ℕ, ∀ w : ℝ,
      RankRegime r n w → |errorTerm r n C| ≤ A/w^2 := by
  let degrees := Finset.Icc 2 C
  choose a ha using fun k : degrees => expansion k (Finset.mem_Icc.mp k.property).1
  let mass (k : degrees) : ℝ := ∑ L ∈ (a k).support, |(a k L : ℝ)|
  refine ⟨∑ k : degrees, mass k / (k.val : ℝ), Finset.sum_nonneg fun k _ => by
    exact div_nonneg (Finset.sum_nonneg fun L _ => abs_nonneg _) (by positivity), ?_⟩
  intro r n w hw
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast hw.1
  have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) hw.2.2.1
  have hw1 : 1 ≤ w := le_trans (by norm_num) hw.2.2.1
  have hw2 : 1 ≤ w ^ 2 := by simpa using pow_le_pow_left₀ (zero_le_one' ℝ) hw1 2
  have hx0 : 0 ≤ 1 / w^2 := by positivity
  have hx1 : 1 / w^2 ≤ 1 := (div_le_one (by positivity)).mpr hw2
  have hb (k : degrees) : |expect (n := n) (unif r) (remainder k)| ≤
      mass k * ((r : ℝ)^k.val * (1/w^2)) := by
    rw [expect_expansion (ha k).2]
    dsimp only [mass]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L hL => ?_)
    have hm := moment hw L
    have hLne : L ≠ ⊥ := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hL) (coeff_bot_eq_zero (ha k).2)
    have hpow : (1/w^2)^L.card ≤ 1/w^2 :=
      by simpa only [pow_one] using pow_le_pow_of_le_one hx0 hx1 (pos_size hLne)
    rw [abs_mul, abs_of_nonneg hm.1]
    refine mul_le_mul_of_nonneg_left (hm.2.trans ?_) (abs_nonneg _)
    exact mul_le_mul (pow_le_pow_right₀ hr ((ha k).1 L hL)) hpow (by positivity) (by positivity)
  unfold errorTerm
  change |∑ k ∈ degrees, _| ≤ _
  rw [← Finset.sum_coe_sort degrees, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hk : 0 < (k.val : ℝ) := by
    exact_mod_cast (show 0 < k.val from lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp k.property).1)
  have hr0 : 0 < (r : ℝ) := zero_lt_one.trans_le hr
  have hden : 0 < (k.val : ℝ) * (r : ℝ)^k.val := mul_pos hk (pow_pos hr0 _)
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hden]
  refine (div_le_div_of_nonneg_right (hb k) hden.le).trans_eq ?_
  field_simp

end QAlgorithms.Papers.Independent.Extend50.P34

open QAlgorithms.Papers.Independent.Extend50.P34 in
/-- A fixed truncation degree has a uniform inverse-square error bound. -/
theorem solution (C : ℕ) (_hC : 2 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r n : ℕ, ∀ omega : ℝ,
      RankRegime r n omega → |errorTerm r n C| ≤ A/omega^2 := by
  refine fixed_degree_bound ?_ (fun h L => ErrorTermMoments.moment_bound h L) C
  intro k hk
  obtain ⟨a, ha, heval⟩ := star_power_central_expansion k (by omega)
  exact ⟨a, ha, fun L => (heval L).2⟩
