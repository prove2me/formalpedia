-- Prove2me | solution 1 for Ragel2026DetRank.support_reduced
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T16:54:59.421105+00:00
-- url     : https://prove2.me/submissions/58e0982e-bd05-4558-a8ff-54f80aa82116

import Mathlib
import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset Module
open scoped TensorProduct

namespace Ragel2026DetRank

section General

variable {F : Type} [Field F] {n : ℕ}

theorem evalRows_tprod (l : Fin n → Dual F (Fin n → F)) (X : Matrix (Fin n) (Fin n) F) :
    evalRows (⨂ₜ[F] r : Fin n, l r) X = ∏ r, l r (X r) :=
  PiTensorProduct.dualDistrib_apply _ _

theorem evalRows_sum {ι : Type} (s : Finset ι) (t : ι → TensorSpace F n)
    (X : Matrix (Fin n) (Fin n) F) :
    evalRows (∑ i ∈ s, t i) X = ∑ i ∈ s, evalRows (t i) X := by
  simp [evalRows, map_sum]

theorem evalRows_smul (a : F) (T : TensorSpace F n) (X : Matrix (Fin n) (Fin n) F) :
    evalRows (a • T) X = a * evalRows T X := by
  simp [evalRows]

theorem evalRows_detTensor (X : Matrix (Fin n) (Fin n) F) :
    evalRows (detTensor F n) X = X.det := by
  rw [← Matrix.det_transpose, Matrix.det_apply', detTensor, evalRows_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [evalRows_smul, evalRows_tprod]
  rfl

theorem evalRows_perTensor (X : Matrix (Fin n) (Fin n) F) :
    evalRows (perTensor F n) X = X.permanent := by
  rw [← Matrix.permanent_transpose, Matrix.permanent, perTensor, evalRows_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [evalRows_tprod]
  rfl

theorem evalRows_ext {T T' : TensorSpace F n}
    (h : ∀ X : Matrix (Fin n) (Fin n) F, evalRows T X = evalRows T' X) : T = T' := by
  apply (PiTensorProduct.dualDistribEquiv (R := F) (M := fun _ : Fin n => Fin n → F)).injective
  refine PiTensorProduct.ext (MultilinearMap.ext fun X => ?_)
  exact h X

theorem det_decomposition_iff (R : ℕ) (l : Fin R → Fin n → Dual F (Fin n → F)) :
    (detTensor F n = ∑ i, ⨂ₜ[F] r : Fin n, l i r) ↔
      ∀ X : Matrix (Fin n) (Fin n) F, X.det = ∑ i, ∏ r, l i r (X r) := by
  have key : ∀ X : Matrix (Fin n) (Fin n) F,
      evalRows (∑ i, ⨂ₜ[F] r : Fin n, l i r) X = ∑ i, ∏ r, l i r (X r) := fun X => by
    rw [evalRows_sum]
    exact sum_congr rfl fun i _ => evalRows_tprod _ _
  constructor
  · intro h X
    rw [← key, ← h, evalRows_detTensor]
  · intro h
    refine evalRows_ext fun X => ?_
    rw [key, evalRows_detTensor, h]

theorem detTensor_eq_perTensor [CharP F 2] : detTensor F n = perTensor F n := by
  refine sum_congr rfl fun σ _ => ?_
  have h : ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]
  rw [h, one_smul]

theorem detTensor_ne_zero : detTensor F n ≠ 0 := by
  intro h
  have := evalRows_detTensor (F := F) (n := n) 1
  rw [h] at this
  simp [evalRows] at this

theorem tensorRank_le {T : TensorSpace F n} {R : ℕ} (t : Fin R → TensorSpace F n)
    (ht : ∀ i, IsRankOne (t i)) (h : T = ∑ i, t i) : tensorRank T ≤ R :=
  Nat.sInf_le ⟨t, ht, h⟩

/-- The parity count behind the Houston-Goucher-Johnston formula. -/
theorem count_symmDiff [CharP F 2] (f : Fin n → Fin n) :
    (((univ.filter fun S : Finset (Fin n) => ∀ r, f r ∈ symmDiff S {r}).card : ℕ) : F) =
      if Function.Bijective f then 1 else 0 := by
  split_ifs with hf
  · have : (univ.filter fun S : Finset (Fin n) => ∀ r, f r ∈ symmDiff S {r}) =
        {univ.filter fun c => f c ≠ c} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_symmDiff]
      constructor
      · intro h
        ext c
        obtain ⟨r, rfl⟩ := hf.2 c
        have := h r
        simp only [mem_filter, mem_univ, true_and, ne_eq, hf.1.eq_iff]
        tauto
      · rintro rfl r
        simp only [mem_filter, mem_univ, true_and, ne_eq, hf.1.eq_iff]
        tauto
    rw [this]
    simp
  · have hs : ¬ Function.Surjective f := fun h => hf (Finite.surjective_iff_bijective.1 h)
    simp only [Function.Surjective, not_forall, not_exists] at hs
    obtain ⟨c, hc⟩ := hs
    rw [← nsmul_one, ← sum_const]
    refine sum_involution (fun S _ => symmDiff S {c}) (fun S _ => ?_) (fun S _ _ h => ?_)
      (fun S hS => ?_) (fun S _ => ?_)
    · exact CharTwo.add_self_eq_zero 1
    · have : c ∈ symmDiff S {c} ↔ c ∈ S := by rw [h]
      simp only [mem_symmDiff, mem_singleton] at this
      tauto
    · simp only [mem_filter, mem_univ, true_and, mem_symmDiff, mem_singleton] at hS ⊢
      intro r
      have := hS r
      have := hc r
      tauto
    · simp

theorem tprod_symmDiff_singleton (s : Fin n) :
    (⨂ₜ[F] r : Fin n, ∑ c ∈ symmDiff {s} {r}, coordForm F c) = 0 := by
  refine (PiTensorProduct.tprod F).map_coord_zero s ?_
  simp

theorem perTensor_eq_sum [CharP F 2] :
    perTensor F n = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 1),
      ⨂ₜ[F] r : Fin n, ∑ c ∈ symmDiff S {r}, coordForm F c := by
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 1),
      (⨂ₜ[F] r : Fin n, ∑ c ∈ symmDiff S {r}, coordForm F c) =
      ∑ S : Finset (Fin n), ⨂ₜ[F] r : Fin n, ∑ c ∈ symmDiff S {r}, coordForm F c := by
    refine sum_subset (filter_subset _ _) fun S _ hS => ?_
    simp only [mem_filter, mem_univ, true_and, not_not, card_eq_one] at hS
    obtain ⟨s, rfl⟩ := hS
    exact tprod_symmDiff_singleton s
  have h2 : ∀ S : Finset (Fin n), (⨂ₜ[F] r : Fin n, ∑ c ∈ symmDiff S {r}, coordForm F c) =
      ∑ f : Fin n → Fin n, if (∀ r, f r ∈ symmDiff S {r}) then
        ⨂ₜ[F] r : Fin n, coordForm F (f r) else 0 := by
    intro S
    rw [MultilinearMap.map_sum_finset, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext f
    simp [Fintype.mem_piFinset]
  rw [h1, sum_congr rfl fun S _ => h2 S, sum_comm]
  have h3 : ∀ f : Fin n → Fin n, (∑ S : Finset (Fin n), if (∀ r, f r ∈ symmDiff S {r}) then
        ⨂ₜ[F] r : Fin n, coordForm F (f r) else 0) =
      if Function.Bijective f then ⨂ₜ[F] r : Fin n, coordForm F (f r) else 0 := by
    intro f
    rw [← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul F, count_symmDiff]
    split_ifs <;> simp
  rw [sum_congr rfl fun f _ => h3 f, ← sum_filter, perTensor]
  refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩)
    (fun σ _ τ _ h => Equiv.coe_fn_injective h) (fun f hf => ?_) (fun _ _ => rfl)
  exact ⟨Equiv.ofBijective f (mem_filter.1 hf).2, mem_univ _, rfl⟩

theorem hgj_formula [CharP F 2] (X : Matrix (Fin n) (Fin n) F) :
    X.det = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 1),
      ∏ r, ∑ c ∈ symmDiff S {r}, X r c := by
  rw [← evalRows_detTensor, detTensor_eq_perTensor, perTensor_eq_sum, evalRows_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [evalRows_tprod]
  refine prod_congr rfl fun r _ => ?_
  simp [coordForm]

theorem card_ne_one : (univ.filter (fun S : Finset (Fin n) => S.card ≠ 1)).card = 2 ^ n - n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
    (fun S => S.card = 1)
  have h1 : (univ.filter fun S : Finset (Fin n) => S.card = 1).card = n := by
    have := card_powersetCard 1 (univ : Finset (Fin n))
    rw [powersetCard_eq_filter, powerset_univ] at this
    rw [this]
    simp
  rw [h1] at h
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin] at h
  simp only [ne_eq]
  omega

theorem tensorRank_per_le [CharP F 2] : tensorRank (perTensor F n) ≤ 2 ^ n - n := by
  rw [← card_ne_one (n := n)]
  set s := univ.filter (fun S : Finset (Fin n) => S.card ≠ 1)
  refine tensorRank_le (fun i => ⨂ₜ[F] r : Fin n,
    ∑ c ∈ symmDiff (s.equivFin.symm i : Finset (Fin n)) {r}, coordForm F c)
    (fun i => ⟨_, rfl⟩) ?_
  rw [perTensor_eq_sum, ← sum_coe_sort s]
  exact (Equiv.sum_comp s.equivFin.symm (fun S : s => ⨂ₜ[F] r : Fin n,
    ∑ c ∈ symmDiff (S : Finset (Fin n)) {r}, coordForm F c)).symm

theorem tensorRank_det_le [CharP F 2] : tensorRank (detTensor F n) ≤ 2 ^ n - n := by
  rw [detTensor_eq_perTensor]
  exact tensorRank_per_le

end General

section CharSums

variable {n : ℕ}

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  fin_cases a <;> fin_cases b <;> simp [sgn, ZMod.val] <;> rfl

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

theorem sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

theorem charSum_mul_mul (P Q U : Matrix (Fin n) (Fin n) (ZMod 2)) (hP : IsUnit P)
    (hQ : IsUnit Q) : charSum (P * U * Q) = charSum U := by
  obtain ⟨p, hp⟩ := (Matrix.isUnit_transpose P).2 hP
  obtain ⟨q, hq⟩ := (Matrix.isUnit_transpose Q).2 hQ
  unfold charSum
  congr 1
  refine Fintype.sum_equiv ((Equiv.mulLeft p).trans (Equiv.mulRight q)) _ _ fun X => ?_
  congr 1
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, Units.val_mul, hp, hq,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem charSum_submatrix (U : Matrix (Fin n) (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin n)) :
    charSum (U.submatrix σ σ) = charSum U := by
  have h : U.submatrix σ σ = (σ.permMatrix (ZMod 2)) * U * (σ⁻¹.permMatrix (ZMod 2)) := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      Equiv.Perm.inv_def]
  have hu : ∀ τ : Equiv.Perm (Fin n), IsUnit (τ.permMatrix (ZMod 2)) := fun τ => by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permutation]
    exact (Units.isUnit (Equiv.Perm.sign τ)).map (Int.castRingHom (ZMod 2))
  rw [h, charSum_mul_mul _ _ _ (hu _) (hu _)]

/-- The sum in Lemma 1 depends only on the rank of `U`. -/
theorem charSum_eq_of_rank_eq (U U' : Matrix (Fin n) (Fin n) (ZMod 2)) (h : U.rank = U'.rank) :
    charSum U = charSum U' := by
  obtain ⟨V, W, e, hV, hW, he⟩ := Matrix.exists_rank_normal_form U
  obtain ⟨V', W', e', hV', hW', he'⟩ := Matrix.exists_rank_normal_form U'
  rw [← charSum_mul_mul V W U hV hW, ← charSum_mul_mul V' W' U' hV' hW', he, he']
  generalize U.rank = a at *
  subst h
  set N : Matrix _ _ (ZMod 2) := Matrix.fromBlocks (1 : Matrix (Fin U'.rank) (Fin U'.rank) (ZMod 2)) 0 0
    (0 : Matrix (Fin (Fintype.card (Fin n) - U'.rank)) (Fin (Fintype.card (Fin n) - U'.rank)) (ZMod 2))
  have : N.submatrix e e = (N.submatrix e' e').submatrix (e.trans e'.symm) (e.trans e'.symm) := by
    ext i j
    simp
  rw [this, charSum_submatrix]

theorem rank_partialId {k : ℕ} (hk : k ≤ n) : (partialId n k).rank = k := by
  rw [partialId, Matrix.rank_diagonal, Fintype.card_subtype]
  have : (univ.filter fun i : Fin n => (if i.val < k then (1 : ZMod 2) else 0) ≠ 0) =
      univ.filter fun i : Fin n => i.val < k := by
    ext i
    simp
  rw [this, Fin.card_filter_val_lt, min_eq_right hk]

theorem mem_span_partialId (k : Fin n) (v : Fin n → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) (Set.range (partialId n k).row) ↔ ∀ j, k ≤ j → v j = 0 := by
  constructor
  · intro h j hj
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hij : i = j
      · subst hij
        simpa [partialId, Matrix.row] using hj
      · simp [partialId, Matrix.row, Matrix.diagonal_apply_ne _ hij]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · intro h
    have : v = ∑ i, v i • (partialId n k).row i := by
      ext j
      have hr : ∀ i, (partialId n k).row i j = if i = j then (if i.val < k.val then 1 else 0)
          else 0 := fun i => Matrix.diagonal_apply ..
      simp only [Finset.sum_apply, Pi.smul_apply, hr, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' univ j]
      by_cases hj : j.val < k.val
      · simp [hj]
      · simp [hj, h j (by simpa using hj)]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Replacing the zero row `k` of `M_k` by `v` gives rank `k` if `v` is in the row space of `M_k`,
and rank `k + 1` otherwise. -/
theorem rank_updateRow (k : Fin n) (v : Fin n → ZMod 2) :
    ((partialId n k).updateRow k v).rank = if ∀ j, k ≤ j → v j = 0 then k.val else k.val + 1 := by
  have hspan : Submodule.span (ZMod 2) (Set.range ((partialId n k).updateRow k v).row) =
      Submodule.span (ZMod 2) (Set.range (partialId n k).row) ⊔ Submodule.span (ZMod 2) {v} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = k
      · subst hi
        have : ((partialId n i).updateRow i v).row i = v := Matrix.updateRow_self
        rw [this]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      · have : ((partialId n k).updateRow k v).row i = (partialId n k).row i :=
          Matrix.updateRow_ne hi
        rw [this]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i = k
        · subst hi
          have : (partialId n i).row i = 0 := by
            ext j
            simp [partialId, Matrix.row, Matrix.diagonal_apply]
          rw [this]
          exact Submodule.zero_mem _
        · have : ((partialId n k).updateRow k v).row i = (partialId n k).row i :=
            Matrix.updateRow_ne hi
          rw [← this]
          exact Submodule.subset_span ⟨i, rfl⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨k, Matrix.updateRow_self⟩
  have hM : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (partialId n k).row)) = k.val := by
    rw [← Matrix.rank_eq_finrank_span_row, rank_partialId k.isLt.le]
  rw [Matrix.rank_eq_finrank_span_row, hspan]
  split_ifs with h
  · rw [sup_eq_left.2, hM]
    rwa [Submodule.span_singleton_le_iff_mem, mem_span_partialId]
  · rw [Submodule.finrank_sup_span_singleton, hM]
    rwa [mem_span_partialId]

theorem card_rowSpace (k : Fin n) :
    (univ.filter fun v : Fin n → ZMod 2 => ∀ j, k ≤ j → v j = 0).card = 2 ^ k.val := by
  have : (univ.filter fun v : Fin n → ZMod 2 => ∀ j, k ≤ j → v j = 0) =
      Fintype.piFinset fun j : Fin n => if j < k then univ else {0} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    by_cases hj : j < k
    · simp [hj]
    · simp [hj, not_lt.1 hj]
  rw [this, Fintype.card_piFinset]
  have h2 : ∀ j : Fin n, (if j < k then (univ : Finset (ZMod 2)) else {0}).card =
      if j < k then 2 else 1 := fun j => by split_ifs <;> simp [ZMod.card]
  have h3 : (univ.filter fun j : Fin n => j < k) = Iio k := by
    ext j
    simp
  rw [prod_congr rfl fun j _ => h2 j, prod_ite, h3]
  simp

theorem sum_sgn_dot (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    ∑ v : Fin n → ZMod 2, sgn (∑ c, v c * x c) = 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hx
  simp only [sgn_sum]
  rw [← Fintype.prod_sum (fun c (a : ZMod 2) => sgn (a * x c))]
  refine prod_eq_zero (mem_univ c) ?_
  have : x c = 1 := by
    have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact h _ hc
  have h2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this, h2, sum_pair (by decide)]
  simp [sgn_zero, sgn_one]

theorem row_ne_zero (X : GL (Fin n) (ZMod 2)) (k : Fin n) :
    (X : Matrix (Fin n) (Fin n) (ZMod 2)) k ≠ 0 := by
  intro h
  have h1 := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
  rw [Matrix.det_eq_zero_of_row_eq_zero k fun j => congrFun h j] at h1
  exact not_isUnit_zero h1

/-- The double sum `Σ` over `v` and `X` vanishes. -/
theorem sum_charSum_updateRow (k : Fin n) :
    ∑ v : Fin n → ZMod 2, charSum ((partialId n k).updateRow k v) = 0 := by
  unfold charSum
  rw [← mul_sum, sum_comm, sum_eq_zero, mul_zero]
  intro X _
  set Y : Matrix (Fin n) (Fin n) (ZMod 2) := (X : Matrix (Fin n) (Fin n) (ZMod 2))
  have hz : ∀ j, partialId n k k j = 0 := fun j => by
    simp [partialId, Matrix.diagonal_apply]
  have h : ∀ v : Fin n → ZMod 2,
      sgn (Matrix.trace ((partialId n k).updateRow k v * Y.transpose)) =
      sgn (Matrix.trace (partialId n k * Y.transpose)) * sgn (∑ c, v c * Y k c) := by
    intro v
    rw [← sgn_add]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase (a := k) _ (fun i => ∑ j,
      partialId n k i j * Y i j) (mem_univ k)]
    simp only [Matrix.updateRow_self, hz, zero_mul, sum_const_zero, zero_add]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Matrix.updateRow_ne (ne_of_mem_erase hi)]
  rw [sum_congr rfl fun v _ => h v, ← mul_sum, sum_sgn_dot _ (row_ne_zero X k), mul_zero]

/-- The recurrence of Lemma 1 (`k` here is the paper's `k - 1`). -/
theorem charSum_recurrence (k : Fin n) :
    2 ^ k.val * charSum (partialId n k) + (2 ^ n - 2 ^ k.val) * charSum (partialId n (k.val + 1)) =
      0 := by
  have h := sum_charSum_updateRow k
  rw [← sum_filter_add_sum_filter_not univ (fun v : Fin n → ZMod 2 => ∀ j, k ≤ j → v j = 0)] at h
  rw [sum_congr rfl fun v hv => charSum_eq_of_rank_eq _ (partialId n k) (by
      rw [rank_updateRow, if_pos (mem_filter.1 hv).2, rank_partialId k.isLt.le]),
    sum_congr (s₁ := univ.filter fun v : Fin n → ZMod 2 => ¬ ∀ j, k ≤ j → v j = 0) rfl
      fun v hv => charSum_eq_of_rank_eq _ (partialId n (k.val + 1)) (by
      rw [rank_updateRow, if_neg (mem_filter.1 hv).2, rank_partialId k.isLt]),
    sum_const, sum_const, card_rowSpace] at h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod 2)))
    (fun v => ∀ j, k ≤ j → v j = 0)
  rw [card_rowSpace] at hc
  have hc2 : (univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp [ZMod.card]
  rw [hc2] at hc
  have hc' : ((univ.filter fun v : Fin n → ZMod 2 => ¬ ∀ j, k ≤ j → v j = 0).card : ℚ) =
      2 ^ n - 2 ^ k.val := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast hc
  rw [nsmul_eq_mul, nsmul_eq_mul, hc'] at h
  exact_mod_cast h

theorem charSum_zero : charSum (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  have : (Fintype.card (GL (Fin n) (ZMod 2)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [charSum, sgn_zero, this]

theorem D_succ (n j : ℕ) : D n (j + 1) = D n j * (2 ^ (n - j) - 1) := by
  simp [D, prod_range_succ]

theorem factor_pos {n j : ℕ} (h : j < n) : (0 : ℚ) < 2 ^ (n - j) - 1 := by
  have : (1 : ℚ) < 2 ^ (n - j) := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem D_pos {n j : ℕ} (h : j ≤ n) : 0 < D n j :=
  prod_pos fun i hi => factor_pos (by have := mem_range.1 hi; omega)

theorem charSum_partialId {k : ℕ} (hk : k ≤ n) : charSum (partialId n k) = (-1) ^ k / D n k := by
  induction k with
  | zero =>
    have : partialId n 0 = 0 := by
      ext i j
      simp [partialId]
    rw [this, charSum_zero]
    simp [D]
  | succ k ih =>
    have h := charSum_recurrence (⟨k, hk⟩ : Fin n)
    simp only at h
    rw [ih (by omega)] at h
    have h1 := factor_pos (n := n) (j := k) hk
    have h2 := D_pos (n := n) (j := k) (by omega)
    have h3 : (2 : ℚ) ^ n = 2 ^ k * 2 ^ (n - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [D_succ, eq_div_iff (by positivity)]
    rw [h3] at h
    have h4 : (2 : ℚ) ^ k ≠ 0 := by positivity
    have h5 : (-1) ^ k / D n k + (2 ^ (n - k) - 1) * charSum (partialId n (k + 1)) = 0 := by
      apply mul_left_cancel₀ h4
      linear_combination h
    rw [div_add' _ _ _ h2.ne', div_eq_zero_iff, or_iff_left h2.ne'] at h5
    rw [pow_succ]
    linear_combination h5

/-- Lemma 1. -/
theorem lemma_1 (U : Matrix (Fin n) (Fin n) (ZMod 2)) :
    charSum U = (-1) ^ U.rank / D n U.rank := by
  have hr : U.rank ≤ n := by simpa using U.rank_le_width
  rw [charSum_eq_of_rank_eq U (partialId n U.rank) (rank_partialId hr).symm, charSum_partialId hr]

end CharSums

section Support

variable {n : ℕ}

theorem indicator_eq (a : ZMod 2) : (if a = 1 then (1 : ℚ) else 0) = (1 + -sgn a) / 2 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · simp [sgn_zero]
  · norm_num [sgn_one]

theorem prod_eq_one_iff (a : Fin n → ZMod 2) : ∏ r, a r = 1 ↔ ∀ r, a r = 1 := by
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  constructor
  · intro h r
    refine h01 _ fun h0 => ?_
    rw [prod_eq_zero (mem_univ r) h0] at h
    exact zero_ne_one h
  · intro h
    exact prod_eq_one fun r _ => h r

theorem trace_rowsOn (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.trace (rowsOn w S * X.transpose) = ∑ r ∈ S, ∑ c, w r c * X r c := by
  have h : ∀ r, (∑ c, rowsOn w S r c * X r c) = if r ∈ S then ∑ c, w r c * X r c else 0 := by
    intro r
    by_cases hr : r ∈ S <;> simp [rowsOn, hr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, h]
  rw [← sum_filter]
  simp

theorem indicator_expansion (w : Fin n → Fin n → ZMod 2) (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (if ∏ r, ∑ c, w r c * X r c = 1 then (1 : ℚ) else 0) =
      1 / 2 ^ n * ∑ S : Finset (Fin n),
        (-1) ^ S.card * sgn (Matrix.trace (rowsOn w S * X.transpose)) := by
  have h1 : (if ∏ r, ∑ c, w r c * X r c = 1 then (1 : ℚ) else 0) =
      ∏ r, if ∑ c, w r c * X r c = 1 then (1 : ℚ) else 0 := by
    rw [prod_ite_zero]
    simp only [prod_eq_one_iff, mem_univ, true_imp_iff, prod_const_one]
  rw [h1, prod_congr rfl fun r _ => indicator_eq _, prod_div_distrib, prod_one_add]
  simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ, trace_rowsOn, sgn_sum]
  rw [div_eq_mul_one_div, mul_comm]
  congr 1
  exact sum_congr rfl fun S _ => prod_neg _

/-- The exact evaluation of the support size as an alternating sum of character sums. -/
theorem support_expansion (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (w : Fin n → Fin n → ZMod 2) (hw : ∀ r x, l r x = ∑ c, w r c * x c) :
    2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
        Fintype.card (GL (Fin n) (ZMod 2)) =
      ∑ S : Finset (Fin n), (-1) ^ S.card * charSum (rowsOn w S) := by
  have hc : ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) =
      ∑ X : GL (Fin n) (ZMod 2), 1 / 2 ^ n * ∑ S : Finset (Fin n), (-1) ^ S.card *
        sgn (Matrix.trace (rowsOn w S * (X : Matrix (Fin n) (Fin n) (ZMod 2)).transpose)) := by
    rw [glSupport, card_filter]
    push_cast
    refine sum_congr rfl fun X _ => ?_
    rw [← indicator_expansion, evalRows_tprod]
    simp only [hw]
  rw [hc, ← mul_sum, sum_comm]
  have hp : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hp, one_mul, div_eq_mul_one_div, mul_comm, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [charSum, ← mul_sum]
  ring

theorem rank_rowsOn (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n)) :
    (rowsOn w S).rank = finrank (ZMod 2) (Submodule.span (ZMod 2) (w '' (S : Set (Fin n)))) := by
  rw [Matrix.rank_eq_finrank_span_row]
  suffices h : Submodule.span (ZMod 2) (Set.range (rowsOn w S).row) =
      Submodule.span (ZMod 2) (w '' (S : Set (Fin n))) by rw [h]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    by_cases hr : r ∈ S
    · have : (rowsOn w S).row r = w r := by
        ext c
        simp [rowsOn, Matrix.row, hr]
      rw [this]
      exact Submodule.subset_span ⟨r, hr, rfl⟩
    · have : (rowsOn w S).row r = 0 := by
        ext c
        simp [rowsOn, Matrix.row, hr]
      rw [this]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    refine Submodule.subset_span ⟨r, ?_⟩
    ext c
    simp [rowsOn, Matrix.row, mem_coe.1 hr]

/-- Deleting one of two indices with equal vectors does not change the alternating sum. -/
theorem sum_erase_duplicate (w : Fin n → Fin n → ZMod 2) (I : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (h : w a = w b) :
    ∑ S ∈ I.powerset, (-1) ^ S.card * charSum (rowsOn w S) =
      ∑ S ∈ (I.erase a).powerset, (-1) ^ S.card * charSum (rowsOn w S) := by
  conv_lhs => rw [← insert_erase ha]
  rw [sum_powerset_insert (notMem_erase a I), add_eq_left]
  have hb' : b ∈ I.erase a := mem_erase.2 ⟨hab.symm, hb⟩
  rw [← insert_erase hb', sum_powerset_insert (notMem_erase b _), ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  rw [mem_powerset] at hS
  have hbS : b ∉ S := fun hh => notMem_erase b _ (hS hh)
  have haS : a ∉ S := fun hh => notMem_erase a I (mem_of_mem_erase (hS hh))
  have haS' : a ∉ insert b S := by simp [hab, haS]
  have hr : charSum (rowsOn w (insert a (insert b S))) = charSum (rowsOn w (insert a S)) := by
    apply charSum_eq_of_rank_eq
    rw [rank_rowsOn, rank_rowsOn]
    rw [coe_insert, coe_insert, coe_insert, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_insert_eq, h, Set.insert_eq_of_mem (Set.mem_insert _ _)]
  rw [hr, card_insert_of_notMem haS', card_insert_of_notMem hbS, card_insert_of_notMem haS]
  ring

/-- After deleting duplicates, a nonempty index set with pairwise distinct vectors remains. -/
theorem exists_injOn (w : Fin n → Fin n → ZMod 2) (I : Finset (Fin n)) (hI : I.Nonempty) :
    ∃ J ⊆ I, J.Nonempty ∧ Set.InjOn w J ∧
      ∑ S ∈ I.powerset, (-1) ^ S.card * charSum (rowsOn w S) =
        ∑ S ∈ J.powerset, (-1) ^ S.card * charSum (rowsOn w S) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases hinj : Set.InjOn w I
    · exact ⟨I, Subset.refl _, hI, hinj, rfl⟩
    · simp only [Set.InjOn, not_forall] at hinj
      obtain ⟨a, ha, b, hb, h, hab⟩ := hinj
      have ha' := mem_coe.1 ha
      have hb' := mem_coe.1 hb
      obtain ⟨J, hJ, hJn, hJi, hs⟩ := ih (I.erase a) (erase_ssubset ha')
        ⟨b, mem_erase.2 ⟨Ne.symm hab, hb'⟩⟩
      exact ⟨J, hJ.trans (erase_subset _ _), hJn, hJi,
        (sum_erase_duplicate w I a b ha' hb' hab h).trans hs⟩

theorem support_reduced_arch (hn : 1 ≤ n) (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (w : Fin n → Fin n → ZMod 2) (hw : ∀ r x, l r x = ∑ c, w r c * x c) :
    ∃ J : Finset (Fin n), J.Nonempty ∧ Set.InjOn w J ∧
      2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
          Fintype.card (GL (Fin n) (ZMod 2)) =
        ∑ S ∈ J.powerset, (-1) ^ (S.card + (rowsOn w S).rank) / D n (rowsOn w S).rank := by
  obtain ⟨J, -, hJn, hJi, hs⟩ := exists_injOn w univ ⟨⟨0, hn⟩, mem_univ _⟩
  refine ⟨J, hJn, hJi, ?_⟩
  rw [support_expansion l w hw, ← powerset_univ, hs]
  refine sum_congr rfl fun S _ => ?_
  rw [lemma_1, pow_add]
  ring

theorem rank_rowsOn_le (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n)) :
    (rowsOn w S).rank ≤ S.card := by
  classical
  rw [rank_rowsOn, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- Pairwise distinct nonzero vectors `w_r`, `r ∈ S`, satisfy `|S| + 1 ≤ 2^{d(S)}`. -/
theorem card_lt_two_pow_rank (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (hinj : Set.InjOn w S) (h0 : ∀ r ∈ S, w r ≠ 0) : S.card + 1 ≤ 2 ^ (rowsOn w S).rank := by
  classical
  rw [rank_rowsOn]
  set V := Submodule.span (ZMod 2) (w '' (S : Set (Fin n)))
  have hV : Nat.card V = 2 ^ finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  rw [← hV, ← card_image_of_injOn hinj]
  have h0' : (0 : Fin n → ZMod 2) ∉ S.image w := by
    simp only [mem_image, not_exists, not_and]
    exact h0
  rw [← card_insert_of_notMem h0', ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  refine Nat.card_mono (Set.toFinite (V : Set (Fin n → ZMod 2))) ?_
  intro x hx
  simp only [coe_insert, coe_image, Set.mem_insert_iff] at hx
  rcases hx with rfl | hx
  · exact V.zero_mem
  · exact Submodule.subset_span hx

theorem D_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : D n i ≤ D n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    rw [D_succ]
    have h1 := D_pos (n := n) (j := j) (by omega)
    have h2 : (2 : ℚ) ≤ 2 ^ (n - j) := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - j) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith

/-- The bound for the summand of `S` in terms of `|S|`. -/
def termBound (n j : ℕ) : ℚ :=
  if j = 0 then 1 else if j = 1 then 1 / D n 1 else if j = 2 then 1 / D n 2 else 1 / D n 3

theorem rank_eq_card_of_card_le_two (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (hinj : Set.InjOn w S) (h0 : ∀ r ∈ S, w r ≠ 0) (hS : S.card ≤ 2) :
    (rowsOn w S).rank = S.card := by
  have h1 := rank_rowsOn_le w S
  have h2 := card_lt_two_pow_rank w S hinj h0
  generalize (rowsOn w S).rank = d at *
  generalize S.card = s at *
  interval_cases s <;> interval_cases d <;> simp_all

/-- Every `S` with `|S| ≥ 3` contributes at most `1 / D₃`. -/
theorem term_le_of_three_le (hn : 3 ≤ n) (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (hinj : Set.InjOn w S) (h0 : ∀ r ∈ S, w r ≠ 0) (hS : 3 ≤ S.card) :
    (-1) ^ (S.card + (rowsOn w S).rank) / D n (rowsOn w S).rank ≤ 1 / D n 3 := by
  have h1 := rank_rowsOn_le w S
  have h2 := card_lt_two_pow_rank w S hinj h0
  have h3 : (rowsOn w S).rank ≤ n := by simpa using (rowsOn w S).rank_le_width
  generalize (rowsOn w S).rank = d at *
  have hD3 := D_pos hn
  by_cases hd : 3 ≤ d
  · have hDd := D_pos h3
    have hm := D_mono (n := n) hd h3
    calc (-1 : ℚ) ^ (S.card + d) / D n d ≤ 1 / D n d := by
          refine div_le_div_of_nonneg_right ?_ hDd.le
          rcases neg_one_pow_eq_or ℚ (S.card + d) with h | h <;> rw [h]
          norm_num
      _ ≤ 1 / D n 3 := one_div_le_one_div_of_le hD3 hm
  · have hd2 : d = 2 := by
      have : d ≤ 2 := by omega
      interval_cases d <;> omega
    subst hd2
    have hc : S.card = 3 := by omega
    rw [hc]
    have hD2 := D_pos (n := n) (j := 2) (by omega)
    calc (-1 : ℚ) ^ (3 + 2) / D n 2 ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ hD2.le
          norm_num
      _ ≤ 1 / D n 3 := by positivity

theorem term_le (hn : 3 ≤ n) (w : Fin n → Fin n → ZMod 2) (S : Finset (Fin n))
    (hinj : Set.InjOn w S) (h0 : ∀ r ∈ S, w r ≠ 0) :
    (-1) ^ (S.card + (rowsOn w S).rank) / D n (rowsOn w S).rank ≤ termBound n S.card := by
  by_cases hS : 3 ≤ S.card
  · rw [termBound, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact term_le_of_three_le hn w S hinj h0 hS
  · rw [rank_eq_card_of_card_le_two w S hinj h0 (by omega)]
    have : S.card ≤ 2 := by omega
    generalize S.card = s at *
    interval_cases s <;> norm_num [termBound, D]

theorem termBound_nonneg (hn : 3 ≤ n) (j : ℕ) : 0 ≤ termBound n j := by
  have h1 := D_pos (n := n) (j := 1) (by omega)
  have h2 := D_pos (n := n) (j := 2) (by omega)
  have h3 := D_pos hn
  unfold termBound
  split_ifs <;> positivity

theorem sum_termBound (hn : 3 ≤ n) :
    ∑ S : Finset (Fin n), termBound n S.card =
      1 + n / D n 1 + (n.choose 2 : ℚ) / D n 2 +
        (2 ^ n - 1 - n - (n.choose 2 : ℚ)) / D n 3 := by
  have h := sum_powerset_apply_card (termBound n) (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [h]
  have hs : ∑ j ∈ range (n + 1), (n.choose j : ℚ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [sum_range_succ', sum_range_succ', sum_range_succ'] at hs ⊢
  have ht : ∀ j, termBound (m + 2) (j + 1 + 1 + 1) = 1 / D (m + 2) 3 := fun j => by
    simp [termBound]
  simp only [ht, nsmul_eq_mul]
  rw [← sum_mul]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one] at hs ⊢
  have e : ∑ j ∈ range m, ((m + 2).choose (j + 1 + 1 + 1) : ℚ) =
      2 ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℚ) - ((m + 2).choose 2 : ℚ) := by
    linear_combination hs
  rw [e]
  simp only [termBound]
  norm_num
  ring

/-- Inequality (5). -/
theorem support_le (hn : 3 ≤ n) (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (hl : ∀ r, l r ≠ 0) :
    2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
        Fintype.card (GL (Fin n) (ZMod 2)) ≤
      1 + n / D n 1 + (n.choose 2 : ℚ) / D n 2 +
        (2 ^ n - 1 - n - (n.choose 2 : ℚ)) / D n 3 := by
  set w : Fin n → Fin n → ZMod 2 := fun r c => l r (Pi.single c 1)
  have hw : ∀ r x, l r x = ∑ c, w r c * x c := fun r x => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine sum_congr rfl fun c _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext i
    simp [Pi.single_apply, eq_comm]
  have hw0 : ∀ r, w r ≠ 0 := fun r h => hl r (LinearMap.ext fun x => by simp [hw, h])
  obtain ⟨J, -, hJi, hs⟩ := support_reduced_arch (by omega) l w hw
  rw [hs, ← sum_termBound hn]
  calc _ ≤ ∑ S ∈ J.powerset, termBound n S.card := by
        refine sum_le_sum fun S hS => term_le hn w S ?_ fun r _ => hw0 r
        exact hJi.mono (coe_subset.2 (mem_powerset.1 hS))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => termBound_nonneg hn _

theorem choose_two_add_six_le {n : ℕ} (hn : 5 ≤ n) : n.choose 2 + 6 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    have h2 : n ≤ 2 ^ (n - 1) := by
      have := Nat.lt_two_pow_self (n := n - 1)
      omega
    have h3 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- The final numerical estimate in the proof of Lemma 2. -/
theorem final_bound (hn : 3 ≤ n) :
    1 + n / D n 1 + (n.choose 2 : ℚ) / D n 2 + (2 ^ n - 1 - n - (n.choose 2 : ℚ)) / D n 3 <
      2 ^ n / (2 ^ n - n - 1) := by
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · interval_cases n
    · norm_num [D, prod_range_succ, Nat.choose]
    · norm_num [D, prod_range_succ, Nat.choose]
  · have hc : (n.choose 2 : ℚ) + 6 ≤ 2 ^ (n - 1) := by exact_mod_cast choose_two_add_six_le h5
    have hc0 : (0 : ℚ) ≤ (n.choose 2 : ℚ) := by positivity
    have e1 : (2 : ℚ) ^ n = 4 * 2 ^ (n - 2) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    have e2 : (2 : ℚ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    have hy : (8 : ℚ) ≤ 2 ^ (n - 2) := by
      calc (8 : ℚ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (n - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn0 : (5 : ℚ) ≤ n := by exact_mod_cast h5
    have hnx : (n : ℚ) + 1 < 2 ^ n := by
      have : n + 1 < 2 ^ n := by
        have h1 := Nat.lt_two_pow_self (n := n - 1)
        have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        omega
      exact_mod_cast this
    simp only [D, prod_range_succ, prod_range_zero, one_mul, Nat.sub_zero]
    rw [e2] at hc ⊢
    rw [e1] at hnx ⊢
    generalize (2 : ℚ) ^ (n - 2) = y at *
    generalize (n.choose 2 : ℚ) = c at *
    generalize (n : ℚ) = m at *
    have p1 : 0 < 4 * y - 1 := by linarith
    have p2 : 0 < 2 * y - 1 := by linarith
    have p3 : 0 < y - 1 := by linarith
    have p4 : 0 < 4 * y - m - 1 := by linarith
    have s1 : c / ((4 * y - 1) * (2 * y - 1)) +
        (4 * y - 1 - m - c) / ((4 * y - 1) * (2 * y - 1) * (y - 1)) < 1 / (4 * y - 1) := by
      have : c / ((4 * y - 1) * (2 * y - 1)) +
          (4 * y - 1 - m - c) / ((4 * y - 1) * (2 * y - 1) * (y - 1)) =
          (c * (y - 1) + (4 * y - 1 - m - c)) / ((4 * y - 1) * (2 * y - 1) * (y - 1)) := by
        field_simp
      rw [this, div_lt_div_iff₀ (by positivity) p1]
      have : c * (y - 1) + (4 * y - 1 - m - c) < (2 * y - 1) * (y - 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℚ) ≤ y - 2)]
      nlinarith [mul_lt_mul_of_pos_right this p1]
    have s2 : (m + 1) / (4 * y - 1) < (m + 1) / (4 * y - m - 1) :=
      div_lt_div_of_pos_left (by linarith) p4 (by linarith)
    have s3 : 4 * y / (4 * y - m - 1) = 1 + (m + 1) / (4 * y - m - 1) := by
      field_simp
      ring
    have s4 : (m + 1) / (4 * y - 1) = m / (4 * y - 1) + 1 / (4 * y - 1) := add_div _ _ _
    rw [s3]
    linarith

/-- Lemma 2. -/
theorem lemma_2 (hn : 3 ≤ n) (T : TensorSpace (ZMod 2) n) (hT : IsRankOne T) (h0 : T ≠ 0) :
    ((glSupport T).card : ℚ) < Fintype.card (GL (Fin n) (ZMod 2)) / (2 ^ n - n - 1) := by
  obtain ⟨l, rfl⟩ := hT
  have hl : ∀ r, l r ≠ 0 := fun r h =>
    h0 ((PiTensorProduct.tprod (ZMod 2)).map_coord_zero r h)
  have h := (support_le hn l hl).trans_lt (final_bound hn)
  have hG : (0 : ℚ) < Fintype.card (GL (Fin n) (ZMod 2)) := by
    exact_mod_cast Fintype.card_pos
  have hp : (0 : ℚ) < 2 ^ n := by positivity
  rw [mul_div_assoc, div_eq_mul_one_div ((2 : ℚ) ^ n) _, mul_lt_mul_iff_right₀ hp,
    div_lt_iff₀ hG] at h
  rw [div_eq_mul_one_div, mul_comm]
  exact h

end Support

section Main

variable {n : ℕ}

theorem pow_sub_pos (hn : 3 ≤ n) : (0 : ℚ) < 2 ^ n - n - 1 := by
  have : n + 1 < 2 ^ n := by
    have h1 := Nat.lt_two_pow_self (n := n - 1)
    have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have h : (n : ℚ) + 1 < 2 ^ n := by exact_mod_cast this
  linarith

/-- In any decomposition of `det_n` over `F₂`, the supports of the summands cover `GLₙ(F₂)`. -/
theorem supports_cover (R : ℕ) (t : Fin R → TensorSpace (ZMod 2) n)
    (h : detTensor (ZMod 2) n = ∑ i, t i) (X : GL (Fin n) (ZMod 2)) : ∃ i, X ∈ glSupport (t i) := by
  by_contra hne
  push Not at hne
  have h01 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  have h1 : evalRows (detTensor (ZMod 2) n) (X : Matrix (Fin n) (Fin n) (ZMod 2)) = 0 := by
    rw [h, evalRows_sum]
    exact sum_eq_zero fun i _ => h01 _ fun hi => hne i (mem_filter.2 ⟨mem_univ _, hi⟩)
  rw [evalRows_detTensor] at h1
  exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero h1

theorem lower_bound (hn : 3 ≤ n) (R : ℕ) (t : Fin R → TensorSpace (ZMod 2) n)
    (ht : ∀ i, IsRankOne (t i)) (h : detTensor (ZMod 2) n = ∑ i, t i) : 2 ^ n - n ≤ R := by
  classical
  have hG : (0 : ℚ) < Fintype.card (GL (Fin n) (ZMod 2)) := by
    exact_mod_cast Fintype.card_pos
  have hq := pow_sub_pos hn
  have hb : ∀ i, ((glSupport (t i)).card : ℚ) <
      Fintype.card (GL (Fin n) (ZMod 2)) / (2 ^ n - n - 1) := by
    intro i
    by_cases h0 : t i = 0
    · have : glSupport (t i) = ∅ := by
        rw [h0, glSupport]
        refine filter_eq_empty_iff.2 fun X _ => ?_
        simp [evalRows]
      rw [this, card_empty, Nat.cast_zero]
      positivity
    · exact lemma_2 hn _ (ht i) h0
  have hcov : (univ : Finset (GL (Fin n) (ZMod 2))) ⊆ univ.biUnion fun i => glSupport (t i) := by
    intro X _
    obtain ⟨i, hi⟩ := supports_cover R t h X
    exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩
  have h1 : (Fintype.card (GL (Fin n) (ZMod 2)) : ℚ) ≤ ∑ i, ((glSupport (t i)).card : ℚ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have hR : (univ : Finset (Fin R)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at h1
    linarith
  have h2 := h1.trans_lt (sum_lt_sum_of_nonempty hR fun i _ => hb i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', lt_div_iff₀ hq,
    mul_comm, mul_lt_mul_iff_left₀ hG] at h2
  have h3 : (2 : ℚ) ^ n < R + n + 1 := by linarith
  have h4 : 2 ^ n < R + n + 1 := by exact_mod_cast h3
  omega

theorem exists_decomposition :
    ∃ t : Fin (tensorRank (detTensor (ZMod 2) n)) → TensorSpace (ZMod 2) n,
      (∀ i, IsRankOne (t i)) ∧ detTensor (ZMod 2) n = ∑ i, t i := by
  have hne : {R : ℕ | ∃ t : Fin R → TensorSpace (ZMod 2) n,
      (∀ i, IsRankOne (t i)) ∧ detTensor (ZMod 2) n = ∑ i, t i}.Nonempty := by
    rw [detTensor_eq_perTensor, perTensor_eq_sum]
    set s := univ.filter (fun S : Finset (Fin n) => S.card ≠ 1)
    refine ⟨s.card, fun i => ⨂ₜ[ZMod 2] r : Fin n,
      ∑ c ∈ symmDiff (s.equivFin.symm i : Finset (Fin n)) {r}, coordForm (ZMod 2) c,
      fun i => ⟨_, rfl⟩, ?_⟩
    rw [← sum_coe_sort s]
    exact (Equiv.sum_comp s.equivFin.symm (fun S : s => ⨂ₜ[ZMod 2] r : Fin n,
      ∑ c ∈ symmDiff (S : Finset (Fin n)) {r}, coordForm (ZMod 2) c)).symm
  exact Nat.sInf_mem hne

theorem det_two_not_isRankOne : ¬ IsRankOne (detTensor (ZMod 2) 2) := by
  rintro ⟨l, hl⟩
  have key : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), X.det = l 0 (X 0) * l 1 (X 1) := fun X => by
    rw [← evalRows_detTensor, hl, evalRows_tprod, Fin.prod_univ_two]
  have h1 : l 0 ![1, 0] * l 1 ![0, 1] = 1 := (key !![1, 0; 0, 1]).symm.trans (by decide)
  have h2 : l 0 ![0, 1] * l 1 ![1, 0] = 1 := (key !![0, 1; 1, 0]).symm.trans (by decide)
  have h3 : l 0 ![1, 0] * l 1 ![1, 0] = 0 := (key !![1, 0; 1, 0]).symm.trans (by decide)
  generalize l 0 ![1, 0] = a at *
  generalize l 0 ![0, 1] = b at *
  generalize l 1 ![1, 0] = c at *
  generalize l 1 ![0, 1] = d at *
  revert a b c d
  decide

theorem tensorRank_det_one : tensorRank (detTensor (ZMod 2) 1) = 1 := by
  refine le_antisymm (tensorRank_det_le (F := ZMod 2) (n := 1)) ?_
  obtain ⟨t, -, h⟩ := exists_decomposition (n := 1)
  by_contra hlt
  have h0 : tensorRank (detTensor (ZMod 2) 1) = 0 := by omega
  have : IsEmpty (Fin (tensorRank (detTensor (ZMod 2) 1))) := by
    rw [h0]
    infer_instance
  rw [univ_eq_empty, sum_empty] at h
  exact detTensor_ne_zero h

theorem tensorRank_det_two : tensorRank (detTensor (ZMod 2) 2) = 2 := by
  refine le_antisymm (tensorRank_det_le (F := ZMod 2) (n := 2)) ?_
  obtain ⟨t, ht, h⟩ := exists_decomposition (n := 2)
  generalize tensorRank (detTensor (ZMod 2) 2) = R at *
  by_contra hlt
  have hR : R = 0 ∨ R = 1 := by omega
  rcases hR with rfl | rfl
  · rw [univ_eq_empty, sum_empty] at h
    exact detTensor_ne_zero h
  · rw [Fin.sum_univ_one] at h
    exact det_two_not_isRankOne (h ▸ ht 0)

/-- Theorem 3 for the determinant. -/
theorem tensorRank_det (hn : 1 ≤ n) : tensorRank (detTensor (ZMod 2) n) = 2 ^ n - n := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · exact tensorRank_det_one
    · exact tensorRank_det_two
  · refine le_antisymm tensorRank_det_le ?_
    obtain ⟨t, ht, h⟩ := exists_decomposition (n := n)
    exact lower_bound h3 _ t ht h

/-- Theorem 3 for the permanent. -/
theorem tensorRank_per (hn : 1 ≤ n) : tensorRank (perTensor (ZMod 2) n) = 2 ^ n - n := by
  rw [← detTensor_eq_perTensor]
  exact tensorRank_det hn

end Main

end Ragel2026DetRank



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Ragel2026DetRank in
theorem solution {n : ℕ} (hn : 1 ≤ n) (l : Fin n → Dual (ZMod 2) (Fin n → ZMod 2))
    (w : Fin n → Fin n → ZMod 2) (hw : ∀ r x, l r x = ∑ c, w r c * x c) :
    ∃ J : Finset (Fin n), J.Nonempty ∧ Set.InjOn w J ∧
      2 ^ n * ((glSupport (⨂ₜ[ZMod 2] r : Fin n, l r)).card : ℚ) /
          Fintype.card (GL (Fin n) (ZMod 2)) =
        ∑ S ∈ J.powerset, (-1) ^ (S.card + (rowsOn w S).rank) / D n (rowsOn w S).rank := by
  apply Ragel2026DetRank.support_reduced_arch <;> assumption
