-- Prove2me | solution 1 for CatalyticMatching.General.Supplement.rank_preserving_tuples_card
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:56:16.030803+00:00
-- url     : https://prove2.me/submissions/80be9987-aeaf-4164-847c-2e6cb9f2bcf0

import Definitions.hex_11.hex_3f.Def_CatalyticMatching_General_Supplement_MatrixSpace

open CatalyticMatching.General.Supplement

namespace P2M_73ead163

open Matrix MvPolynomial

theorem totalDegree_det_le {σ F : Type*} [CommRing F] {k : ℕ}
    (Q : Matrix (Fin k) (Fin k) (MvPolynomial σ F))
    (hQ : ∀ i j, (Q i j).totalDegree ≤ 1) : Q.det.totalDegree ≤ k := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun p _ => ?_
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (Q (p i) i).totalDegree ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hQ _ _
    _ = k := by simp

theorem td_C_mul {σ F : Type*} [CommSemiring F] {d : ℕ} (a : F) (f : MvPolynomial σ F)
    (hf : f.totalDegree ≤ d) : (C a * f).totalDegree ≤ d :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)

end P2M_73ead163

open P2M_73ead163 in
theorem solution {F : Type} [Field F] {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) F) (a : Fin m → F) (ℓ c : ℕ)
    (S : Finset F) (hS : S.card = n ^ c) (I : Finset (Fin m)) (hI : I.card = ℓ)
    (lam : I → F) (hlam : ∀ i, lam i ∈ S)
    (hinc : (pencil A a).rank < (pencil A (replaceCoords a I lam)).rank) :
    (rankPreservingTuples A a I S).card ≤ n ^ (c * ℓ - c + 1) := by
  classical
  -- ℓ ≥ 1
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · exfalso
      have hIe : I = ∅ := Finset.card_eq_zero.mp (hI.trans h)
      have : replaceCoords a I lam = a := by
        funext i
        simp [replaceCoords, hIe]
      rw [this] at hinc
      exact lt_irrefl _ hinc
    · exact h
  set r := (pencil A a).rank with hr
  set B₀ := pencil A (replaceCoords a I lam) with hB₀
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form B₀
  have hle : r + 1 ≤ B₀.rank := hinc
  let ρ : Fin (r+1) → Fin n := fun k => e.symm (Sum.inl (Fin.castLE hle k))
  let P : Matrix (Fin (r+1)) (Fin n) F := V.submatrix ρ id
  let Q : Matrix (Fin n) (Fin (r+1)) F := U.submatrix id ρ
  have hPQ : P * B₀ * Q = 1 := by
    have h1 : P * B₀ * Q = (V * B₀ * U).submatrix ρ ρ := by
      ext k l
      simp [P, Q, Matrix.mul_apply]
    rw [h1, hVU]
    ext k l
    simp [ρ, Matrix.one_apply, Fin.castLE_inj]
  have hzero : ∀ l' : I → F, (pencil A (replaceCoords a I l')).rank = r →
      (P * pencil A (replaceCoords a I l') * Q).det = 0 := by
    intro l' h
    by_contra hd
    have h1 := Matrix.rank_of_det_ne_zero hd
    have h2 : (P * pencil A (replaceCoords a I l') * Q).rank ≤
        (pencil A (replaceCoords a I l')).rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    simp only [Fintype.card_fin] at h1
    omega
  let eI : I ≃ Fin ℓ := Finset.equivFinOfCardEq hI
  let coef : Fin m → MvPolynomial (Fin ℓ) F :=
    fun i => if h : i ∈ I then MvPolynomial.X (eI ⟨i, h⟩) else MvPolynomial.C (a i)
  let CC : F →+* MvPolynomial (Fin ℓ) F := MvPolynomial.C
  let Bp : Matrix (Fin n) (Fin n) (MvPolynomial (Fin ℓ) F) :=
    ∑ i, coef i • Matrix.map (A i) CC
  let Mp : Matrix (Fin (r+1)) (Fin (r+1)) (MvPolynomial (Fin ℓ) F) :=
    Matrix.map P CC * Bp * Matrix.map Q CC
  let p := Mp.det
  have heval : ∀ x : Fin ℓ → F, MvPolynomial.eval x p =
      (P * pencil A (replaceCoords a I (fun j => x (eI j))) * Q).det := by
    intro x
    have hB : Matrix.map Bp (MvPolynomial.eval x) =
        pencil A (replaceCoords a I (fun j => x (eI j))) := by
      ext u v
      simp only [Bp, pencil, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, coef, CC, replaceCoords]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · simp
      · simp
    have hP : Matrix.map (Matrix.map P CC) (MvPolynomial.eval x) = P := by
      ext
      simp [CC]
    have hQ : Matrix.map (Matrix.map Q CC) (MvPolynomial.eval x) = Q := by
      ext
      simp [CC]
    show (MvPolynomial.eval x) Mp.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, hP, hB, hQ]
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := heval (fun j => lam (eI.symm j))
    simp only [Equiv.symm_apply_apply] at h1
    rw [← hB₀, hPQ, Matrix.det_one] at h1
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hdeg : p.totalDegree ≤ r + 1 := by
    apply totalDegree_det_le
    intro k l
    simp only [Mp, Matrix.mul_apply, Matrix.map_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro v _
    rw [mul_comm]
    apply td_C_mul
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u _
    apply td_C_mul
    simp only [Bp, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    rw [mul_comm]
    apply td_C_mul
    simp only [coef]
    split_ifs
    · rw [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_C]
      omega
  set Z := (Fintype.piFinset fun _ : Fin ℓ => S).filter (fun f => MvPolynomial.eval f p = 0)
    with hZ
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hp0 S
  have hcard : (rankPreservingTuples A a I S).card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun l' j => l' (eI.symm j))
    · intro l' hl'
      simp only [rankPreservingTuples, Finset.coe_filter, Set.mem_ofPred_eq,
        Fintype.mem_piFinset] at hl'
      simp only [hZ, Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset]
      refine ⟨fun j => hl'.1 _, ?_⟩
      rw [heval]
      simp only [Equiv.symm_apply_apply]
      exact hzero l' hl'.2
    · intro l₁ _ l₂ _ h
      funext j
      have := congrFun h (eI j)
      simpa using this
  have hZcard : Z.card ≤ p.totalDegree * S.card ^ (ℓ - 1) := by
    have hSpos : 0 < S.card := by
      obtain ⟨i, hi⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact Finset.card_pos.mpr ⟨_, hlam ⟨i, hi⟩⟩
    have h1 : (Z.card : ℚ≥0) * S.card ≤ p.totalDegree * S.card ^ ℓ := by
      have hs1 : (0 : ℚ≥0) < (S.card : ℚ≥0) ^ ℓ := by positivity
      have hs2 : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast hSpos
      rw [div_le_div_iff₀ hs1 hs2] at hSZ
      exact hSZ
    have h2 : Z.card * S.card ≤ p.totalDegree * S.card ^ ℓ := by exact_mod_cast h1
    have h3 : S.card ^ ℓ = S.card ^ (ℓ - 1) * S.card := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h3, ← mul_assoc] at h2
    exact Nat.le_of_mul_le_mul_right h2 hSpos
  have hrn : r + 1 ≤ n := hle.trans (Matrix.rank_le_width B₀)
  calc (rankPreservingTuples A a I S).card ≤ Z.card := hcard
    _ ≤ p.totalDegree * S.card ^ (ℓ - 1) := hZcard
    _ ≤ n * (n ^ c) ^ (ℓ - 1) := by
        rw [hS]
        exact Nat.mul_le_mul_right _ (hdeg.trans hrn)
    _ = n ^ (c * ℓ - c + 1) := by
        rw [← pow_mul, ← Nat.mul_sub_one, pow_succ, mul_comm]
