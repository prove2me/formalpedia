-- Prove2me | solution 1 for BorderDiffEq.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T14:21:48.903324+00:00
-- url     : https://prove2.me/submissions/2fb6ddbc-8a43-4975-8168-c28312b2bf0d

import Mathlib

open scoped BigOperators

noncomputable section

namespace V21W

/-- Binary form: for linear forms `L M` over a `K`-algebra and `e + k = d`,
`L^e * M^k` is a `K`-linear combination of the `d`-th powers `(L + t M)^d`. -/
lemma binary {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (φ : K →+* R) (L M : R) {e k d : ℕ} (h : e + k = d) :
    ∃ c : Fin (d + 1) → K,
      L ^ e * M ^ k =
        ∑ i : Fin (d + 1), φ (c i) * (L + φ ((i : ℕ) : K) * M) ^ d := by
  classical
  have hde : d - e = k := by omega
  have ht_inj : Function.Injective (fun i : Fin (d + 1) => ((i : ℕ) : K)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hdet : (Matrix.vandermonde (fun i : Fin (d + 1) => ((i : ℕ) : K))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr ht_inj
  have hunit :
      IsUnit (Matrix.transpose (Matrix.vandermonde (fun i : Fin (d + 1) => ((i : ℕ) : K)))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hsurj : Function.Surjective
      ((Matrix.transpose (Matrix.vandermonde (fun i : Fin (d + 1) => ((i : ℕ) : K)))).mulVec) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  obtain ⟨c, hc⟩ := hsurj
    (fun kk : Fin (d + 1) => if (kk : ℕ) = d - e then ((Nat.choose d e : K))⁻¹ else 0)
  have hvand : ∀ j : ℕ, j ≤ d →
      ∑ i : Fin (d + 1), c i * ((i : ℕ) : K) ^ j =
        if j = k then ((Nat.choose d e : K))⁻¹ else 0 := by
    intro j hj
    have hk : (∑ i : Fin (d + 1), ((i : ℕ) : K) ^ j * c i) =
        if j = k then ((Nat.choose d e : K))⁻¹ else 0 := by
      have hh := congrFun hc ⟨j, Nat.lt_succ_of_le hj⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] at hh
      simpa [hde] using hh
    rw [← hk]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨c, ?_⟩
  have key : (∑ i : Fin (d + 1), φ (c i) * (L + φ ((i : ℕ) : K) * M) ^ d)
      = ∑ j : Fin (d + 1), L ^ (j : ℕ) * M ^ (d - (j : ℕ)) *
          φ (Nat.choose d (j : ℕ) : K) *
          φ (if d - (j : ℕ) = k then ((Nat.choose d e : K))⁻¹ else 0) := by
    calc ∑ i : Fin (d + 1), φ (c i) * (L + φ ((i : ℕ) : K) * M) ^ d
        = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            φ (c i) * (L ^ (j : ℕ) * (φ ((i : ℕ) : K) * M) ^ (d - (j : ℕ)) *
              (Nat.choose d (j : ℕ) : R)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [add_pow, Finset.sum_range, Finset.mul_sum]
      _ = ∑ j : Fin (d + 1), ∑ i : Fin (d + 1),
            φ (c i) * (L ^ (j : ℕ) * (φ ((i : ℕ) : K) * M) ^ (d - (j : ℕ)) *
              (Nat.choose d (j : ℕ) : R)) := by
          rw [Finset.sum_comm]
      _ = ∑ j : Fin (d + 1), L ^ (j : ℕ) * M ^ (d - (j : ℕ)) *
          φ (Nat.choose d (j : ℕ) : K) *
          φ (if d - (j : ℕ) = k then ((Nat.choose d e : K))⁻¹ else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hji : ∀ i : Fin (d + 1),
              φ (c i) * (L ^ (j : ℕ) * (φ ((i : ℕ) : K) * M) ^ (d - (j : ℕ)) *
                (Nat.choose d (j : ℕ) : R))
                = (L ^ (j : ℕ) * M ^ (d - (j : ℕ))) *
                    φ ((Nat.choose d (j : ℕ) : K) * (c i * ((i : ℕ) : K) ^ (d - (j : ℕ)))) := by
            intro i
            rw [mul_pow, map_mul, map_mul, map_pow]
            rw [(map_natCast φ (Nat.choose d (j : ℕ))).symm]
            ring
          simp only [hji]
          rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum]
          rw [hvand (d - (j : ℕ)) (Nat.sub_le d (j : ℕ))]
          rw [map_mul]
          ring
  rw [key]
  have hfin : (∑ j : Fin (d + 1), L ^ (j : ℕ) * M ^ (d - (j : ℕ)) *
      φ (Nat.choose d (j : ℕ) : K) *
      φ (if d - (j : ℕ) = k then ((Nat.choose d e : K))⁻¹ else 0)) = L ^ e * M ^ k := by
    rw [Finset.sum_eq_single (⟨e, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1))]
    · simp only [hde, if_true]
      have hch : ((Nat.choose d e : K)) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
      have hφ : φ ((Nat.choose d e : K)) * φ (((Nat.choose d e : K))⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hch, map_one]
      calc L ^ e * M ^ k * φ ((Nat.choose d e : K)) * φ (((Nat.choose d e : K))⁻¹)
          = (L ^ e * M ^ k) *
              (φ ((Nat.choose d e : K)) * φ (((Nat.choose d e : K))⁻¹)) := by ring
        _ = (L ^ e * M ^ k) * 1 := by rw [hφ]
        _ = L ^ e * M ^ k := by ring
    · intro b _ hb
      have hbval : (b : ℕ) ≠ e := by
        intro hh
        exact hb (Fin.ext hh)
      have hjk : d - (b : ℕ) ≠ k := by
        intro hh
        have : (b : ℕ) = e := by omega
        exact hbval this
      simp [hjk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hfin.symm

/-- Padding: a decomposition with `N` terms extends to one with `M` terms when `N ≤ M`,
preserving a pointwise property of the bases. -/
lemma pad {K R : Type*} [Field K] [CommRing R] (φ : K →+* R) {d N M : ℕ} (hNM : N ≤ M)
    (α : Fin N → K) (L : Fin N → R) (P : R → Prop) (hP0 : P 0) (hPL : ∀ i, P (L i)) :
    ∃ α' : Fin M → K, ∃ L' : Fin M → R,
      (∀ i, P (L' i)) ∧
      (∑ i : Fin M, φ (α' i) * (L' i) ^ d) = ∑ i : Fin N, φ (α i) * (L i) ^ d := by
  classical
  set g : Fin M → R := fun i =>
    φ (if h : (i : ℕ) < N then α ⟨i, h⟩ else 0)
      * ((if h : (i : ℕ) < N then L ⟨i, h⟩ else 0)) ^ d with hg
  refine ⟨fun i => if h : (i : ℕ) < N then α ⟨i, h⟩ else 0,
    fun i => if h : (i : ℕ) < N then L ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact hPL _
    · exact hP0
  · change (∑ i : Fin M, g i) = _
    have hzero : ∀ x ∈ (Finset.univ : Finset (Fin M)),
        x ∉ Finset.univ.image (Fin.castLE hNM) → g x = 0 := by
      intro x _ hx
      have hxN : ¬ (x : ℕ) < N := by
        intro hlt
        exact hx (Finset.mem_image.mpr ⟨⟨x, hlt⟩, Finset.mem_univ _, by simp⟩)
      simp [hg, dif_neg hxN]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
    rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hNM hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hlt : ((Fin.castLE hNM i : Fin M) : ℕ) < N := by simp
    simp only [hg, dif_pos hlt]
    congr 2

/-- Arithmetic: `(d-1)^m * (d+1) ≤ d^(m+1)` for `d ≥ 2`, `m ≥ 1`. -/
lemma pad_arith (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) : (d - 1) ^ m * (d + 1) ≤ d ^ (m + 1) := by
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have he : 1 ≤ e := by omega
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    calc e ^ k * e * (e + 1 + 1)
        = e ^ k * (e * (e + 2)) := by ring
      _ ≤ (e + 1) ^ k * ((e + 1) * (e + 1)) := by
          refine Nat.mul_le_mul ?_ ?_
          · exact Nat.pow_le_pow_left (by omega) k
          · nlinarith
      _ = (e + 1) ^ (k + 1 + 1) := by ring

/-- Reindex a double `Fin` sum as a sum over `Fin (N * D)`. -/
lemma sum_fin_mul {M : Type*} [AddCommMonoid M] {N D : ℕ} (f : Fin N → Fin D → M) :
    (∑ i : Fin N, ∑ j : Fin D, f i j) =
      ∑ k : Fin (N * D), f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  have h1 : (∑ p : Fin N × Fin D, f p.1 p.2) = ∑ i : Fin N, ∑ j : Fin D, f i j :=
    Fintype.sum_prod_type (f := fun p : Fin N × Fin D => f p.1 p.2)
  have h2 : (∑ p : Fin N × Fin D, f p.1 p.2) =
      ∑ k : Fin (N * D), f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
    Fintype.sum_equiv (finProdFinEquiv (m := N) (n := D))
      (fun p : Fin N × Fin D => f p.1 p.2)
      (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (fun x => by simp)
  exact h1.symm.trans h2

end V21W

open V21W

theorem solution (K : Type) [Field K] [CharZero K] (σ : Type) (m : ℕ) (ℓ : Fin m → MvPolynomial σ K)
    (hℓ : ∀ j, (ℓ j).IsHomogeneous 1) (dexp : Fin m → ℕ) (hd : m = 0 ∨ 1 ≤ ∑ j, dexp j) :
    ∃ (α : Fin ((∑ j, dexp j) ^ m) → K) (L : Fin ((∑ j, dexp j) ^ m) → MvPolynomial σ K),
      (∀ i, (L i).IsHomogeneous 1) ∧
      ∏ j, ℓ j ^ dexp j = ∑ i, MvPolynomial.C (α i) * L i ^ (∑ j, dexp j) := by
  classical
  have main : ∀ (m : ℕ) (ℓ : Fin m → MvPolynomial σ K) (dexp : Fin m → ℕ),
      (∀ j, (ℓ j).IsHomogeneous 1) → 1 ≤ ∑ j, dexp j →
      ∃ (N : ℕ) (_ : N ≤ (∑ j, dexp j) ^ m) (α : Fin N → K) (L : Fin N → MvPolynomial σ K),
        (∀ i, (L i).IsHomogeneous 1) ∧
          ∏ j, ℓ j ^ dexp j =
            ∑ i : Fin N, MvPolynomial.C (α i) * (L i) ^ (∑ j, dexp j) := by
    intro mm
    induction mm with
    | zero =>
      intro ℓ dexp hℓ hd
      have h0 : (∑ j : Fin 0, dexp j) = 0 := by simp
      omega
    | succ m ih =>
      intro ℓ dexp hℓ hd
      have hsplit :
          (∑ j : Fin (m + 1), dexp j) = dexp 0 + ∑ j : Fin m, dexp (Fin.succ j) := by
        rw [Fin.sum_univ_succ]
      rcases Nat.eq_zero_or_pos (∑ j : Fin m, dexp (Fin.succ j)) with hdt0 | hdtpos
      · have htail : ∀ j : Fin m, dexp (Fin.succ j) = 0 := by
          intro j
          have hle : dexp (Fin.succ j) ≤ ∑ i : Fin m, dexp (Fin.succ i) :=
            Finset.single_le_sum (f := fun i : Fin m => dexp (Fin.succ i))
              (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hprod : ∏ j : Fin (m + 1), ℓ j ^ dexp j = ℓ 0 ^ dexp 0 := by
          rw [Fin.prod_univ_succ]
          simp [htail]
        have hd_eq : (∑ j : Fin (m + 1), dexp j) = dexp 0 := by
          rw [hsplit, hdt0, Nat.add_zero]
        have hpos : 1 ≤ dexp 0 := hd_eq ▸ hd
        refine ⟨1, ?_, fun _ => (1 : K), fun _ => ℓ 0, ?_, ?_⟩
        · rw [hd_eq]
          exact Nat.one_le_pow (m + 1) (dexp 0) (by omega)
        · intro i
          exact hℓ 0
        · rw [hprod, hd_eq]
          simp
      · rcases Nat.eq_zero_or_pos (dexp 0) with hd0 | hd0pos
        · have hd_eq :
              (∑ j : Fin (m + 1), dexp j) = ∑ j : Fin m, dexp (Fin.succ j) := by
            rw [hsplit, hd0, Nat.zero_add]
          have hprod : ∏ j : Fin (m + 1), ℓ j ^ dexp j =
              ∏ j : Fin m, ℓ (Fin.succ j) ^ dexp (Fin.succ j) := by
            rw [Fin.prod_univ_succ, hd0, pow_zero, one_mul]
          obtain ⟨N, hN, α, L, hhom, heq⟩ :=
            ih (fun j => ℓ (Fin.succ j)) (fun j => dexp (Fin.succ j))
              (fun j => hℓ (Fin.succ j)) (by omega)
          refine ⟨N, ?_, α, L, hhom, ?_⟩
          · rw [hd_eq]
            exact le_trans hN (Nat.pow_le_pow_right hdtpos (by omega))
          · rw [hprod, hd_eq]
            exact heq
        · obtain ⟨N', hN', α, L, hhom, heq⟩ :=
            ih (fun j => ℓ (Fin.succ j)) (fun j => dexp (Fin.succ j))
              (fun j => hℓ (Fin.succ j)) (by omega)
          choose cf hcf using fun i : Fin N' =>
            binary (K := K) (R := MvPolynomial σ K) (φ := MvPolynomial.C) (L := L i) (M := ℓ 0)
              (e := ∑ j : Fin m, dexp (Fin.succ j)) (k := dexp 0)
              (d := ∑ j : Fin (m + 1), dexp j) (by omega)
          set F : Fin N' → Fin ((∑ j : Fin (m + 1), dexp j) + 1) → MvPolynomial σ K :=
            fun i j => MvPolynomial.C (α i * cf i j) *
              (L i + MvPolynomial.C (((j : ℕ) : K)) * ℓ 0) ^ (∑ j : Fin (m + 1), dexp j) with hF
          have hstep :
              ℓ 0 ^ dexp 0 *
                  (∑ i : Fin N',
                    MvPolynomial.C (α i) * (L i) ^ (∑ j : Fin m, dexp (Fin.succ j)))
                = ∑ i : Fin N', ∑ j : Fin ((∑ j : Fin (m + 1), dexp j) + 1), F i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [show ℓ 0 ^ dexp 0 *
                  (MvPolynomial.C (α i) * (L i) ^ (∑ j : Fin m, dexp (Fin.succ j)))
                = MvPolynomial.C (α i) *
                    ((L i) ^ (∑ j : Fin m, dexp (Fin.succ j)) * ℓ 0 ^ dexp 0) from by ring]
            rw [hcf i, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← mul_assoc, ← map_mul]
          have hm1 : 1 ≤ m := by
            cases m with
            | zero => simp at hdtpos
            | succ k => omega
          have hD2 : 2 ≤ ∑ j : Fin (m + 1), dexp j := by rw [hsplit]; omega
          have hDle : (∑ j : Fin m, dexp (Fin.succ j)) ≤ (∑ j : Fin (m + 1), dexp j) - 1 := by
            rw [hsplit]; omega
          have hcount : N' * ((∑ j : Fin (m + 1), dexp j) + 1) ≤
              (∑ j : Fin (m + 1), dexp j) ^ (m + 1) := by
            calc N' * ((∑ j : Fin (m + 1), dexp j) + 1)
                ≤ (∑ j : Fin m, dexp (Fin.succ j)) ^ m *
                    ((∑ j : Fin (m + 1), dexp j) + 1) :=
                  Nat.mul_le_mul_right _ hN'
              _ ≤ ((∑ j : Fin (m + 1), dexp j) - 1) ^ m *
                    ((∑ j : Fin (m + 1), dexp j) + 1) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hDle m)
              _ ≤ (∑ j : Fin (m + 1), dexp j) ^ (m + 1) := pad_arith _ m hD2 hm1
          have hL2hom : ∀ k : Fin (N' * ((∑ j : Fin (m + 1), dexp j) + 1)),
              (L (finProdFinEquiv.symm k).1 +
                  MvPolynomial.C ((((finProdFinEquiv.symm k).2 : ℕ) : K)) * ℓ 0).IsHomogeneous 1 := by
            intro k
            exact MvPolynomial.IsHomogeneous.add (hhom (finProdFinEquiv.symm k).1)
              (MvPolynomial.IsHomogeneous.C_mul (hℓ 0) _)
          obtain ⟨α', L', hhom', hpad⟩ :=
            pad (K := K) (R := MvPolynomial σ K) (φ := MvPolynomial.C)
              (d := ∑ j : Fin (m + 1), dexp j)
              (N := N' * ((∑ j : Fin (m + 1), dexp j) + 1))
              (M := (∑ j : Fin (m + 1), dexp j) ^ (m + 1))
              hcount
              (fun k => α (finProdFinEquiv.symm k).1 * cf (finProdFinEquiv.symm k).1
                (finProdFinEquiv.symm k).2)
              (fun k => L (finProdFinEquiv.symm k).1 +
                MvPolynomial.C ((((finProdFinEquiv.symm k).2 : ℕ) : K)) * ℓ 0)
              (fun x => x.IsHomogeneous 1) (MvPolynomial.isHomogeneous_zero σ K 1) hL2hom
          refine ⟨(∑ j : Fin (m + 1), dexp j) ^ (m + 1), le_refl _, α', L', hhom', ?_⟩
          rw [Fin.prod_univ_succ]
          rw [heq]
          rw [hstep]
          rw [sum_fin_mul (f := F)]
          exact hpad.symm
  rcases hd with rfl | hd
  · have hsum0 : (∑ j : Fin 0, dexp j) = 0 := by simp
    rw [hsum0, pow_zero]
    refine ⟨fun _ => (1 : K), fun _ => (0 : MvPolynomial σ K), ?_, ?_⟩
    · intro i
      exact MvPolynomial.isHomogeneous_zero σ K 1
    · simp
  · obtain ⟨N, hN, α, L, hhom, heq⟩ := main m ℓ dexp hℓ hd
    obtain ⟨α', L', hhom', hpad⟩ :=
      pad (K := K) (R := MvPolynomial σ K) (φ := MvPolynomial.C)
        (d := ∑ j, dexp j) (N := N) (M := (∑ j, dexp j) ^ m) hN α L
        (fun x => x.IsHomogeneous 1) (MvPolynomial.isHomogeneous_zero σ K 1) hhom
    exact ⟨α', L', hhom', heq.trans hpad.symm⟩
