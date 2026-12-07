-- Prove2me | solution 1 for CityMoE.bb84_overlap
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:30:45.599004+00:00
-- url     : https://prove2.me/submissions/4812d2bf-5417-48ba-bc20-b1c4bc5c8b52

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

namespace MoEAux

/-! ### Vectors -/

section Vec

variable {ι : Type*} [Fintype ι]

/-- real part of the inner product -/
def rip (x y : ι → ℂ) : ℝ := (star x ⬝ᵥ y).re

/-- Euclidean norm -/
noncomputable def nrm (x : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖

lemma rip_eq (x y : ι → ℂ) :
    rip x y = RCLike.re (inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma rip_self (x : ι → ℂ) : rip x x = nrm x ^ 2 := by
  rw [rip_eq, inner_self_eq_norm_sq]; rfl

lemma rip_le (x y : ι → ℂ) : rip x y ≤ nrm x * nrm y := by
  rw [rip_eq]; exact re_inner_le_norm _ _

lemma nrm_nonneg (x : ι → ℂ) : 0 ≤ nrm x := norm_nonneg _

lemma dot_adj (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

lemma psd_of_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  have hs : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    calc star (star x ⬝ᵥ (M *ᵥ x)) = star (M *ᵥ x) ⬝ᵥ x := by
          rw [Matrix.star_dotProduct, star_star]
      _ = star (Mᴴ *ᵥ x) ⬝ᵥ x := by rw [hM.eq]
      _ = _ := (dot_adj M x x).symm
  rw [Complex.nonneg_iff]
  refine ⟨h x, ?_⟩
  have := (Complex.conj_eq_iff_im).mp hs
  exact this.symm

lemma re_of_psd {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1

lemma rip_sum_left {I : Type*} (s : Finset I) (f : I → ι → ℂ) (y : ι → ℂ) :
    rip (∑ i ∈ s, f i) y = ∑ i ∈ s, rip (f i) y := by
  unfold rip
  rw [star_sum, sum_dotProduct, Complex.re_sum]

lemma rip_sum_right {I : Type*} (s : Finset I) (f : I → ι → ℂ) (y : ι → ℂ) :
    rip y (∑ i ∈ s, f i) = ∑ i ∈ s, rip y (f i) := by
  unfold rip
  rw [dotProduct_sum, Complex.re_sum]

end Vec

/-! ### Overlap lemma -/

theorem overlap_lemma' {ι I Kk : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype Kk]
    (P : I → Matrix ι ι ℂ) (hP : ∀ i, IsProjector (P i))
    (π : Kk → Equiv.Perm I) (hπ : ∀ i, Function.Bijective (fun k => π k i))
    (c : Kk → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hov : ∀ k i, (((c k ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (P i * P (π k i))ᴴ * (P i * P (π k i))).PosSemidef) :
    (((∑ k, c k : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ∑ i, P i).PosSemidef := by
  have hherm : ∀ i, (P i)ᴴ = P i := fun i => (hP i).1.eq
  refine psd_of_re ?_ fun x => ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, hherm]
  set u : I → ι → ℂ := fun i => P i *ᵥ x with hu
  -- pairwise bound
  have hpair : ∀ k i, rip (u i) (u (π k i)) ≤ c k * ((nrm (u i) ^ 2 + nrm (u (π k i)) ^ 2) / 2) := by
    intro k i
    set j := π k i
    have h1 : rip (u i) (u j) = rip (u i) ((P i * P j) *ᵥ u j) := by
      unfold rip
      congr 1
      symm
      calc star (u i) ⬝ᵥ (P i * P j) *ᵥ u j = star (u i) ⬝ᵥ P i *ᵥ (P j *ᵥ x) := by
            simp only [hu, Matrix.mulVec_mulVec, Matrix.mul_assoc, (hP j).2]
        _ = star (P i *ᵥ u i) ⬝ᵥ P j *ᵥ x := by rw [dot_adj, hherm]
        _ = _ := by simp only [hu, Matrix.mulVec_mulVec, (hP i).2]
    have h2 : nrm ((P i * P j) *ᵥ u j) ≤ c k * nrm (u j) := by
      have h := re_of_psd (hov k i) (u j)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, ← Matrix.mulVec_mulVec, dot_adj ((P i * P j)ᴴ),
        Matrix.conjTranspose_conjTranspose,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
      change 0 ≤ c k ^ 2 * rip (u j) (u j) - rip ((P i * P j) *ᵥ u j) ((P i * P j) *ᵥ u j) at h
      rw [rip_self, rip_self] at h
      refine (sq_le_sq₀ (nrm_nonneg _) (mul_nonneg (hc k) (nrm_nonneg _))).mp ?_
      nlinarith
    have h3 := rip_le (u i) ((P i * P j) *ᵥ u j)
    have h4 : nrm (u i) * nrm ((P i * P j) *ᵥ u j) ≤ nrm (u i) * (c k * nrm (u j)) :=
      mul_le_mul_of_nonneg_left h2 (nrm_nonneg _)
    nlinarith [sq_nonneg (nrm (u i) - nrm (u j)), hc k]
  set a : ℝ := ∑ i, nrm (u i) ^ 2 with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC0 : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc k
  have hS : (∑ i, P i) *ᵥ x = ∑ i, u i := by rw [Matrix.sum_mulVec]
  have h5 : rip x ((∑ i, P i) *ᵥ x) = a := by
    rw [hS, rip_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← rip_self]
    unfold rip
    congr 1
    calc star x ⬝ᵥ u i = star x ⬝ᵥ P i *ᵥ (P i *ᵥ x) := by
          simp only [hu, Matrix.mulVec_mulVec, (hP i).2]
      _ = _ := by rw [dot_adj, hherm]
  have h6 : nrm ((∑ i, P i) *ᵥ x) ^ 2 ≤ (∑ k, c k) * a := by
    rw [← rip_self, hS, rip_sum_left]
    calc ∑ i, rip (u i) (∑ j, u j) = ∑ i, ∑ k, rip (u i) (u (π k i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [rip_sum_right]
          exact ((Equiv.ofBijective _ (hπ i)).sum_comp (fun j => rip (u i) (u j))).symm
      _ = ∑ k, ∑ i, rip (u i) (u (π k i)) := Finset.sum_comm
      _ ≤ ∑ k, c k * a := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ∑ i, rip (u i) (u (π k i))
              ≤ ∑ i, c k * ((nrm (u i) ^ 2 + nrm (u (π k i)) ^ 2) / 2) :=
                Finset.sum_le_sum fun i _ => hpair k i
            _ = c k * a := by
                rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
                  Equiv.sum_comp (π k) (fun i => nrm (u i) ^ 2)]
                ring
      _ = (∑ k, c k) * a := by rw [Finset.sum_mul]
  have h7 := rip_le x ((∑ i, P i) *ᵥ x)
  rw [h5] at h7
  have h8 : a ≤ (∑ k, c k) * nrm x ^ 2 := by
    rcases ha0.lt_or_eq with hpos | h0
    · have : a * a ≤ ((∑ k, c k) * nrm x ^ 2) * a := by
        calc a * a ≤ (nrm x * nrm ((∑ i, P i) *ᵥ x)) * (nrm x * nrm ((∑ i, P i) *ᵥ x)) :=
              mul_self_le_mul_self ha0 h7
          _ = nrm x ^ 2 * nrm ((∑ i, P i) *ᵥ x) ^ 2 := by ring
          _ ≤ nrm x ^ 2 * ((∑ k, c k) * a) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hpos
    · rw [← h0]; exact mul_nonneg hC0 (sq_nonneg _)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  change 0 ≤ (∑ k, c k) * rip x x - rip x ((∑ i, P i) *ᵥ x)
  rw [h5, rip_self]
  linarith

/-! ### Positive semidefinite matrices, projectors, PVMs -/

section PSD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma psd_decomp {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∃ X : Matrix ι ι ℂ, A = Xᴴ * X := by
  open scoped MatrixOrder in
  have h0 : (0 : Matrix ι ι ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  refine ⟨CFC.sqrt A, ?_⟩
  have h1 : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1.eq
  rw [h1, CFC.sqrt_mul_sqrt_self A h0]

lemma proj_psd {P : Matrix ι ι ℂ} (hP : IsProjector P) : P.PosSemidef := by
  have : P = Pᴴ * P := by rw [hP.1.eq, hP.2]
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self P

lemma proj_compl {P : Matrix ι ι ℂ} (hP : IsProjector P) : IsProjector (1 - P) := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, hP.1.eq]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.2]
    simp

lemma sandwich_eq (P Q : Matrix ι ι ℂ) (hP : IsProjector P) (hQ : IsProjector Q) :
    Q * P * Q = (P * Q)ᴴ * (P * Q) := by
  rw [Matrix.conjTranspose_mul, hP.1.eq, hQ.1.eq, Matrix.mul_assoc Q P (P * Q),
    ← Matrix.mul_assoc P P Q, hP.2, Matrix.mul_assoc]

lemma sandwich_psd (P Q : Matrix ι ι ℂ) (hP : IsProjector P) (hQ : IsProjector Q) :
    (Q * P * Q).PosSemidef := by
  rw [sandwich_eq P Q hP hQ]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma pvm_orth {O : Type*} [Fintype O] [DecidableEq O] {M : O → Matrix ι ι ℂ} (hM : IsPVM M)
    {x y : O} (hxy : x ≠ y) : M x * M y = 0 := by
  have hsum : ∑ z, M y * M z * M y = M y := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hM.2, Matrix.mul_one, (hM.1 y).2]
  have h2 : ∑ z ∈ Finset.univ.erase y, M y * M z * M y = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun z => M y * M z * M y) (Finset.mem_univ y)
    rw [hsum] at this
    simp only [(hM.1 y).2] at this
    exact add_eq_left.mp this
  have h3 : ∑ z ∈ Finset.univ.erase y, (M y * M z * M y).trace = 0 := by
    rw [← Matrix.trace_sum, h2, Matrix.trace_zero]
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    (sandwich_psd (M z) (M y) (hM.1 z) (hM.1 y)).trace_nonneg).mp h3 x
    (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)
  rw [sandwich_eq _ _ (hM.1 x) (hM.1 y)] at h4
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h4

end PSD

/-! ### Triple tensor products -/

section Tensor

/-- rectangular triple tensor product -/
def t3 {X X' B B' C C' : Type*} (L : Matrix X X' ℂ) (M : Matrix B B' ℂ) (N : Matrix C C' ℂ) :
    Matrix (X × B × C) (X' × B' × C') ℂ :=
  fun p q => L p.1 q.1 * M p.2.1 q.2.1 * N p.2.2 q.2.2

variable {X X' X'' B B' B'' C C' C'' : Type*}

lemma tens3_eq (L : Matrix X X ℂ) (M : Matrix B B ℂ) (N : Matrix C C ℂ) :
    tens3 L M N = t3 L M N := rfl

lemma t3_mul [Fintype X'] [Fintype B'] [Fintype C']
    (L : Matrix X X' ℂ) (M : Matrix B B' ℂ) (N : Matrix C C' ℂ)
    (L' : Matrix X' X'' ℂ) (M' : Matrix B' B'' ℂ) (N' : Matrix C' C'' ℂ) :
    t3 L M N * t3 L' M' N' = t3 (L * L') (M * M') (N * N') := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.mul_apply, t3, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma t3_conjTranspose (L : Matrix X X' ℂ) (M : Matrix B B' ℂ) (N : Matrix C C' ℂ) :
    (t3 L M N)ᴴ = t3 Lᴴ Mᴴ Nᴴ := by
  ext p q
  simp [t3, Matrix.conjTranspose_apply]

lemma t3_one [DecidableEq X] [DecidableEq B] [DecidableEq C] :
    t3 (1 : Matrix X X ℂ) (1 : Matrix B B ℂ) (1 : Matrix C C ℂ) = 1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [t3, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma t3_zero_left (M : Matrix B B' ℂ) (N : Matrix C C' ℂ) :
    t3 (0 : Matrix X X' ℂ) M N = 0 := by
  ext p q; simp [t3]

lemma t3_zero_right (L : Matrix X X' ℂ) (M : Matrix B B' ℂ) :
    t3 L M (0 : Matrix C C' ℂ) = 0 := by
  ext p q; simp [t3]

lemma t3_smul_left (z : ℂ) (L : Matrix X X' ℂ) (M : Matrix B B' ℂ) (N : Matrix C C' ℂ) :
    t3 (z • L) M N = z • t3 L M N := by
  ext p q; simp [t3, mul_assoc]

lemma t3_sub_right (L : Matrix X X' ℂ) (M : Matrix B B' ℂ) (N N' : Matrix C C' ℂ) :
    t3 L M (N - N') = t3 L M N - t3 L M N' := by
  ext p q; simp [t3, mul_sub]

lemma t3_sum_left {I : Type*} (s : Finset I) (L : I → Matrix X X' ℂ) (M : Matrix B B' ℂ)
    (N : Matrix C C' ℂ) : t3 (∑ i ∈ s, L i) M N = ∑ i ∈ s, t3 (L i) M N := by
  ext p q; simp [t3, Matrix.sum_apply, Finset.sum_mul]

lemma t3_sum_mid {I : Type*} (s : Finset I) (L : Matrix X X' ℂ) (M : I → Matrix B B' ℂ)
    (N : Matrix C C' ℂ) : t3 L (∑ i ∈ s, M i) N = ∑ i ∈ s, t3 L (M i) N := by
  ext p q; simp [t3, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]

lemma t3_sum_right {I : Type*} (s : Finset I) (L : Matrix X X' ℂ) (M : Matrix B B' ℂ)
    (N : I → Matrix C C' ℂ) : t3 L M (∑ i ∈ s, N i) = ∑ i ∈ s, t3 L M (N i) := by
  ext p q; simp [t3, Matrix.sum_apply, Finset.mul_sum]

lemma t3_psd [Fintype X] [Fintype B] [Fintype C] [DecidableEq X] [DecidableEq B] [DecidableEq C]
    {L : Matrix X X ℂ} {M : Matrix B B ℂ} {N : Matrix C C ℂ}
    (hL : L.PosSemidef) (hM : M.PosSemidef) (hN : N.PosSemidef) : (t3 L M N).PosSemidef := by
  obtain ⟨L0, rfl⟩ := psd_decomp hL
  obtain ⟨M0, rfl⟩ := psd_decomp hM
  obtain ⟨N0, rfl⟩ := psd_decomp hN
  rw [← t3_mul, ← t3_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end Tensor

/-! ### BB84 states -/

section BB84

/-- single-qubit overlap -/
noncomputable def g1 (t a t' b : Bool) : ℂ := ∑ c, star (bb84Amp t a c) * bb84Amp t' b c

lemma sqrt2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_mul
  rw [h] at this
  norm_num at this

lemma g1_same (t a b : Bool) : g1 t a t b = if a = b then 1 else 0 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact sqrt2_mul
  have h0 := sqrt2_ne
  cases t <;> cases a <;> cases b <;> simp [g1, bb84Amp] <;> field_simp <;>
    (first | linear_combination (-1 : ℂ) * h | ring)

lemma g1_normSq (t a t' b : Bool) :
    Complex.normSq (g1 t a t' b) ≤ if t ≠ t' then 1 / 2 else 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  by_cases htt : t = t'
  · subst htt
    rw [g1_same, if_neg (not_not.mpr rfl)]
    split_ifs <;> simp
  · cases t <;> cases t' <;> simp at htt <;> cases a <;> cases b <;>
      simp [g1, bb84Amp, Complex.normSq_apply] <;> field_simp <;> nlinarith

variable {n : ℕ}

/-- inner product of BB84 states -/
noncomputable def bip (θ x θ' y : Reg n) : ℂ := star (bb84 θ x) ⬝ᵥ bb84 θ' y

lemma bip_eq (θ x θ' y : Reg n) : bip θ x θ' y = ∏ i, g1 (θ i) (x i) (θ' i) (y i) := by
  unfold bip g1 dotProduct bb84
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]

lemma bip_same (θ x y : Reg n) : bip θ x θ y = if x = y then 1 else 0 := by
  rw [bip_eq]
  simp_rw [g1_same]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma hd_prod (θ θ' : Reg n) :
    ∏ i, (if θ i ≠ θ' i then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ hammingDist θ θ' := by
  rw [Finset.prod_ite]
  simp [hammingDist]

lemma bip_normSq (θ x θ' y : Reg n) :
    Complex.normSq (bip θ x θ' y) ≤ (1 / 2 : ℝ) ^ hammingDist θ θ' := by
  rw [bip_eq, map_prod, ← hd_prod]
  exact Finset.prod_le_prod (fun i _ => Complex.normSq_nonneg _) fun i _ => g1_normSq _ _ _ _

lemma A_eq (θ x : Reg n) : A θ x = Matrix.vecMulVec (bb84 θ x) (star (bb84 θ x)) := by
  ext y y'; rfl

lemma A_herm (θ x : Reg n) : (A θ x)ᴴ = A θ x := by
  ext y y'
  simp [A, Matrix.conjTranspose_apply, mul_comm]

lemma A_psd (θ x : Reg n) : (A θ x).PosSemidef := by
  rw [A_eq]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma A_mul (θ x θ' y : Reg n) :
    A θ x * A θ' y = bip θ x θ' y • Matrix.vecMulVec (bb84 θ x) (star (bb84 θ' y)) := by
  rw [A_eq, A_eq, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  rfl

lemma A_orth (θ x y : Reg n) : A θ x * A θ y = if x = y then A θ x else 0 := by
  rw [A_mul, bip_same]
  split_ifs with h
  · subst h; rw [one_smul, A_eq]
  · rw [zero_smul]

lemma A_sandwich (θ x θ' y : Reg n) :
    A θ' y * A θ x * A θ' y = ((Complex.normSq (bip θ' y θ x) : ℝ) : ℂ) • A θ' y := by
  rw [A_mul, Matrix.smul_mul, A_eq θ' y, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul]
  congr 1
  have : star (bb84 θ x) ⬝ᵥ bb84 θ' y = star (bip θ' y θ x) := by
    unfold bip
    rw [Matrix.star_dotProduct]
  rw [this, Complex.star_def, Complex.mul_conj]

end BB84

/-! ### Winning operators -/

section Win

variable {n : ℕ} {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

lemma winOp_eq (θ : Reg n) (PB : Reg n → Matrix B B ℂ) (PC : Reg n → Matrix C C ℂ) :
    winOp θ PB PC = ∑ x, t3 (A θ x) (PB x) (PC x) := rfl

lemma winOp_proj (θ : Reg n) {PB : Reg n → Matrix B B ℂ} {PC : Reg n → Matrix C C ℂ}
    (hB : ∀ x, IsProjector (PB x)) (hC : ∀ x, IsProjector (PC x)) :
    IsProjector (winOp θ PB PC) := by
  refine ⟨?_, ?_⟩
  · show (winOp θ PB PC)ᴴ = winOp θ PB PC
    rw [winOp_eq, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [t3_conjTranspose, A_herm, (hB x).1.eq, (hC x).1.eq]
  · rw [winOp_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · rw [t3_mul, A_orth, if_pos rfl, (hB x).2, (hC x).2]
    · intro y _ hy
      rw [t3_mul, A_orth, if_neg (Ne.symm hy), t3_zero_left]
    · simp

theorem bb84_overlap' (θ θ' : Reg n)
    (PB PB' : Reg n → Matrix B B ℂ) (PC PC' : Reg n → Matrix C C ℂ)
    (hB : IsPVM PB) (hB' : IsPVM PB') (hC : IsPVM PC) (hC' : IsPVM PC') :
    ((((1 / 2 : ℝ) ^ hammingDist θ θ' : ℝ) : ℂ) •
        (1 : Matrix (Reg n × B × C) (Reg n × B × C) ℂ) -
      (winOp θ PB PC * winOp θ' PB' PC')ᴴ * (winOp θ PB PC * winOp θ' PB' PC')).PosSemidef := by
  have hW : IsProjector (winOp θ PB PC) := winOp_proj θ hB.1 hC.1
  have hW' : IsProjector (winOp θ' PB' PC') := winOp_proj θ' hB'.1 hC'.1
  set W := winOp θ PB PC with hWdef
  set W' := winOp θ' PB' PC' with hW'def
  set δ : ℝ := (1 / 2 : ℝ) ^ hammingDist θ θ' with hδ
  have hδ0 : (0 : ℂ) ≤ (δ : ℂ) := by
    rw [Complex.zero_le_real]; positivity
  set Pbar : Matrix (Reg n × B × C) (Reg n × B × C) ℂ := ∑ x, t3 (A θ x) (PB x) 1 with hPbar
  have e1 : (W * W')ᴴ * (W * W') = W' * W * W' := (sandwich_eq W W' hW hW').symm
  have h1 : (Pbar - W).PosSemidef := by
    have : Pbar - W = ∑ x, t3 (A θ x) (PB x) (1 - PC x) := by
      simp only [hPbar, hWdef, winOp_eq, t3_sub_right, Finset.sum_sub_distrib]
    rw [this]
    exact Matrix.posSemidef_sum _ fun x _ =>
      t3_psd (A_psd _ _) (proj_psd (hB.1 x)) (proj_psd (proj_compl (hC.1 x)))
  have h2 : ((δ : ℂ) • W' - W' * Pbar * W').PosSemidef := by
    have e2 : W' * Pbar * W' = ∑ y, ∑ x, ((Complex.normSq (bip θ' y θ x) : ℝ) : ℂ) •
        t3 (A θ' y) (PB' y * PB x * PB' y) (PC' y) := by
      calc W' * Pbar * W' = ∑ y, t3 (A θ' y) (PB' y) (PC' y) * Pbar * W' := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl
        _ = ∑ y, ∑ x, t3 (A θ' y) (PB' y) (PC' y) * t3 (A θ x) (PB x) 1 * W' := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [hW'def, winOp_eq, Finset.mul_sum, Finset.sum_eq_single y]
            · rw [t3_mul, t3_mul, A_sandwich, t3_smul_left, Matrix.mul_one, (hC'.1 y).2]
            · intro y' _ hy'
              rw [t3_mul, t3_mul, Matrix.mul_one, pvm_orth hC' (Ne.symm hy'), t3_zero_right]
            · simp
    have e3 : (δ : ℂ) • W' = ∑ y, ∑ x, (δ : ℂ) •
        t3 (A θ' y) (PB' y * PB x * PB' y) (PC' y) := by
      rw [hW'def, winOp_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.smul_sum, ← t3_sum_mid, ← Finset.sum_mul, ← Finset.mul_sum, hB.2,
        Matrix.mul_one, (hB'.1 y).2]
    rw [e2, e3, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← sub_smul]
    refine Matrix.posSemidef_sum _ fun y _ => Matrix.posSemidef_sum _ fun x _ => ?_
    refine (t3_psd (A_psd _ _) (sandwich_psd (PB x) (PB' y) (hB.1 x) (hB'.1 y))
      (proj_psd (hC'.1 y))).smul ?_
    rw [sub_nonneg, Complex.real_le_real, hδ, hammingDist_comm]
    exact bip_normSq _ _ _ _
  have e4 : (δ : ℂ) • (1 : Matrix (Reg n × B × C) (Reg n × B × C) ℂ) - (W * W')ᴴ * (W * W') =
      (δ : ℂ) • (1 - W') + ((δ : ℂ) • W' - W' * Pbar * W') + W'ᴴ * (Pbar - W) * W' := by
    rw [e1, hW'.1.eq]
    simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e4]
  exact (((proj_psd (proj_compl hW')).smul hδ0).add h2).add (h1.conjTranspose_mul_mul_same W')

end Win

end MoEAux

end CityMoE

open scoped BigOperators Matrix ComplexOrder

open CityMoE in
theorem solution {n : ℕ} {B C : Type} [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (θ θ' : Reg n)
    (PB PB' : Reg n → Matrix B B ℂ) (PC PC' : Reg n → Matrix C C ℂ)
    (hB : IsPVM PB) (hB' : IsPVM PB') (hC : IsPVM PC) (hC' : IsPVM PC') :
    ((((1 / 2 : ℝ) ^ hammingDist θ θ' : ℝ) : ℂ) •
        (1 : Matrix (Reg n × B × C) (Reg n × B × C) ℂ) -
      (winOp θ PB PC * winOp θ' PB' PC')ᴴ * (winOp θ PB PC * winOp θ' PB' PC')).PosSemidef :=
  CityMoE.MoEAux.bb84_overlap' θ θ' PB PB' PC PC' hB hB' hC hC'
