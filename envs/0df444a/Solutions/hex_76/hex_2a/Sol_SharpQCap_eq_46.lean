-- Prove2me | solution 1 for SharpQCap.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:40:14.796247+00:00
-- url     : https://prove2.me/submissions/2cd73336-3370-416b-8834-62d490ba1ab4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix
open scoped Kronecker ComplexOrder

namespace SharpQCap
namespace E46

open WildeQIT

section Generic

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma apply_entry (N : QChannel A' B) (X : Matrix A' A' ℂ) (b b' : B) :
    N.apply X b b' = ∑ i, ∑ a, ∑ a', N.K i b a * X a a' * star (N.K i b' a') := by
  simp only [QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

lemma choi_entry (N : QChannel A' B) (a a' : A') (b b' : B) :
    choi N (a, b) (a', b') = ∑ i, N.K i b a * star (N.K i b' a') := by
  simp only [choi, Matrix.of_apply, apply_entry]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · simp [Matrix.single_apply]
    · intro c _ hc
      simp [Matrix.single_apply, Ne.symm hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro c' _
    simp [Matrix.single_apply, Ne.symm hc]
  · simp

/-- a channel is determined by its Choi matrix -/
lemma apply_eq_choi (N : QChannel A' B) (X : Matrix A' A' ℂ) :
    N.apply X = Matrix.of (fun b b' => ∑ a, ∑ a', X a a' * choi N (a, b) (a', b')) := by
  ext b b'
  rw [apply_entry, Matrix.of_apply]
  simp only [choi_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma choi_ptrace (N : QChannel A' B) (a a' : A') :
    ∑ b, choi N (a, b) (a', b) = if a' = a then 1 else 0 := by
  simp only [choi_entry]
  rw [Finset.sum_comm]
  have h := congrFun (congrFun N.complete a') a
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma trace_apply (N : QChannel A' B) (X : Matrix A' A' ℂ) : (N.apply X).trace = X.trace := by
  rw [apply_eq_choi]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_comm]
  rw [show ∑ a, ∑ b, ∑ a', X a a' * choi N (a, b) (a', b) =
      ∑ a, ∑ a', X a a' * ∑ b, choi N (a, b) (a', b) by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]]
  simp only [choi_ptrace, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma compl_trace (N : QChannel A' B) (X : Matrix A' A' ℂ) :
    (compl N X).trace = X.trace := by
  have h := trace_apply N X
  rw [← h]
  simp only [compl, Matrix.trace, Matrix.diag, Matrix.of_apply, QChannel.apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

end Generic

section Construct

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma rot3 {α β γ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

/-- Choi's theorem in the direction needed: a positive semidefinite operator with
`Tr_B J = I` is the Choi matrix of a channel. -/
lemma exists_chan_of_choi (Jm : Matrix (A' × B) (A' × B) ℂ) (hpsd : Jm.PosSemidef)
    (htp : ∀ a a', ∑ b, Jm (a, b) (a', b) = if a' = a then 1 else 0) :
    ∃ S : QChannel A' B, ∀ X : Matrix A' A' ℂ,
      S.apply X = Matrix.of (fun b b' => ∑ a, ∑ a', X a a' * Jm (a, b) (a', b')) := by
  obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hpsd
  have hJ : ∀ x y, Jm x y = ∑ k, u k x * star (u k y) := by
    intro x y
    rw [hu]
    simp [Matrix.sum_apply, vecMulVec_apply]
  let K : Fin m → Matrix B A' ℂ := fun k => Matrix.of (fun b a => u k (a, b))
  have hcomp : ∑ k, (K k)ᴴ * K k = 1 := by
    ext a1 a2
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, K,
      Matrix.of_apply]
    rw [← htp a2 a1]
    simp only [hJ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  refine ⟨⟨Fin m, K, hcomp⟩, fun X => ?_⟩
  ext b b'
  rw [apply_entry, Matrix.of_apply]
  simp only [hJ, Finset.mul_sum, K, Matrix.of_apply]
  rw [rot3 (fun k a a' => u k (a, b) * X a a' * star (u k (a', b')))]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  ring

lemma exists_repl (a : Type) [Fintype a] [DecidableEq a] (τ : Matrix B B ℂ)
    (hτ : τ.PosSemidef) (htr : τ.trace = 1) :
    ∃ A : QChannel a B, ∀ X : Matrix a a ℂ, A.apply X = X.trace • τ := by
  have htp : ∀ x x' : a, ∑ b, ((1 : Matrix a a ℂ) ⊗ₖ τ) (x, b) (x', b) =
      if x' = x then 1 else 0 := by
    intro x x'
    have h1 : ∀ b, ((1 : Matrix a a ℂ) ⊗ₖ τ) (x, b) (x', b) = (1 : Matrix a a ℂ) x x' * τ b b :=
      fun b => rfl
    simp only [h1]
    rw [← Finset.mul_sum, show ∑ b, τ b b = 1 from htr, mul_one, Matrix.one_apply]
    split_ifs with h2 h3 h3
    · rfl
    · exact absurd h2.symm h3
    · exact absurd h3.symm h2
    · rfl
  obtain ⟨S, hS⟩ := exists_chan_of_choi ((1 : Matrix a a ℂ) ⊗ₖ τ)
    (Matrix.PosSemidef.one.kronecker hτ) htp
  refine ⟨S, fun X => ?_⟩
  rw [hS X]
  ext b b'
  have h2 : ∀ x x', ((1 : Matrix a a ℂ) ⊗ₖ τ) (x, b) (x', b') = (1 : Matrix a a ℂ) x x' * τ b b' :=
    fun x x' => rfl
  simp only [Matrix.of_apply, h2, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, one_mul]

end Construct

section Part1

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma part1 (τ : Matrix B B ℂ) (hτ : τ.PosDef) (htr : τ.trace = 1) :
    (∃ A : QChannel A' B, ∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) ∧
      ∀ A : QChannel A' B, (∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) →
        IsAntidegradable A ∧ choi A = (1 : Matrix A' A' ℂ) ⊗ₖ τ := by
  refine ⟨exists_repl A' τ hτ.posSemidef htr, fun A hA => ⟨?_, ?_⟩⟩
  · unfold IsAntidegradable
    obtain ⟨D, hD⟩ := @exists_repl B _ _ A.ι _ (Classical.decEq _) τ hτ.posSemidef htr
    exact ⟨D, fun X => by rw [hA X, hD, compl_trace]⟩
  · ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [choi, Matrix.of_apply, hA, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      Matrix.one_apply]
    by_cases h : a = a'
    · subst h
      rw [Matrix.trace_single_eq_same, if_pos rfl]
    · have h0 : (Matrix.single a a' (1 : ℂ)).trace = 0 := by
        unfold Matrix.trace
        apply Finset.sum_eq_zero
        intro x _
        simp only [Matrix.diag, Matrix.single_apply]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact h (h1.trans h2.symm)
      rw [h0, if_neg h]

end Part1

section Rpow

variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

lemma spec (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

lemma hermRpow_mul (hA : A.IsHermitian) (hpos : ∀ i, 0 < hA.eigenvalues i) (s t : ℝ) :
    hermRpow hA s * hermRpow hA t = hermRpow hA (s + t) := by
  unfold hermRpow
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hA.eigenvectorUnitary
  have e : U * diagonal (fun i => ((hA.eigenvalues i ^ s : ℝ) : ℂ)) * star U *
      (U * diagonal (fun i => ((hA.eigenvalues i ^ t : ℝ) : ℂ)) * star U) =
      U * (diagonal (fun i => ((hA.eigenvalues i ^ s : ℝ) : ℂ)) * (star U * U) *
        diagonal (fun i => ((hA.eigenvalues i ^ t : ℝ) : ℂ))) * star U := by
    simp only [Matrix.mul_assoc]
  rw [e, hU, Matrix.mul_one, diagonal_mul_diagonal]
  have hd : (fun i => ((hA.eigenvalues i ^ s : ℝ) : ℂ) * ((hA.eigenvalues i ^ t : ℝ) : ℂ)) =
      (fun i => ((hA.eigenvalues i ^ (s + t) : ℝ) : ℂ)) := by
    funext i
    rw [← Complex.ofReal_mul, Real.rpow_add (hpos i)]
  rw [hd, Matrix.mul_assoc]

lemma hermRpow_zero (hA : A.IsHermitian) : hermRpow hA 0 = 1 := by
  unfold hermRpow
  simp only [Real.rpow_zero, Complex.ofReal_one]
  rw [Matrix.diagonal_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

lemma hermRpow_one (hA : A.IsHermitian) : hermRpow hA 1 = A := by
  unfold hermRpow
  simp only [Real.rpow_one]
  exact (spec hA).symm

lemma hermRpow_isHerm (hA : A.IsHermitian) (s : ℝ) : (hermRpow hA s).IsHermitian := by
  unfold hermRpow Matrix.IsHermitian
  have hD : (diagonal (fun i => ((hA.eigenvalues i ^ s : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((hA.eigenvalues i ^ s : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [conjTranspose_mul, conjTranspose_mul, hD, star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

end Rpow

section LMin

variable {n : Type} [Fintype n] [DecidableEq n]

lemma isClosed_psd : IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
  have h : {M : Matrix n n ℂ | M.PosSemidef} =
      {M | Mᴴ = M} ∩ ⋂ x : n → ℂ, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [h]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_id
  · apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const (by fun_prop)

lemma psd_of_le_lmin (C : Matrix n n ℂ) (hC : C.PosSemidef)
    (hb : BddAbove {μ : ℝ | (C - (μ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef}) (w : ℝ)
    (hw : w ≤ lambdaMin C) : (C - (w : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have hcl : IsClosed {μ : ℝ | (C - (μ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef} :=
    isClosed_psd.preimage (by fun_prop)
  have hne : ({μ : ℝ | (C - (μ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef}).Nonempty :=
    ⟨0, by simpa using hC⟩
  have hmem := hcl.csSup_mem hne hb
  have h1 : C - (w : ℂ) • (1 : Matrix n n ℂ) =
      (C - ((lambdaMin C : ℝ) : ℂ) • (1 : Matrix n n ℂ)) +
        (((lambdaMin C - w : ℝ) : ℂ)) • (1 : Matrix n n ℂ) := by
    push_cast
    rw [sub_smul]
    abel
  rw [h1]
  exact hmem.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith)))

end LMin

section Part2

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma kron_trace_sum (τ : Matrix B B ℂ) (X : Matrix A' A' ℂ) (b b' : B) :
    ∑ a, ∑ a', X a a' * ((1 : Matrix A' A' ℂ) ⊗ₖ τ) (a, b) (a', b') = X.trace * τ b b' := by
  have h2 : ∀ x x', ((1 : Matrix A' A' ℂ) ⊗ₖ τ) (x, b) (x', b') = (1 : Matrix A' A' ℂ) x x' * τ b b' :=
    fun x x' => rfl
  simp only [h2, Matrix.trace, Matrix.diag, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul,
    one_mul]

lemma part2 (N : QChannel A' B) (hJ : (choi N).PosDef) (τ : Matrix B B ℂ) (hτ : τ.PosDef)
    (htr : τ.trace = 1) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hwl : w ≤ lambdaMin (((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2))) * choi N *
        ((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2))))) :
    w ∈ adWeightSet N ∧ (choi N - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)).PosSemidef := by
  set τm := hermRpow hτ.1 (-(1 / 2)) with hτm
  set τh := hermRpow hτ.1 (1 / 2) with hτh
  set J := choi N with hJdef
  set C := ((1 : Matrix A' A' ℂ) ⊗ₖ τm) * J * ((1 : Matrix A' A' ℂ) ⊗ₖ τm) with hCdef
  have hpos := hτ.eigenvalues_pos
  have hhm : τh * τm = 1 := by
    rw [hτh, hτm, hermRpow_mul _ hpos]
    norm_num
    exact hermRpow_zero _
  have hmh : τm * τh = 1 := by
    rw [hτh, hτm, hermRpow_mul _ hpos]
    norm_num
    exact hermRpow_zero _
  have hhh : τh * τh = τ := by
    rw [hτh, hermRpow_mul _ hpos]
    norm_num
    exact hermRpow_one _
  have hmH : ((1 : Matrix A' A' ℂ) ⊗ₖ τm)ᴴ = (1 : Matrix A' A' ℂ) ⊗ₖ τm := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (hermRpow_isHerm hτ.1 _).eq]
  have hhH : ((1 : Matrix A' A' ℂ) ⊗ₖ τh)ᴴ = (1 : Matrix A' A' ℂ) ⊗ₖ τh := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (hermRpow_isHerm hτ.1 _).eq]
  have hCpsd : C.PosSemidef := by
    have := hJ.posSemidef.conjTranspose_mul_mul_same ((1 : Matrix A' A' ℂ) ⊗ₖ τm)
    rwa [hmH] at this
  by_cases hb : BddAbove {μ : ℝ | (C - (μ : ℂ) • (1 : Matrix (A' × B) (A' × B) ℂ)).PosSemidef}
  swap
  · exfalso
    have : lambdaMin C = 0 := by
      unfold lambdaMin
      exact Real.sSup_of_not_bddAbove hb
    rw [this] at hwl
    linarith
  have hCw := psd_of_le_lmin C hCpsd hb w hwl
  have hkey : J - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ) =
      ((1 : Matrix A' A' ℂ) ⊗ₖ τh) * (C - (w : ℂ) • 1) * ((1 : Matrix A' A' ℂ) ⊗ₖ τh) := by
    have k1 : ((1 : Matrix A' A' ℂ) ⊗ₖ τh) * ((1 : Matrix A' A' ℂ) ⊗ₖ τm) =
        (1 : Matrix (A' × B) (A' × B) ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hhm, Matrix.one_kronecker_one]
    have k2 : ((1 : Matrix A' A' ℂ) ⊗ₖ τm) * ((1 : Matrix A' A' ℂ) ⊗ₖ τh) =
        (1 : Matrix (A' × B) (A' × B) ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hmh, Matrix.one_kronecker_one]
    have k3 : ((1 : Matrix A' A' ℂ) ⊗ₖ τh) * ((1 : Matrix A' A' ℂ) ⊗ₖ τh) =
        (1 : Matrix A' A' ℂ) ⊗ₖ τ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hhh]
    rw [Matrix.mul_sub, Matrix.sub_mul, hCdef]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [k1, Matrix.one_mul, Matrix.mul_assoc J, k2, Matrix.mul_one, k3]
  have hPSD : (J - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)).PosSemidef := by
    rw [hkey]
    have := hCw.conjTranspose_mul_mul_same ((1 : Matrix A' A' ℂ) ⊗ₖ τh)
    rwa [hhH] at this
  refine ⟨?_, hPSD⟩
  obtain ⟨⟨A, hA⟩, hAprop⟩ := part1 (A' := A') τ hτ htr
  have hAad := (hAprop A hA).1
  rcases eq_or_lt_of_le hw1 with hw | hw
  · -- `w = 1`: `N` is the replacer channel itself
    subst hw
    have htrJ : J.trace = Fintype.card A' := by
      rw [hJdef, Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag, choi_ptrace, if_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have htrK : ((1 : Matrix A' A' ℂ) ⊗ₖ τ).trace = Fintype.card A' := by
      rw [Matrix.trace_kronecker, htr, Matrix.trace_one, mul_one]
    have h0 : (J - ((1 : ℝ) : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, htrJ, htrK]
      simp
    have hJeq : J = (1 : Matrix A' A' ℂ) ⊗ₖ τ := by
      have := (hPSD.trace_eq_zero_iff).mp h0
      rw [Complex.ofReal_one, one_smul, sub_eq_zero] at this
      exact this
    refine ⟨le_of_lt hw0, le_rfl, A, N, hAad, fun X => ?_⟩
    have hNA : N.apply X = A.apply X := by
      rw [apply_eq_choi N X, apply_eq_choi A X, ← hJdef, hJeq, (hAprop A hA).2]
    rw [hNA]
    simp
  · -- `w < 1`: the remainder is a channel
    have hw1' : (0 : ℝ) < 1 - w := by linarith
    set Jm := (((1 - w : ℝ) : ℂ))⁻¹ • (J - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)) with hJm
    have hJmpsd : Jm.PosSemidef := by
      apply hPSD.smul
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hw1'.le)
    have hJmtp : ∀ a a', ∑ b, Jm (a, b) (a', b) = if a' = a then 1 else 0 := by
      intro a a'
      simp only [hJm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      rw [hJdef, choi_ptrace]
      have h2 : ∀ b, ((1 : Matrix A' A' ℂ) ⊗ₖ τ) (a, b) (a', b) = (1 : Matrix A' A' ℂ) a a' * τ b b :=
        fun b => rfl
      simp only [h2, ← Finset.mul_sum]
      rw [show ∑ b, τ b b = 1 from htr, mul_one, Matrix.one_apply]
      have hne : ((1 - w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw1'.ne'
      by_cases h : a' = a
      · rw [if_pos h, if_pos h.symm]
        field_simp
        push_cast
        ring
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        simp
    obtain ⟨S, hS⟩ := exists_chan_of_choi Jm hJmpsd hJmtp
    refine ⟨le_of_lt hw0, hw1, A, S, hAad, fun X => ?_⟩
    ext b b'
    rw [apply_eq_choi N X, hA X, hS X]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have e1 : ∑ a, ∑ a', X a a' * Jm (a, b) (a', b') = (((1 - w : ℝ) : ℂ))⁻¹ *
        (∑ a, ∑ a', X a a' * J (a, b) (a', b') - (w : ℂ) * (X.trace * τ b b')) := by
      rw [← kron_trace_sum τ X b b']
      simp only [hJm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
      ring
    rw [e1, ← hJdef]
    have hne : ((1 - w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw1'.ne'
    field_simp
    push_cast
    ring

end Part2

section Part3

/-- a channel with no Kraus operators out of an empty input space -/
def emptyChan (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] (h : IsEmpty a) :
    QChannel a b where
  ι := Empty
  K := Empty.elim
  complete := by
    ext i
    exact isEmptyElim i

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma wAD_pos (N : QChannel A' B) (hJ : (choi N).PosDef) : 0 < wAD N := by
  have hbdd : BddAbove (adWeightSet N) := ⟨1, fun w hw => hw.2.1⟩
  suffices h : ∃ w, 0 < w ∧ w ∈ adWeightSet N by
    obtain ⟨w, hw, hmem⟩ := h
    exact lt_of_lt_of_le hw (le_csSup hbdd hmem)
  rcases isEmpty_or_nonempty B with hB | hB
  · -- no outputs: then no inputs either
    have hA' : IsEmpty A' := by
      by_contra h
      rw [not_isEmpty_iff] at h
      obtain ⟨a⟩ := h
      have := congrFun (congrFun N.complete a) a
      simp [Matrix.sum_apply, Matrix.mul_apply] at this
    let A0 : QChannel A' B := emptyChan A' B hA'
    have hA0 : IsAntidegradable A0 := by
      unfold IsAntidegradable
      have hE : IsEmpty A0.ι := ⟨fun i => Empty.elim i⟩
      exact ⟨@emptyChan A0.ι B _ _ (Classical.decEq _) hE,
        fun X => Matrix.ext (fun i => isEmptyElim i)⟩
    exact ⟨1, one_pos, zero_le_one, le_rfl, A0, N, hA0, fun X => Matrix.ext (fun i => isEmptyElim i)⟩
  · have hcard : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
    set τ : Matrix B B ℂ := (((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix B B ℂ) with hτdef
    have hτ : τ.PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hcard))
    have htr : τ.trace = 1 := by
      rw [hτdef, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      push_cast
      field_simp
    rcases isEmpty_or_nonempty A' with hA' | hA'
    · obtain ⟨⟨A, hA⟩, hAprop⟩ := part1 (A' := A') τ hτ htr
      refine ⟨1, one_pos, zero_le_one, le_rfl, A, N, (hAprop A hA).1, fun X => ?_⟩
      have hX : X = 0 := Matrix.ext (fun i => isEmptyElim i)
      subst hX
      simp [QChannel.apply]
    · set τm := hermRpow hτ.1 (-(1 / 2)) with hτm
      set τh := hermRpow hτ.1 (1 / 2) with hτh
      have hpos := hτ.eigenvalues_pos
      have hhm : τh * τm = 1 := by
        rw [hτh, hτm, hermRpow_mul _ hpos]
        norm_num
        exact hermRpow_zero _
      have hmH : ((1 : Matrix A' A' ℂ) ⊗ₖ τm)ᴴ = (1 : Matrix A' A' ℂ) ⊗ₖ τm := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (hermRpow_isHerm hτ.1 _).eq]
      set C := ((1 : Matrix A' A' ℂ) ⊗ₖ τm) * choi N * ((1 : Matrix A' A' ℂ) ⊗ₖ τm) with hCdef
      have hinj : Function.Injective ((1 : Matrix A' A' ℂ) ⊗ₖ τm).mulVec := by
        intro x y hxy
        have k1 : ((1 : Matrix A' A' ℂ) ⊗ₖ τh) * ((1 : Matrix A' A' ℂ) ⊗ₖ τm) =
            (1 : Matrix (A' × B) (A' × B) ℂ) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hhm, Matrix.one_kronecker_one]
        have h := congrArg (fun v => ((1 : Matrix A' A' ℂ) ⊗ₖ τh) *ᵥ v) hxy
        simp only [Matrix.mulVec_mulVec, k1, Matrix.one_mulVec] at h
        exact h
      have hCPD : C.PosDef := by
        have := hJ.conjTranspose_mul_mul_same hinj
        rwa [hmH] at this
      set U : Matrix (A' × B) (A' × B) ℂ := (hCPD.1.eigenvectorUnitary : Matrix (A' × B) (A' × B) ℂ)
      obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := hCPD.1.eigenvalues)
      set μ0 := ⨅ i, hCPD.1.eigenvalues i with hμ0
      have hμ0pos : 0 < μ0 := by
        rw [← hi0]
        exact hCPD.eigenvalues_pos i0
      have hle : ∀ i, μ0 ≤ hCPD.1.eigenvalues i := fun i => ciInf_le (Finite.bddBelow_range _) i
      have hCμ : (C - (μ0 : ℂ) • (1 : Matrix (A' × B) (A' × B) ℂ)).PosSemidef := by
        have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hCPD.1.eigenvectorUnitary.2
        have e1 : C - (μ0 : ℂ) • (1 : Matrix (A' × B) (A' × B) ℂ) =
            U * Matrix.diagonal (fun i => ((hCPD.1.eigenvalues i - μ0 : ℝ) : ℂ)) * star U := by
          have e2 : Matrix.diagonal (fun i => ((hCPD.1.eigenvalues i - μ0 : ℝ) : ℂ)) =
              Matrix.diagonal (fun i => ((hCPD.1.eigenvalues i : ℝ) : ℂ)) -
                (μ0 : ℂ) • (1 : Matrix (A' × B) (A' × B) ℂ) := by
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul]
            split_ifs <;> push_cast <;> ring
          rw [e2, Matrix.mul_sub, Matrix.sub_mul, ← spec hCPD.1, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hUU]
        rw [e1, Matrix.star_eq_conjTranspose]
        apply Matrix.PosSemidef.mul_mul_conjTranspose_same
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact Complex.zero_le_real.mpr (by linarith [hle i])
      obtain ⟨x0⟩ := ‹Nonempty A'›
      obtain ⟨y0⟩ := hB
      have hbC : BddAbove {μ : ℝ | (C - (μ : ℂ) • (1 : Matrix (A' × B) (A' × B) ℂ)).PosSemidef} := by
        refine ⟨(C (x0, y0) (x0, y0)).re, fun μ hμ => ?_⟩
        have h := (hμ : (C - (μ : ℂ) • (1 : Matrix (A' × B) (A' × B) ℂ)).PosSemidef).diag_nonneg
          (i := (x0, y0))
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at h
        have := (Complex.nonneg_iff.mp h).1
        simp at this
        linarith
      have hlmin : μ0 ≤ lambdaMin C := le_csSup hbC hCμ
      refine ⟨min 1 μ0, lt_min one_pos hμ0pos, ?_⟩
      exact (part2 N hJ τ hτ htr (min 1 μ0) (lt_min one_pos hμ0pos) (min_le_left _ _)
        ((min_le_right _ _).trans hlmin)).1

end Part3

theorem main {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) (hJ : (choi N).PosDef) :
    (∀ τ : Matrix B B ℂ, τ.PosDef → τ.trace = 1 →
      (∃ A : QChannel A' B, ∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) ∧
      ∀ A : QChannel A' B, (∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) →
        IsAntidegradable A ∧ choi A = (1 : Matrix A' A' ℂ) ⊗ₖ τ) ∧
    (∀ (τ : Matrix B B ℂ) (hτ : τ.PosDef), τ.trace = 1 → ∀ w : ℝ, 0 < w → w ≤ 1 →
      w ≤ lambdaMin (((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2))) * choi N *
        ((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2)))) →
      w ∈ adWeightSet N ∧ (choi N - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)).PosSemidef) ∧
    0 < wAD N ∧
    (2 ≤ min (Fintype.card A') (Fintype.card B) →
      UAD N < Real.logb 2 (min (Fintype.card A' : ℝ) (Fintype.card B))) := by
  refine ⟨fun τ hτ htr => part1 τ hτ htr,
    fun τ hτ htr w hw0 hw1 hwl => part2 N hJ τ hτ htr w hw0 hw1 hwl, wAD_pos N hJ, fun h2 => ?_⟩
  have hpos := wAD_pos N hJ
  have hm : (2 : ℝ) ≤ min (Fintype.card A' : ℝ) (Fintype.card B) := by
    rw [← Nat.cast_min]
    exact_mod_cast h2
  have hlog : 0 < Real.logb 2 (min (Fintype.card A' : ℝ) (Fintype.card B)) :=
    Real.logb_pos (by norm_num) (by linarith)
  unfold UAD
  nlinarith

end E46
end SharpQCap

open Matrix
open scoped Kronecker ComplexOrder

open SharpQCap WildeQIT in
theorem solution {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) (hJ : (choi N).PosDef) :
    (∀ τ : Matrix B B ℂ, τ.PosDef → τ.trace = 1 →
      (∃ A : QChannel A' B, ∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) ∧
      ∀ A : QChannel A' B, (∀ X : Matrix A' A' ℂ, A.apply X = X.trace • τ) →
        IsAntidegradable A ∧ choi A = (1 : Matrix A' A' ℂ) ⊗ₖ τ) ∧
    (∀ (τ : Matrix B B ℂ) (hτ : τ.PosDef), τ.trace = 1 → ∀ w : ℝ, 0 < w → w ≤ 1 →
      w ≤ lambdaMin (((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2))) * choi N *
        ((1 : Matrix A' A' ℂ) ⊗ₖ hermRpow hτ.1 (-(1 / 2)))) →
      w ∈ adWeightSet N ∧ (choi N - (w : ℂ) • ((1 : Matrix A' A' ℂ) ⊗ₖ τ)).PosSemidef) ∧
    0 < wAD N ∧
    (2 ≤ min (Fintype.card A') (Fintype.card B) →
      UAD N < Real.logb 2 (min (Fintype.card A' : ℝ) (Fintype.card B))) :=
  SharpQCap.E46.main N hJ
