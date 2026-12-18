-- Prove2me | solution 1 for UnivCQCoding.proposition_S_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:51.984494+00:00
-- url     : https://prove2.me/submissions/5d552db9-c6b0-4ba4-9a90-fcbd35e9dac7

import Mathlib
import Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting
open Matrix
open scoped ComplexOrder

open UnivCQCoding

set_option linter.unusedSectionVars false

namespace UnivCQAux39

variable {H : Type*} [Fintype H] [DecidableEq H]


lemma prodOp_apply {n : ℕ} (A : Fin n → Matrix H H ℂ) (j k : Fin n → H) :
    prodOp A j k = ∏ i, A i (j i) (k i) := rfl

lemma prodOp_mul {n : ℕ} (A B : Fin n → Matrix H H ℂ) :
    prodOp (fun i => A i * B i) = prodOp A * prodOp B := by
  ext j k
  simp only [prodOp_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

lemma prodOp_conjTranspose {n : ℕ} (A : Fin n → Matrix H H ℂ) :
    (prodOp A)ᴴ = prodOp (fun i => (A i)ᴴ) := by
  ext j k
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

lemma prodOp_diagonal {n : ℕ} (a : Fin n → H → ℂ) :
    prodOp (fun i => diagonal (a i)) = diagonal (fun j => ∏ i, a i (j i)) := by
  ext j k
  simp only [prodOp_apply, diagonal_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg hjk]
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := Function.ne_iff.mp hjk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma prodOp_one {n : ℕ} : prodOp (fun _ : Fin n => (1 : Matrix H H ℂ)) = 1 := by
  have := prodOp_diagonal (n := n) (fun _ (_ : H) => (1 : ℂ))
  simp only [diagonal_one, Finset.prod_const_one] at this
  rw [this]

lemma trace_prodOp {n : ℕ} (A : Fin n → Matrix H H ℂ) :
    (prodOp A).trace = ∏ i, (A i).trace := by
  simp only [trace, diag, prodOp_apply]
  rw [Fintype.prod_sum]

lemma prodOp_posSemidef {n : ℕ} (A : Fin n → Matrix H H ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (prodOp A).PosSemidef := by
  open scoped MatrixOrder in
  have key : ∀ i, ∃ B : Matrix H H ℂ, A i = star B * B := fun i =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  choose B hB using key
  have : prodOp A = (prodOp B)ᴴ * prodOp B := by
    rw [prodOp_conjTranspose, ← prodOp_mul]
    congr 1; funext i; rw [hB i]; rfl
  rw [this]; exact posSemidef_conjTranspose_mul_self _




/-- If two strings give the same phase for every choice of single-letter phases, every
letter occurs equally often in both, so all multiplicative functions agree. -/
lemma prod_eq_of_phases {n : ℕ} (j k : Fin n → H)
    (h : ∀ φ : H → ℝ, ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I) =
      ∏ i, Complex.exp ((φ (k i) : ℂ) * Complex.I)) (g : H → ℂ) :
    ∏ i, g (j i) = ∏ i, g (k i) := by
  have hcount : ∀ c, (Finset.univ.filter (fun i => j i = c)).card =
      (Finset.univ.filter (fun i => k i = c)).card := by
    intro c
    set t : ℝ := 2 * Real.pi / ((n : ℝ) + 1) with ht
    have hsum : ∀ s : Fin n → H, ∏ i, Complex.exp (((fun c' => if c' = c then t else 0) (s i) : ℝ) * Complex.I) =
        Complex.exp ((((Finset.univ.filter (fun i => s i = c)).card : ℝ) * t : ℝ) * Complex.I) := by
      intro s
      rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul]
      congr 1
      rw [← Complex.ofReal_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
    have h1 := h (fun c' => if c' = c then t else 0)
    rw [hsum j, hsum k, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨m, hm⟩ := h1
    have hre : ((Finset.univ.filter (fun i => j i = c)).card : ℝ) * t =
        ((Finset.univ.filter (fun i => k i = c)).card : ℝ) * t + m * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    set a := (Finset.univ.filter (fun i => j i = c)).card with ha
    set b := (Finset.univ.filter (fun i => k i = c)).card with hb
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hab : ((a : ℤ) - b : ℝ) = (m : ℝ) * ((n : ℝ) + 1) := by
      rw [ht] at hre
      field_simp at hre
      push_cast
      nlinarith [hre]
    have hab' : (a : ℤ) - b = m * ((n : ℤ) + 1) := by exact_mod_cast hab
    have ha' : a ≤ n := by
      calc a ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hb' : b ≤ n := by
      calc b ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : m * ((n : ℤ) + 1) ≤ -((n : ℤ) + 1) := by nlinarith
      omega
    · subst hm0; omega
    · have : m * ((n : ℤ) + 1) ≥ ((n : ℤ) + 1) := by nlinarith
      omega
  have hfib : ∀ s : Fin n → H, ∏ i, g (s i) = ∏ c, g c ^ (Finset.univ.filter (fun i => s i = c)).card := by
    intro s
    rw [← Finset.prod_fiberwise Finset.univ s (fun i => g (s i))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  rw [hfib j, hfib k]
  exact Finset.prod_congr rfl fun c _ => by rw [hcount c]


lemma tensorPow_mul {n : ℕ} (A B : Matrix H H ℂ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := prodOp_mul _ _

lemma tensorPow_conjTranspose {n : ℕ} (A : Matrix H H ℂ) :
    (tensorPow A n)ᴴ = tensorPow Aᴴ n := prodOp_conjTranspose _

lemma tensorPow_one {n : ℕ} : tensorPow (1 : Matrix H H ℂ) n = 1 := prodOp_one

lemma tensorPow_diagonal {n : ℕ} (a : H → ℂ) :
    tensorPow (diagonal a) n = diagonal (fun j : Fin n → H => ∏ i, a (j i)) :=
  prodOp_diagonal _

lemma star_exp_mul_self (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

/-- **Core lemma.** A matrix commuting with every `U^{⊗n}` (`U` unitary) commutes with
`σ^{⊗n}` for every Hermitian `σ`. -/
lemma commute_tensorPow_hermitian {n : ℕ} (σ : Matrix H H ℂ) (hσ : σ.IsHermitian)
    (Λ : Matrix (Fin n → H) (Fin n → H) ℂ)
    (hΛ : ∀ U ∈ unitary (Matrix H H ℂ), Λ * tensorPow U n = tensorPow U n * Λ) :
    Λ * tensorPow σ n = tensorPow σ n * Λ := by
  set V : Matrix H H ℂ := (hσ.eigenvectorUnitary : Matrix H H ℂ) with hVdef
  have hVmem : V ∈ unitary (Matrix H H ℂ) := hσ.eigenvectorUnitary.2
  have hV1 : star V * V = 1 := Unitary.star_mul_self_of_mem hVmem
  have hV2 : V * star V = 1 := Unitary.mul_star_self_of_mem hVmem
  have hσV : σ = V * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * star V := by
    conv_lhs => rw [hσ.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  set W : Matrix (Fin n → H) (Fin n → H) ℂ := tensorPow V n with hWdef
  have hWs : Wᴴ = tensorPow (star V) n := by
    rw [hWdef, tensorPow_conjTranspose, star_eq_conjTranspose]
  have hW1 : Wᴴ * W = 1 := by
    rw [hWs, hWdef, ← tensorPow_mul, hV1, tensorPow_one]
  have hW2 : W * Wᴴ = 1 := by
    rw [hWs, hWdef, ← tensorPow_mul, hV2, tensorPow_one]
  -- conjugated operator
  set Λ' := Wᴴ * Λ * W with hΛ'
  -- tensor power of a matrix diagonal in the eigenbasis
  have hconj : ∀ a : H → ℂ, tensorPow (V * diagonal a * star V) n =
      W * diagonal (fun j : Fin n → H => ∏ i, a (j i)) * Wᴴ := by
    intro a
    rw [tensorPow_mul, tensorPow_mul, tensorPow_diagonal, hWs]
  -- commutation transfers to the conjugated operator
  have htrans : ∀ D : Matrix (Fin n → H) (Fin n → H) ℂ,
      Λ * (W * D * Wᴴ) = (W * D * Wᴴ) * Λ → Λ' * D = D * Λ' := by
    intro D hD
    have := congrArg (fun X => Wᴴ * X * W) hD
    calc Λ' * D = Wᴴ * (Λ * (W * D * Wᴴ)) * W := by
          rw [hΛ']
          simp only [Matrix.mul_assoc]
          rw [hW1, Matrix.mul_one]
      _ = Wᴴ * ((W * D * Wᴴ) * Λ) * W := this
      _ = D * Λ' := by
          rw [hΛ']
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul]
  have hback : ∀ D : Matrix (Fin n → H) (Fin n → H) ℂ,
      Λ' * D = D * Λ' → Λ * (W * D * Wᴴ) = (W * D * Wᴴ) * Λ := by
    intro D hD
    have hΛeq : Λ = W * Λ' * Wᴴ := by
      rw [hΛ']
      simp only [Matrix.mul_assoc]
      rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
    rw [hΛeq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, hW1,
      Matrix.one_mul, ← Matrix.mul_assoc Λ' D, hD, Matrix.mul_assoc D Λ']
  -- phase unitaries
  have hphase : ∀ φ : H → ℝ, Λ' * diagonal (fun j : Fin n → H =>
      ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I)) =
      diagonal (fun j : Fin n → H => ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I)) * Λ' := by
    intro φ
    apply htrans
    have hc := hconj (fun c => Complex.exp ((φ c : ℂ) * Complex.I))
    rw [← hc]
    apply hΛ
    rw [Unitary.mem_iff]
    have hd : star (diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I))) *
        diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I)) = 1 := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext c
      simp only [Pi.star_apply]
      exact star_exp_mul_self _
    have hd' : diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I)) *
        star (diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I))) = 1 := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext c
      simp only [Pi.star_apply]
      rw [mul_comm]; exact star_exp_mul_self _
    constructor
    · rw [star_mul, star_mul, star_star]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul, ← Matrix.mul_assoc _ _ (star V),
        hd, Matrix.one_mul, hV2]
    · rw [star_mul, star_mul, star_star]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul, ← Matrix.mul_assoc _ _ (star V),
        hd', Matrix.one_mul, hV2]
  rw [hσV, hconj]
  apply hback
  ext j k
  rw [mul_diagonal, diagonal_mul]
  by_cases hjk : Λ' j k = 0
  · simp [hjk]
  · have hph : ∀ φ : H → ℝ, ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I) =
        ∏ i, Complex.exp ((φ (k i) : ℂ) * Complex.I) := by
      intro φ
      have := congrFun (congrFun (hphase φ) j) k
      rw [mul_diagonal, diagonal_mul] at this
      exact (mul_left_cancel₀ hjk (this.trans (mul_comm _ _))).symm
    rw [prod_eq_of_phases j k hph (RCLike.ofReal ∘ hσ.eigenvalues), mul_comm]

lemma retr_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ retr (A * B) := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h1 : (A * (star C * C)).trace = (C * A * Cᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  unfold retr
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

lemma specProj_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (ev : ℝ) :
    specProj A ev * specProj A ev = specProj A ev := by
  unfold specProj
  rw [← cfc_mul _ _ A (Matrix.finite_real_spectrum.continuousOn _)
    (Matrix.finite_real_spectrum.continuousOn _)]
  congr 1
  funext x
  split_ifs <;> simp

lemma sum_specProj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    ∑ ev ∈ Finset.univ.image hA.eigenvalues, specProj A ev = 1 := by
  unfold specProj
  rw [← cfc_sum (fun ev (x : ℝ) => if x = ev then (1 : ℝ) else 0) A _
    (fun i _ => Matrix.finite_real_spectrum.continuousOn _)]
  rw [← cfc_one ℝ A hA.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [Finset.sum_apply, Pi.one_apply]
  rw [Finset.sum_ite_eq]
  simp

lemma specProj_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (A Λ : Matrix ι ι ℂ)
    (hc : A * Λ = Λ * A) (ev : ℝ) : specProj A ev * Λ = Λ * specProj A ev :=
  (Commute.cfc_real (show Commute A Λ from hc) _ : Commute (specProj A ev) Λ)

lemma trace_pinch_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A ρ Λ : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hc : A * Λ = Λ * A) :
    (pinch A ρ * Λ).trace = (ρ * Λ).trace := by
  unfold pinch
  rw [dif_pos hA, Finset.sum_mul, Matrix.trace_sum]
  calc ∑ ev ∈ Finset.univ.image hA.eigenvalues, (specProj A ev * ρ * specProj A ev * Λ).trace
      = ∑ ev ∈ Finset.univ.image hA.eigenvalues, (ρ * Λ * specProj A ev).trace := by
        refine Finset.sum_congr rfl fun ev _ => ?_
        rw [Matrix.mul_assoc (specProj A ev * ρ), specProj_commute A Λ hc ev,
          Matrix.mul_assoc (specProj A ev), Matrix.trace_mul_comm, Matrix.mul_assoc ρ,
          Matrix.mul_assoc Λ, specProj_mul_self, ← Matrix.mul_assoc]
    _ = (ρ * Λ).trace := by
        rw [← Matrix.trace_sum, ← Matrix.mul_sum, sum_specProj A hA, Matrix.mul_one]

lemma pinch_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) : (pinch A ρ).PosSemidef := by
  unfold pinch
  split_ifs with hA
  · refine Matrix.posSemidef_sum _ fun ev _ => ?_
    have hE : (specProj A ev)ᴴ = specProj A ev := by
      have : IsSelfAdjoint (specProj A ev) := by
        unfold specProj; exact cfc_predicate _ _
      exact this
    have := hρ.mul_mul_conjTranspose_same (specProj A ev)
    rwa [hE] at this
  · exact hρ

end UnivCQAux39

open UnivCQAux39

theorem solution {X : Type*} [Fintype X] (d n M : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : IsDensity σ)
    (word : Fin M → Fin n → X) (dec : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hdec : IsPOVM dec) (hinv : IsUnitaryInvariant dec) :
    (1 / 2 : ℝ) * (⨅ m, alphaMu (2 / (M : ℝ)) (pinch (tensorPow σ n) (chanOut W (word m)))
        (tensorPow σ n)) ≤ errProb W word dec := by
  classical
  have hσH : σ.IsHermitian := hσ.1.isHermitian
  have hσnH : (tensorPow σ n).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [tensorPow_conjTranspose, hσH.eq]
  have hσnpsd : (tensorPow σ n).PosSemidef := prodOp_posSemidef _ (fun _ => hσ.1)
  have hσntr : (tensorPow σ n).trace = 1 := by
    rw [tensorPow, trace_prodOp]
    simp [hσ.2]
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exfalso
      have := hσ.2
      simp [Matrix.trace] at this
    · exact h
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      exfalso
      have h1 := hdec.2
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
      have := congrFun (congrFun h1 (fun _ => ⟨0, hd⟩)) (fun _ => ⟨0, hd⟩)
      simp at this
    · exact h
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hρpsd : ∀ m, (chanOut W (word m)).PosSemidef :=
    fun m => prodOp_posSemidef _ (fun i => (hW _).1)
  have hρtr : ∀ m, (chanOut W (word m)).trace = 1 := by
    intro m
    rw [chanOut, trace_prodOp]
    simp [fun x => (hW x).2]
  have hdpsd : ∀ m, (dec m).PosSemidef := hdec.1
  have hdc : ∀ m, (1 - dec m).PosSemidef := by
    intro m
    have : 1 - dec m = ∑ m' ∈ Finset.univ.erase m, dec m' := by
      rw [← hdec.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_sub_cancel_left]
    rw [this]
    exact Matrix.posSemidef_sum _ fun m' _ => hdpsd m'
  have hcomm : ∀ m, ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ),
      (1 - dec m) * tensorPow U n = tensorPow U n * (1 - dec m) := by
    intro m U hU
    have hUn : tensorPow U n * (tensorPow U n)ᴴ = 1 := by
      rw [tensorPow_conjTranspose, ← tensorPow_mul, ← star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem hU, tensorPow_one]
    have h1 := hinv U hU m
    have h2 : dec m * tensorPow U n = tensorPow U n * dec m := by
      calc dec m * tensorPow U n
          = tensorPow U n * ((tensorPow U n)ᴴ * dec m * tensorPow U n) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUn, Matrix.one_mul]
        _ = tensorPow U n * dec m := by rw [h1]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h2]
  -- per-message error `ε m` and type-II error `β m`
  set ε : Fin M → ℝ := fun m => 1 - ((dec m * chanOut W (word m)).trace).re with hεdef
  set β : Fin M → ℝ := fun m => retr (tensorPow σ n * dec m) with hβdef
  have hεeq : ∀ m, ε m = retr (chanOut W (word m) * (1 - dec m)) := by
    intro m
    simp only [hεdef, retr, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
      hρtr m, Complex.one_re, Matrix.trace_mul_comm (chanOut W (word m))]
  have hε0 : ∀ m, 0 ≤ ε m := fun m => by
    rw [hεeq]
    exact retr_mul_nonneg (hρpsd m) (hdc m)
  have hβ0 : ∀ m, 0 ≤ β m := fun m => retr_mul_nonneg hσnpsd (hdpsd m)
  have hβsum : ∑ m, β m = 1 := by
    simp only [hβdef, retr]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hdec.2, Matrix.mul_one, hσntr,
      Complex.one_re]
  have herr : errProb W word dec = (1 / (M : ℝ)) * ∑ m, ε m := by
    simp only [errProb, hεdef]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, one_div, inv_mul_cancel₀ hMpos.ne']
  set e := errProb W word dec with he
  have hsumε : ∑ m, ε m = M * e := by
    rw [herr, ← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul]
  have he0 : 0 ≤ e := by
    rw [herr]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hε0 m)
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  obtain ⟨m, hβm, hεm⟩ : ∃ m, β m ≤ 2 / M ∧ ε m ≤ 2 * e := by
    rcases eq_or_lt_of_le he0 with he0' | hepos
    · have hall : ∀ m, ε m = 0 := by
        have hs : ∑ m, ε m = 0 := by rw [hsumε, ← he0', mul_zero]
        intro m
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hε0 m)).mp hs m (Finset.mem_univ m)
      have hle : ∑ m, β m ≤ ∑ _m : Fin M, (2 / (M : ℝ)) := by
        rw [hβsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hMpos.ne']
        norm_num
      obtain ⟨m, _, hm⟩ := Finset.exists_le_of_sum_le hne hle
      exact ⟨m, hm, by rw [hall m, ← he0']; norm_num⟩
    · have hle : ∑ m, ((M : ℝ) * e * β m + ε m) ≤ ∑ _m : Fin M, 2 * e := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hβsum, hsumε, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      obtain ⟨m, _, hm⟩ := Finset.exists_le_of_sum_le hne hle
      refine ⟨m, ?_, ?_⟩
      · have h1 : (M : ℝ) * e * β m ≤ 2 * e := by linarith [hε0 m]
        rw [le_div_iff₀ hMpos]
        nlinarith
      · nlinarith [hβ0 m, mul_nonneg (mul_nonneg hMpos.le hepos.le) (hβ0 m)]
  have hfeas : IsTest (dec m) ∧ retr (tensorPow σ n * dec m) ≤ 2 / (M : ℝ) :=
    ⟨⟨hdpsd m, hdc m⟩, hβm⟩
  have hPpsd := pinch_posSemidef (tensorPow σ n) (chanOut W (word m)) (hρpsd m)
  have hbdd : BddBelow (Set.range fun T : {T : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ //
      IsTest T ∧ retr (tensorPow σ n * T) ≤ 2 / (M : ℝ)} =>
        retr (pinch (tensorPow σ n) (chanOut W (word m)) * (1 - T.1))) :=
    ⟨0, by
      rintro _ ⟨T, rfl⟩
      exact retr_mul_nonneg hPpsd T.2.1.2⟩
  have hα : alphaMu (2 / (M : ℝ)) (pinch (tensorPow σ n) (chanOut W (word m)))
      (tensorPow σ n) ≤ ε m := by
    unfold alphaMu
    refine (ciInf_le hbdd ⟨dec m, hfeas⟩).trans ?_
    rw [hεeq m]
    simp only [retr]
    rw [trace_pinch_mul _ _ _ hσnH
      (commute_tensorPow_hermitian σ hσH (1 - dec m) (hcomm m)).symm]
  have hinf : (⨅ m', alphaMu (2 / (M : ℝ)) (pinch (tensorPow σ n) (chanOut W (word m')))
      (tensorPow σ n)) ≤ alphaMu (2 / (M : ℝ)) (pinch (tensorPow σ n) (chanOut W (word m)))
      (tensorPow σ n) := ciInf_le (Set.finite_range _).bddBelow m
  linarith
