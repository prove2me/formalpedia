-- Prove2me | solution 1 for DCPFourierNoGo.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:50:26.148383+00:00
-- url     : https://prove2.me/submissions/f175b015-3445-4fd0-af8f-dee12ab2c533

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
import Definitions.hex_36.hex_b5.Def_DCPFourierNoGo_SimonStep3
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_b8.hex_9e.Thm_DCPFourierNoGo_lemma_3_2
import Theorems.hex_35.hex_64.Thm_DCPFourierNoGo_claim_4_5
import Theorems.hex_f2.hex_b9.Thm_DCPFourierNoGo_theorem_2_1

open DCPFourierNoGo
open ShadowTomography.QuantumLB
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C22

lemma phase_mul_self (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : phase n d h * phase n d h = 1 := by
  unfold phase
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma star_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : star (phase n d h) = phase n d h := by
  unfold phase
  simp [star_pow]

lemma norm_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : ‖phase n d h‖ = 1 := by
  unfold phase
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The closed-form vector `ψ_{y,z}`. -/
noncomputable def psi {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) : InSpace ι K n → ℂ :=
  fun p => if p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : ι → Bool, ∑ b' : ι → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single (((digestVec H y, z), (b, f0 n y b)) : InSpace ι K n)
            ((digestVec H y, z), (b', f0 n y b')) (1 : ℂ)
      else 0) = vecMulVec (psi H d y z) (star (psi H d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi
      simp only [Pi.star_apply]
      by_cases hp : p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = (digestVec H y, z) ∧ q.2.2 = f0 n y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2, hq.2.2⟩, star_phase]
          have e1 : (((digestVec H y, z), (p.2.1, f0 n y p.2.1)) : InSpace ι K n) = p := by
            ext <;> simp [hp.1, hp.2.1]
          have e2 : (((digestVec H y, z), (q.2.1, f0 n y q.2.1)) : InSpace ι K n) = q := by
            ext <;> simp [hq.1, hq.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply]
            rw [if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, h1.2⟩
              · rw [← h2]
              · rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply]
          rw [if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, h1.1⟩
            · rw [← h2]
            · rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp


lemma rho_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    rho H d = ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ •
      ∑ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi H d y z) (star (psi H d y z)) := by
  unfold rho
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block_eq H d y z

/-- Squared Euclidean norm of a vector. -/
noncomputable def nsq {E : Type} [Fintype E] (u : E → ℂ) : ℝ := ∑ p, ‖u p‖ ^ 2

lemma nsq_nonneg {E : Type} [Fintype E] (u : E → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg (fun p _ => by positivity)

/-- Norm of a vector supported on the basis states `((X), (b, g b))`, `P b`, with unimodular
coefficients. -/
lemma nsq_form {n K : ℕ} (X : (ι → Fin K) × ZMod (2 ^ (n - 1))) (g : (ι → Bool) → Bool)
    (P : (ι → Bool) → Prop) [DecidablePred P] (w : (ι → Bool) → ℂ) (hw : ∀ b, ‖w b‖ = 1) :
    nsq (fun p : InSpace ι K n => if p.1 = X ∧ p.2.2 = g p.2.1 ∧ P p.2.1 then w p.2.1 else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
  unfold nsq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
  · rw [Fintype.sum_prod_type]
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single (g b)]
    · by_cases hP : P b
      · simp [hP, hw]
      · simp [hP]
    · intro h _ hh
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma star_dot_self' {E : Type} [Fintype E] (u : E → ℂ) :
    star u ⬝ᵥ u = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end C22

namespace C22

/-- The closed-form vector of the `(y, z)` block of a Step-3 state with summaries `g`. -/
noncomputable def psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    Step3Space r L s n → ℂ :=
  fun p => if p.1 = z ∧ p.2.2.1 = f0 n y p.2.1 ∧ p.2.2.2 = g y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block3_eq {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : Coord L s → Bool, ∑ b' : Coord L s → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single ((z, (b, f0 n y b, g y b)) : Step3Space r L s n)
            (z, (b', f0 n y b', g y b')) (1 : ℂ)
      else 0) = vecMulVec (psi3 g d y z) (star (psi3 g d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi3
      simp only [Pi.star_apply]
      by_cases hp : p.1 = z ∧ p.2.2.1 = f0 n y p.2.1 ∧ p.2.2.2 = g y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = z ∧ q.2.2.1 = f0 n y q.2.1 ∧ q.2.2.2 = g y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2.2, hq.2.2.2⟩, star_phase]
          have e1 : ((z, (p.2.1, f0 n y p.2.1, g y p.2.1)) : Step3Space r L s n) = p := by
            ext <;> simp [hp.1, hp.2.1, hp.2.2.1]
          have e2 : ((z, (q.2.1, f0 n y q.2.1, g y q.2.1)) : Step3Space r L s n) = q := by
            ext <;> simp [hq.1, hq.2.1, hq.2.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, ?_, h1.2⟩ <;> rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, ?_, h1.1⟩ <;> rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp

lemma rho3Of_eq {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) :
    rho3Of g d = ((2 : ℂ) ^ (L * s) * ((2 : ℂ) ^ n) ^ (L * s))⁻¹ •
      ∑ y : Coord L s → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi3 g d y z) (star (psi3 g d y z)) := by
  unfold rho3Of
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block3_eq g d y z

lemma nsq_psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    nsq (psi3 g d y z) =
      ((Finset.univ.filter (fun b : Coord L s → Bool => f1 n y b = z)).card : ℝ) := by
  unfold nsq psi3
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
  · rw [Fintype.sum_prod_type, ← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (f0 n y b)]
    · rw [Finset.sum_eq_single (g y b)]
      · by_cases hP : f1 n y b = z
        · simp [hP, norm_phase]
        · simp [hP]
      · intro x _ hx; simp [hx]
      · simp
    · intro h _ hh
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma sum_nsq_psi3 {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) (y : Coord L s → ZMod (2 ^ n)) :
    ∑ z : ZMod (2 ^ (n - 1)), nsq (psi3 g d y z) = (2 : ℝ) ^ (L * s) := by
  simp_rw [nsq_psi3]
  have := Finset.card_eq_sum_card_fiberwise (f := f1 n y)
    (s := (Finset.univ : Finset (Coord L s → Bool))) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  have h2 : ((2 ^ (L * s) : ℕ) : ℝ) = ∑ z : ZMod (2 ^ (n - 1)),
      (((Finset.univ.filter (fun b : Coord L s → Bool => f1 n y b = z)).card : ℕ) : ℝ) := by
    rw [this]; push_cast; rfl
  push_cast at h2
  exact h2.symm


/-! ### Step-3 states are density operators -/

lemma rho3Of_density {r L s n : ℕ}
    (g : (Coord L s → ZMod (2 ^ n)) → (Coord L s → Bool) → Fin L → Fin (2 ^ r))
    (d : ZMod (2 ^ n)) : WildeQIT.IsDensityOperator (rho3Of g d) := by
  rw [rho3Of_eq]
  have hc : ((2 : ℂ) ^ (L * s) * ((2 : ℂ) ^ n) ^ (L * s))⁻¹ =
      ((((2 : ℝ) ^ (L * s) * ((2 : ℝ) ^ n) ^ (L * s))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  constructor
  · apply Matrix.PosSemidef.smul
    · exact Matrix.posSemidef_sum _ (fun y _ =>
        Matrix.posSemidef_sum _ (fun z _ => posSemidef_vecMulVec_self_star _))
    · exact Complex.zero_le_real.mpr (by positivity)
  · rw [Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [Matrix.trace_sum, trace_vecMulVec]
    have hz : ∀ (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))),
        psi3 g d y z ⬝ᵥ star (psi3 g d y z) = ((nsq (psi3 g d y z) : ℝ) : ℂ) := by
      intro y z
      rw [dotProduct_comm, star_dot_self']
      rfl
    simp_rw [hz]
    have hy : ∀ y : Coord L s → ZMod (2 ^ n),
        ∑ z : ZMod (2 ^ (n - 1)), ((nsq (psi3 g d y z) : ℝ) : ℂ) = ((2 : ℝ) ^ (L * s) : ℝ) := by
      intro y
      rw [← sum_nsq_psi3 g d y]
      push_cast; rfl
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp


/-! ### Computing the summaries from the digests is a channel -/

/-- Reconstructed summaries computed from a digest vector `q`. -/
def Rq (r ℓ : ℕ) {n L s : ℕ} (q : Coord L s → Fin (2 ^ (n - ℓ))) (b : Coord L s → Bool) :
    Fin L → Fin (2 ^ r) :=
  fun i => topBits r n
    (∑ t : Fin s, if b (i, t) then (((2 ^ ℓ * (q (i, t)).val : ℕ)) : ZMod (2 ^ n)) else 0)

lemma recon_eq_Rq (r ℓ : ℕ) {n L s : ℕ} (y : Coord L s → ZMod (2 ^ n)) (b : Coord L s → Bool) :
    reconSummary r ℓ y b = Rq r ℓ (digestVec (digestFamily ℓ n) y) b := rfl

/-- Kraus operator for the digest value `q`: compute the summaries from `q`, then discard `q`. -/
def Kq (r ℓ : ℕ) {n L s : ℕ} (q : Coord L s → Fin (2 ^ (n - ℓ))) :
    Matrix (Step3Space r L s n) (InSpace (Coord L s) (2 ^ (n - ℓ)) n) ℂ :=
  fun p' p => if p.1.1 = q ∧ p' = (p.1.2, (p.2.1, p.2.2, Rq r ℓ q p.2.1)) then 1 else 0

lemma Kq_complete (r ℓ n L s : ℕ) :
    ∑ q : Coord L s → Fin (2 ^ (n - ℓ)), (Kq r ℓ (n := n) q)ᴴ * Kq r ℓ (n := n) q = 1 := by
  ext p1 p2
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Kq, Matrix.one_apply]
  rw [Finset.sum_eq_single p1.1.1]
  · rw [Finset.sum_eq_single (p1.1.2, (p1.2.1, p1.2.2, Rq r ℓ p1.1.1 p1.2.1))]
    · by_cases h : p1 = p2
      · subst h; simp
      · simp only [true_and, if_true, star_one, one_mul]
        rw [if_neg h, if_neg]
        rintro ⟨h1, h2⟩
        apply h
        simp only [Prod.mk.injEq] at h2
        exact Prod.ext (Prod.ext h1.symm h2.1) (Prod.ext h2.2.1 h2.2.2.1)
    · intro p' _ hp'
      simp [hp']
    · simp
  · intro q _ hq
    refine Finset.sum_eq_zero (fun p' _ => ?_)
    have : ¬ (p1.1.1 = q) := fun h => hq h.symm
    simp [this]
  · simp

/-- The channel `Λ(X) = Σ_q K_q X K_q†`. -/
noncomputable def Lam (r ℓ : ℕ) {n L s : ℕ}
    (X : Matrix (InSpace (Coord L s) (2 ^ (n - ℓ)) n) (InSpace (Coord L s) (2 ^ (n - ℓ)) n) ℂ) :
    Matrix (Step3Space r L s n) (Step3Space r L s n) ℂ :=
  ∑ q : Coord L s → Fin (2 ^ (n - ℓ)), Kq r ℓ q * X * (Kq r ℓ q)ᴴ

lemma conj_vecMulVec {m k : Type} [Fintype m] [Fintype k] (A : Matrix m k ℂ) (u : k → ℂ) :
    A * vecMulVec u (star u) * Aᴴ = vecMulVec (A *ᵥ u) (star (A *ᵥ u)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  ring

lemma Kq_mulVec_psi (r ℓ : ℕ) {n L s : ℕ} (d : ZMod (2 ^ n))
    (q : Coord L s → Fin (2 ^ (n - ℓ))) (y : Coord L s → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    Kq r ℓ q *ᵥ psi (digestFamily ℓ n) d y z =
      if q = digestVec (digestFamily ℓ n) y then
        psi3 (fun y b => reconSummary r ℓ y b) d y z else 0 := by
  funext p'
  simp only [mulVec, dotProduct, Kq]
  rw [Finset.sum_eq_single ((q, p'.1), (p'.2.1, p'.2.2.1))]
  · by_cases hR : p'.2.2.2 = Rq r ℓ q p'.2.1
    · have hp' : p' = (p'.1, (p'.2.1, p'.2.2.1, Rq r ℓ q p'.2.1)) := by
        ext <;> simp [hR]
      rw [if_pos ⟨rfl, hp'⟩, one_mul]
      unfold psi psi3
      by_cases hq : q = digestVec (digestFamily ℓ n) y
      · rw [if_pos hq]
        subst hq
        simp only [Prod.mk.injEq, true_and]
        rw [← recon_eq_Rq] at hR
        by_cases hc : p'.1 = z ∧ p'.2.2.1 = f0 n y p'.2.1 ∧ f1 n y p'.2.1 = z
        · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hR, hc.2.2⟩]
        · rw [if_neg hc, if_neg]
          rintro ⟨h1, h2, -, h4⟩
          exact hc ⟨h1, h2, h4⟩
      · rw [if_neg hq, if_neg]
        · rfl
        · rintro ⟨h1, -⟩
          exact hq (congrArg Prod.fst h1)
    · rw [if_neg, zero_mul]
      · by_cases hq : q = digestVec (digestFamily ℓ n) y
        · rw [if_pos hq]
          unfold psi3
          rw [if_neg]
          rintro ⟨-, -, h3, -⟩
          apply hR
          rw [h3]
          show reconSummary r ℓ y p'.2.1 = _
          rw [recon_eq_Rq, hq]
        · rw [if_neg hq]; rfl
      · rintro ⟨-, h2⟩
        apply hR
        rw [h2]
  · intro p _ hp
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hp
    rw [h2]
    ext <;> simp [h1]
  · simp

lemma card_coord (L s : ℕ) : Fintype.card (Coord L s) = L * s := by
  simp [Coord]

lemma Lam_rho (r ℓ : ℕ) {n L s : ℕ} (d : ZMod (2 ^ n)) :
    Lam r ℓ (rho (digestFamily ℓ n (ι := Coord L s)) d) = rho3hat r ℓ d := by
  unfold Lam rho3hat
  rw [rho_eq, rho3Of_eq, card_coord]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, conj_vecMulVec]
  rw [← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp_rw [Kq_mulVec_psi]
  rw [Finset.sum_eq_single (digestVec (digestFamily ℓ n) y)]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- The pull-back of a POVM on the Step-3 system through the channel `Λ`. -/
noncomputable def pullback (r ℓ : ℕ) {n L s : ℕ} {U : Type} [Fintype U]
    (P : POVM U (Step3Space r L s n)) : POVM U (InSpace (Coord L s) (2 ^ (n - ℓ)) n) where
  op u := ∑ q : Coord L s → Fin (2 ^ (n - ℓ)), (Kq r ℓ q)ᴴ * P.op u * Kq r ℓ q
  positive u := Matrix.posSemidef_sum _ (fun q _ => (P.positive u).conjTranspose_mul_mul_same _)
  complete := by
    rw [Finset.sum_comm]
    have : ∀ q : Coord L s → Fin (2 ^ (n - ℓ)),
        ∑ u, (Kq r ℓ (n := n) q)ᴴ * P.op u * Kq r ℓ q = (Kq r ℓ (n := n) q)ᴴ * Kq r ℓ q := by
      intro q
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, P.complete, Matrix.mul_one]
    simp_rw [this]
    exact Kq_complete r ℓ n L s

lemma prob_Lam (r ℓ : ℕ) {n L s : ℕ} {U : Type} [Fintype U] (P : POVM U (Step3Space r L s n))
    (X : Matrix (InSpace (Coord L s) (2 ^ (n - ℓ)) n) (InSpace (Coord L s) (2 ^ (n - ℓ)) n) ℂ)
    (A : U → Prop) :
    P.prob (Lam r ℓ X) A = (pullback r ℓ P).prob X A := by
  unfold POVM.prob pullback Lam
  simp only
  refine Finset.sum_congr rfl (fun u _ => ?_)
  congr 1
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma advantage_Lam (r ℓ : ℕ) {n L s : ℕ} {U : Type} [Fintype U]
    (P : POVM U (Step3Space r L s n))
    (X Y : Matrix (InSpace (Coord L s) (2 ^ (n - ℓ)) n) (InSpace (Coord L s) (2 ^ (n - ℓ)) n) ℂ) :
    advantage P (Lam r ℓ X) (Lam r ℓ Y) = advantage (pullback r ℓ P) X Y := by
  unfold advantage
  simp only [prob_Lam]


/-! ### The numerical bound -/

lemma numerics (n L s : ℕ) (c : ℝ) (hn : 1 ≤ n) (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) :
    2 * (((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (digestShift n) / (2 : ℝ) ^ n) +
      ((L * s : ℕ) : ℝ) * Real.sqrt (((2 ^ (n - digestShift n) : ℕ) : ℝ) / 2 ^ n) ≤
    4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 3) := by
  set ℓ := digestShift n with hℓdef
  have h3a : 3 * ℓ ≤ 2 * n := by rw [hℓdef]; unfold digestShift; omega
  have h3b : 2 * n ≤ 3 * ℓ + 2 := by rw [hℓdef]; unfold digestShift; omega
  have hℓn : ℓ ≤ n := by omega
  set m : ℝ := ((L * s : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  -- n^{c+1} ≥ 1
  have hnc : (1 : ℝ) ≤ (n : ℝ) ^ (c + 1) := by
    rw [Real.rpow_add_one hn0]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ c := le_trans (one_le_pow₀ (by norm_num)) hs
    nlinarith
  set t : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 3) with ht
  have ht0 : 0 < t := by positivity
  -- 2^ℓ / 2^n ≤ t
  have hA : (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n ≤ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num), ht]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (3 : ℝ) * ℓ ≤ 2 * n := by exact_mod_cast h3a
    linarith
  -- √(2^(n-ℓ)/2^n) ≤ 2 t
  have hB : Real.sqrt (((2 ^ (n - ℓ) : ℕ) : ℝ) / 2 ^ n) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 : (((2 ^ (n - ℓ) : ℕ) : ℝ) / 2 ^ n) = (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have : (2 : ℝ) ^ n = 2 ^ (n - ℓ) * 2 ^ ℓ := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      push_cast
      field_simp
    have e2 : (2 * t) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) - 2 * n / 3) := by
      rw [ht, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num),
        Real.rpow_sub (by norm_num), Real.rpow_two]
      have : (2 : ℝ) ^ (2 * (n : ℝ) / 3) = ((2 : ℝ) ^ (-(n : ℝ) / 3 * ((2 : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]
        congr 1
        push_cast
        ring
      rw [this]
      field_simp
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (2 : ℝ) * n ≤ 3 * ℓ + 2 := by exact_mod_cast h3b
    linarith
  -- assemble
  have h1 : m * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n ≤ m * (n : ℝ) ^ (c + 1) * t := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : m * Real.sqrt (((2 ^ (n - ℓ) : ℕ) : ℝ) / 2 ^ n) ≤ m * (n : ℝ) ^ (c + 1) * (2 * t) := by
    calc m * Real.sqrt (((2 ^ (n - ℓ) : ℕ) : ℝ) / 2 ^ n) ≤ m * (2 * t) :=
          mul_le_mul_of_nonneg_left hB hm0
      _ = m * 1 * (2 * t) := by ring
      _ ≤ m * (n : ℝ) ^ (c + 1) * (2 * t) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnc hm0
  nlinarith [h1, h2]

/-- One term of the maximum defining the advantage is at most the advantage. -/
lemma term_le_advantage {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E] (P : POVM Ω E)
    (ρ σ : Matrix E E ℂ) (Φ : Ω → Bool) :
    |P.prob ρ (fun u => Φ u = true) - P.prob σ (fun u => Φ u = true)| ≤ advantage P ρ σ := by
  classical
  unfold advantage
  exact Finset.le_sup' (fun Φ : Ω → Bool =>
    |P.prob ρ (fun u => Φ u = true) - P.prob σ (fun u => Φ u = true)|) (Finset.mem_univ Φ)

end C22

/-- **Corollary 2.2** (arXiv:2609.40062v1, p. 5). Let `n ≥ 1`, `N = 2^n`, and split the
`m = L·s` samples into `L` blocks of `s` coordinates with `r`-bit summaries, `2^r ≤ n` and
`2^s ≤ n^c` (Simon's `r = log n`, `s = c log n`). Let `d₀, d₁ ∈ Z_N` have least-significant
bit `0` and `1`. One run of Simon's algorithm acts, after Step 3, only on the Step-3 state
`ρ^{(3)}_d`; for every continuation (Steps 4-7, or any other quantum algorithm with a finite
output set such as `{restart, 0, 1}`), modelled as a POVM `P` on the Step-3 system, the
distinguishing advantage between `d₀` and `d₁` is at most
`4 m n^{c+1} 2^{−n/3}` — a polynomial in `n` times `2^{−n/3}` when `m = k n^{c+1}`. -/
theorem solution (n L s r : ℕ) (c : ℝ) (hn : 1 ≤ n) (hr : 2 ^ r ≤ n)
    (hs : (2 : ℝ) ^ s ≤ (n : ℝ) ^ c) (d₀ d₁ : ZMod (2 ^ n))
    (hd₀ : d₀.val % 2 = 0) (hd₁ : d₁.val % 2 = 1)
    {U : Type} [Fintype U] (P : POVM U (Step3Space r L s n)) :
    advantage P (rho3 r d₀) (rho3 r d₁) ≤
      4 * ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ (-(n : ℝ) / 3) := by
  classical
  set ℓ := digestShift n with hℓdef
  have hℓ : ℓ ≤ n := by rw [hℓdef]; unfold digestShift; omega
  set B45 := ((L * s : ℕ) : ℝ) * (n : ℝ) ^ (c + 1) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n with hB45
  set B21 := ((L * s : ℕ) : ℝ) * Real.sqrt (((2 ^ (n - ℓ) : ℕ) : ℝ) / 2 ^ n) with hB21
  have h45 : ∀ d, advantage P (rho3 r d) (rho3hat r ℓ d) ≤ B45 := fun d =>
    (DCPFourierNoGo.lemma_3_2 _ _ (C22.rho3Of_density _ d) (C22.rho3Of_density _ d) P).trans
      (DCPFourierNoGo.claim_4_5 n L s r ℓ c hn hℓ hr hs d)
  have hmid : advantage P (rho3hat r ℓ d₀) (rho3hat r ℓ d₁) ≤ B21 := by
    rw [← C22.Lam_rho, ← C22.Lam_rho, C22.advantage_Lam]
    have := DCPFourierNoGo.theorem_2_1 n (2 ^ (n - ℓ)) hn (digestFamily ℓ n (ι := Coord L s))
      d₀ d₁ hd₀ hd₁ (C22.pullback r ℓ P)
    rw [C22.card_coord] at this
    rw [hB21]
    exact_mod_cast this
  have hall : advantage P (rho3 r d₀) (rho3 r d₁) ≤ B45 + B21 + B45 := by
    unfold advantage
    apply Finset.sup'_le
    intro Φ _
    have e1 := C22.term_le_advantage P (rho3 r d₀) (rho3hat r ℓ d₀) Φ
    have e2 := C22.term_le_advantage P (rho3hat r ℓ d₀) (rho3hat r ℓ d₁) Φ
    have e3 := C22.term_le_advantage P (rho3 r d₁) (rho3hat r ℓ d₁) Φ
    set a := P.prob (rho3 r d₀) (fun u => Φ u = true)
    set a' := P.prob (rho3hat r ℓ d₀) (fun u => Φ u = true)
    set b' := P.prob (rho3hat r ℓ d₁) (fun u => Φ u = true)
    set b := P.prob (rho3 r d₁) (fun u => Φ u = true)
    calc |a - b| = |(a - a') + (a' - b') - (b - b')| := by ring_nf
      _ ≤ |a - a'| + |a' - b'| + |b - b'| := by
          refine (abs_sub _ _).trans ?_
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ B45 + B21 + B45 := by
          have := h45 d₀
          have := h45 d₁
          linarith
  refine hall.trans ?_
  have := C22.numerics n L s c hn hs
  rw [← hℓdef] at this
  linarith
