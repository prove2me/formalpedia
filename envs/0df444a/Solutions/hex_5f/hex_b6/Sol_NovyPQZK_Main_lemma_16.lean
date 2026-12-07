-- Prove2me | solution 1 for NovyPQZK.Main.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:27:47.17982+00:00
-- url     : https://prove2.me/submissions/4e0a42fe-8377-402c-8b3b-e51e21cc1c0f

import Mathlib
import Definitions.hex_d5.hex_22.Def_NovyPQZK_Main_Quantum

set_option autoImplicit false

namespace WatCore
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma adj (M : Matrix ι ι ℂ) (u y : ι → ℂ) : star (M *ᵥ u) ⬝ᵥ y = star u ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [star_mulVec, dotProduct_mulVec]

lemma normsq (y : ι → ℂ) : star y ⬝ᵥ y = ((∑ z, ‖y z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl; intro z _
  exact Complex.conj_mul' (y z)

theorem core (Q P0 P1 Pi0 : Matrix ι ι ℂ) (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (hP : P0 + P1 = 1) (hP0h : P0ᴴ = P0) (hP0i : P0 * P0 = P0)
    (hsplit : ∀ (y : ι → ℂ) (z : ι), ‖(P0 *ᵥ y) z‖ ^ 2 + ‖(P1 *ᵥ y) z‖ ^ 2 = ‖y z‖ ^ 2)
    (T : ι → Prop) [DecidablePred T]
    (hPi : ∀ (x : ι → ℂ) (z : ι), (Pi0 *ᵥ x) z = if T z then x z else 0)
    (inp : (κ → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hinp0 : ∀ ψ z, ¬ T z → inp ψ z = 0)
    (hbasis : ∀ z, T z → ∃ φ, ∀ x : ι → ℂ, star (inp φ) ⬝ᵥ x = x z)
    (hhalf : ∀ ψ : κ → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 →
      (∑ z, ‖((P0 * Q) *ᵥ inp ψ) z‖ ^ 2 = 1 / 2) ∧ (∑ z, ‖((P1 * Q) *ᵥ inp ψ) z‖ ^ 2 = 1 / 2))
    (ψ : κ → ℂ) :
    (Q * ((2 : ℂ) • Pi0 - 1) * Qᴴ) *ᵥ ((P0 * Q) *ᵥ inp ψ) = (P1 * Q) *ᵥ inp ψ := by
  have hQQ : Q * Qᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hQ; rwa [Matrix.star_eq_conjTranspose] at this
  have hQQ' : Qᴴ * Q = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hQ; rwa [Matrix.star_eq_conjTranspose] at this
  -- the sesquilinear defect
  let f : (κ → ℂ) → (κ → ℂ) → ℂ := fun φ ψ =>
    star ((P0 * Q) *ᵥ inp φ) ⬝ᵥ ((P0 * Q) *ᵥ inp ψ) - (1 / 2 : ℂ) * (star (inp φ) ⬝ᵥ inp ψ)
  have fadd1 : ∀ a b c, f (a + b) c = f a c + f b c := by
    intro a b c; simp only [f, map_add, mulVec_add, star_add, add_dotProduct]; ring
  have fadd2 : ∀ a b c, f a (b + c) = f a b + f a c := by
    intro a b c; simp only [f, map_add, mulVec_add, dotProduct_add]; ring
  have fsmul1 : ∀ (t : ℂ) a b, f (t • a) b = star t * f a b := by
    intro t a b; simp only [f, map_smul, mulVec_smul, star_smul, smul_dotProduct, smul_eq_mul]; ring
  have fsmul2 : ∀ (t : ℂ) a b, f a (t • b) = t * f a b := by
    intro t a b; simp only [f, map_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  -- diagonal vanishing
  have fdiag : ∀ φ, f φ φ = 0 := by
    intro φ
    by_cases hN : ∑ i, ‖φ i‖ ^ 2 = 0
    · have h0 : φ = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖φ i‖)).mp hN i (Finset.mem_univ _)
        simpa using this
      subst h0; simp [f]
    · have hpos : 0 < ∑ i, ‖φ i‖ ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Ne.symm hN)
      set c : ℝ := Real.sqrt (∑ i, ‖φ i‖ ^ 2) with hc
      have hcpos : 0 < c := Real.sqrt_pos.mpr hpos
      set φ' : κ → ℂ := ((c⁻¹ : ℝ) : ℂ) • φ with hφ'
      have hunit : ∑ i, ‖φ' i‖ ^ 2 = 1 := by
        simp only [φ', Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hcpos, ← Finset.mul_sum, inv_pow, hc, Real.sq_sqrt hpos.le]
        field_simp
        rw [sq_abs, Real.sq_sqrt hpos.le]
      obtain ⟨h0, h1⟩ := hhalf φ' hunit
      have hv : star (inp φ') ⬝ᵥ inp φ' = 1 := by
        have e1 : star (inp φ') ⬝ᵥ inp φ' = star (Q *ᵥ inp φ') ⬝ᵥ (Q *ᵥ inp φ') := by
          rw [adj, mulVec_mulVec, hQQ', one_mulVec]
        rw [e1, normsq]
        have : ∑ z, ‖(Q *ᵥ inp φ') z‖ ^ 2 = 1 := by
          rw [← Finset.sum_congr rfl (fun z _ => hsplit (Q *ᵥ inp φ') z), Finset.sum_add_distrib]
          simp only [mulVec_mulVec] at *
          rw [h0, h1]; norm_num
        rw [this]; simp
      have hf' : f φ' φ' = 0 := by
        simp only [f]; rw [normsq, h0, hv]; push_cast; ring
      have hφ : φ = ((c : ℝ) : ℂ) • φ' := by
        rw [hφ', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one, one_smul]
      rw [hφ, fsmul1, fsmul2, hf']; ring
  -- polarization
  have fzero : ∀ φ ψ, f φ ψ = 0 := by
    intro φ ψ
    have e1 := fdiag (φ + ψ)
    have e2 := fdiag (φ + Complex.I • ψ)
    rw [fadd1, fadd2, fadd2, fdiag φ, fdiag ψ] at e1
    rw [fadd1, fadd2, fadd2, fsmul1, fsmul2, fsmul1, fsmul2, fdiag φ, fdiag ψ] at e2
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    rw [hI] at e2
    have : Complex.I * (2 * f φ ψ) = 0 := by linear_combination e2 + Complex.I * e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h Complex.I_ne_zero
    · linear_combination h / 2
  -- the projected vector
  set v := inp ψ with hv
  set y := (P0 * Q) *ᵥ v with hy
  set w := Qᴴ *ᵥ y with hw
  have hPiw : Pi0 *ᵥ w = (1 / 2 : ℂ) • v := by
    funext z
    rw [hPi]
    split_ifs with hz
    · obtain ⟨φ, hφ⟩ := hbasis z hz
      have := fzero φ ψ
      simp only [f] at this
      rw [Pi.smul_apply, smul_eq_mul, ← hφ w, ← hφ v]
      rw [hw, ← adj, hy]
      -- star (Q φ) ⬝ (P0 Q v) = star (P0 Q φ) ⬝ (P0 Q v)
      have e : ∀ u x : ι → ℂ, star (Q *ᵥ u) ⬝ᵥ (P0 *ᵥ x) = star (P0 *ᵥ (Q *ᵥ u)) ⬝ᵥ (P0 *ᵥ x) := by
        intro u x
        have hx : P0 *ᵥ (P0 *ᵥ x) = P0 *ᵥ x := by rw [mulVec_mulVec, hP0i]
        conv_lhs => rw [← hx]
        rw [adj P0, hP0h]
      simp only [← mulVec_mulVec] at this ⊢
      rw [e]; linear_combination this
    · rw [Pi.smul_apply, hv, hinp0 ψ z hz, smul_zero]
  have hP1 : P1 = 1 - P0 := by rw [← hP]; abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hw, sub_mulVec, smul_mulVec, hPiw, one_mulVec, smul_smul]
  rw [mulVec_sub, hw, mulVec_mulVec, hQQ, one_mulVec, hy, hP1, sub_mul, one_mul, sub_mulVec]
  norm_num

section inst
open NovyPQZK.Main QAlgorithms

lemma ext_parts {a k : ℕ} (z z' : Qubits (a + k)) (h1 : fstPart z = fstPart z')
    (h2 : sndPart z = sndPart z') : z = z' := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congr_fun h1 j
  · exact congr_fun h2 j

noncomputable def inpL (a k : ℕ) : (Qubits a → ℂ) →ₗ[ℂ] (Qubits (a + k) → ℂ) where
  toFun ψ z := ψ (fstPart z) * if sndPart z = (fun _ => false) then 1 else 0
  map_add' ψ φ := by funext z; simp only [Pi.add_apply]; ring
  map_smul' t ψ := by funext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma diag_mulVec {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] (f : ι → α) (b : α)
    (x : ι → ℂ) (z : ι) : (diagProj f b *ᵥ x) z = if f z = b then x z else 0 := by
  unfold diagProj
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem main (a k : ℕ) (hak : 0 < a + k) (Q : Matrix (Qubits (a + k)) (Qubits (a + k)) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Qubits (a + k)) ℂ) :
    let proj : Bool → Matrix (Qubits (a + k)) (Qubits (a + k)) ℂ := fun b =>
      diagProj (fun z : Qubits (a + k) => z ⟨0, hak⟩) b
    let inp : (Qubits a → ℂ) → Qubits (a + k) → ℂ := fun ψ z =>
      ψ (fstPart z) * if sndPart z = (fun _ => false) then 1 else 0
    let p : Bool → (Qubits a → ℂ) → ℝ := fun b ψ => ∑ z, ‖((proj b * Q).mulVec (inp ψ)) z‖ ^ 2
    let ψb : Bool → (Qubits a → ℂ) → Qubits (a + k) → ℂ := fun b ψ z =>
      ((proj b * Q).mulVec (inp ψ)) z / ((Real.sqrt (p b ψ) : ℝ) : ℂ)
    let UWat : Matrix (Qubits (a + k)) (Qubits (a + k)) ℂ :=
      Q * ((2 : ℂ) • diagProj (fun z : Qubits (a + k) => decide (sndPart z = fun _ => false)) true - 1) * Qᴴ
    (∀ ψ : Qubits a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → p false ψ = 1 / 2 ∧ p true ψ = 1 / 2) →
      ∀ ψ : Qubits a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ψb true ψ = UWat.mulVec (ψb false ψ) := by
  intro proj inp p ψb UWat hh ψ hψ
  have hinp : ∀ φ, inp φ = inpL a k φ := fun φ => rfl
  set P0 := proj false with hP0d
  set P1 := proj true with hP1d
  set Pi0 := diagProj (fun z : Qubits (a + k) => decide (sndPart z = fun _ => false)) true with hPi0d
  have hP : P0 + P1 = 1 := by
    ext z z'
    simp only [hP0d, hP1d, proj, diagProj, diagonal_add, Matrix.one_apply, diagonal_apply]
    by_cases h : z = z'
    · subst h; simp only [if_true]; rcases Bool.eq_false_or_eq_true (z ⟨0, hak⟩) with hb | hb <;> simp [hb]
    · simp [h]
  have hP0h : P0ᴴ = P0 := by
    simp only [hP0d, proj, diagProj, diagonal_conjTranspose]
    congr 1; funext z; split_ifs <;> simp_all
  have hP0i : P0 * P0 = P0 := by
    simp only [hP0d, proj, diagProj, diagonal_mul_diagonal]
    congr 1; funext z; split_ifs <;> simp_all
  have hsplit : ∀ (y : Qubits (a + k) → ℂ) (z : Qubits (a + k)),
      ‖(P0 *ᵥ y) z‖ ^ 2 + ‖(P1 *ᵥ y) z‖ ^ 2 = ‖y z‖ ^ 2 := by
    intro y z
    simp only [hP0d, hP1d, proj, diag_mulVec]
    rcases Bool.eq_false_or_eq_true (z ⟨0, hak⟩) with hb | hb <;> simp [hb]
  have hPi : ∀ (x : Qubits (a + k) → ℂ) (z : Qubits (a + k)),
      (Pi0 *ᵥ x) z = if sndPart z = (fun _ => false) then x z else 0 := by
    intro x z
    simp only [hPi0d, diag_mulVec, decide_eq_true_eq]
  have hinp0 : ∀ ψ z, ¬ (sndPart z = fun _ => false) → inpL a k ψ z = 0 := by
    intro ψ z hz
    show ψ (fstPart z) * (if sndPart z = (fun _ => false) then 1 else 0) = 0
    simp [hz]
  have hbasis : ∀ z, (sndPart z = fun _ => false) →
      ∃ φ, ∀ x : Qubits (a + k) → ℂ, star (inpL a k φ) ⬝ᵥ x = x z := by
    intro z hz
    refine ⟨fun i => if i = fstPart z then 1 else 0, fun x => ?_⟩
    have hval : ∀ z', inpL a k (fun i => if i = fstPart z then 1 else 0) z' = if z' = z then 1 else 0 := by
      intro z'
      show (if fstPart z' = fstPart z then (1 : ℂ) else 0) * (if sndPart z' = (fun _ => false) then 1 else 0) = _
      by_cases h : z' = z
      · subst h; simp [hz]
      · simp only [h, if_false]
        by_cases h1 : fstPart z' = fstPart z
        · have h2 : ¬ sndPart z' = (fun _ => false) := by
            intro h2; exact h (ext_parts z' z h1 (h2.trans hz.symm))
          simp [h2]
        · simp [h1]
    simp only [dotProduct, Pi.star_apply, hval]
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hhalf : ∀ ψ : Qubits a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 →
      (∑ z, ‖((P0 * Q) *ᵥ inpL a k ψ) z‖ ^ 2 = 1 / 2) ∧ (∑ z, ‖((P1 * Q) *ᵥ inpL a k ψ) z‖ ^ 2 = 1 / 2) :=
    fun ψ h => hh ψ h
  have hc := core Q P0 P1 Pi0 hQ hP hP0h hP0i hsplit (fun z => sndPart z = fun _ => false) hPi
    (inpL a k) hinp0 hbasis hhalf ψ
  obtain ⟨h0, h1⟩ := hh ψ hψ
  funext z
  simp only [ψb, UWat]
  rw [show p false ψ = 1 / 2 from h0, show p true ψ = 1 / 2 from h1]
  have hfun : (fun z => ((proj false * Q) *ᵥ inp ψ) z / ((Real.sqrt (1 / 2) : ℝ) : ℂ)) =
      ((Real.sqrt (1 / 2) : ℝ) : ℂ)⁻¹ • ((proj false * Q) *ᵥ inp ψ) := by
    funext z; simp [div_eq_inv_mul]
  rw [hfun, mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rw [hinp]
  exact (congr_fun hc z).symm

end inst

end WatCore

open NovyPQZK.Main QAlgorithms in
open scoped Matrix in
theorem solution (a k : ℕ) (hak : 0 < a + k) (Q : Matrix (Qubits (a + k)) (Qubits (a + k)) ℂ)
    (hQ : Q ∈ Matrix.unitaryGroup (Qubits (a + k)) ℂ) :
    let proj : Bool → Matrix (Qubits (a + k)) (Qubits (a + k)) ℂ := fun b =>
      diagProj (fun z : Qubits (a + k) => z ⟨0, hak⟩) b
    let inp : (Qubits a → ℂ) → Qubits (a + k) → ℂ := fun ψ z =>
      ψ (fstPart z) * if sndPart z = (fun _ => false) then 1 else 0
    let p : Bool → (Qubits a → ℂ) → ℝ := fun b ψ => ∑ z, ‖((proj b * Q).mulVec (inp ψ)) z‖ ^ 2
    let ψb : Bool → (Qubits a → ℂ) → Qubits (a + k) → ℂ := fun b ψ z =>
      ((proj b * Q).mulVec (inp ψ)) z / ((Real.sqrt (p b ψ) : ℝ) : ℂ)
    let UWat : Matrix (Qubits (a + k)) (Qubits (a + k)) ℂ :=
      Q * ((2 : ℂ) • diagProj (fun z : Qubits (a + k) => decide (sndPart z = fun _ => false)) true - 1) * Qᴴ
    (∀ ψ : Qubits a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → p false ψ = 1 / 2 ∧ p true ψ = 1 / 2) →
      ∀ ψ : Qubits a → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ψb true ψ = UWat.mulVec (ψb false ψ) :=
  WatCore.main a k hak Q hQ
