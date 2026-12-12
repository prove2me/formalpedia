-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.root_energy_per_query
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:29:13.578957+00:00
-- url     : https://prove2.me/submissions/266aa2e3-281a-4795-8c64-9d67852d2002

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Theorems.hex_52.hex_b2.Thm_ScalablePassiveQRAM_Device_quantum_boundary_energy

open Matrix ScalablePassiveQRAM.Device
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

noncomputable section
set_option synthInstance.maxSize 10000

namespace RootEnergy

local instance (priority := low) (a : Type) : DecidableEq a := Classical.decEq a
local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

variable {n : ℕ}

private def onsite (Δ : ℝ) (q : Qubit n) (b : Bool) : ℝ :=
  if b then Δ * pinningWeight q else 0

private def pinEnergy (Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) (i : Sector n) : ℝ :=
  ∑ q ∈ S, onsite Δ q (assemble n i.1 i.2 D q)

private theorem number_entry (q : Qubit n) (u v : Basis n) :
    number q u v = if u = v then (if u q then 1 else 0) else 0 := by
  by_cases huv : u = v
  · subst v
    cases h : u q <;> simp [number, onQubit, outer, ket, h]
  · by_cases hq : u q = v q
    · have hrest : ¬ (∀ r, r ≠ q → u r = v r) := fun h => huv <|
        funext fun r => if h' : r = q then h' ▸ hq else h r h'
      simp only [number, onQubit, if_neg hrest, if_neg huv]
    · cases hu : u q <;> cases hv : v q <;> simp_all [number, onQubit, outer, ket]

private theorem assemble_injective (D : Database n) :
    Function.Injective (fun i : Sector n => assemble n i.1 i.2 D) := by
  intro i j h
  exact Prod.ext (funext fun q => congrFun h (.inl q))
    (funext fun q => congrFun h (.inr (.inl q)))

private theorem pinning_diagonal (Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    sectorMatrix n D (∑ q ∈ S, (Δ * pinningWeight q : ℂ) • number q) =
      diagonal (fun i => (pinEnergy Δ D S i : ℂ)) := by
  ext i j
  simp only [sectorMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, number_entry]
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq, if_true, pinEnergy, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases assemble n i.1 i.2 D q <;> simp [onsite]
  · have h' : assemble n i.1 i.2 D ≠ assemble n j.1 j.2 D := fun e => h (assemble_injective D e)
    simp [h, h', diagonal_apply_ne]

private theorem interaction_zero (j : ℕ) (t : Transition n) : interaction n 0 j t = 0 := by
  simp [interaction, coupling]

private theorem interactions_zero (j : ℕ) (l : List (Transition n)) :
    (l.map (interaction n 0 j)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, interaction_zero, ih, add_zero]

private theorem list_sum_zero {a b : Type} [AddMonoid b] (l : List a) (f : a → b)
    (h : ∀ x, f x = 0) : (l.map f).sum = 0 := by
  simp [show f = fun _ => 0 from funext h, List.sum_replicate]

private theorem sector_zero (Δ : ℝ) (D : Database n) :
    sectorHamiltonian n 0 Δ D = diagonal (fun i => (pinEnergy Δ D Finset.univ i : ℂ)) := by
  unfold sectorHamiltonian physicalHamiltonian hamiltonian
  rw [list_sum_zero _ _ (fun j => interactions_zero j _), zero_add]
  exact pinning_diagonal Δ D Finset.univ

private theorem touch_zero (Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    touchHamiltonian n 0 Δ D S = diagonal (fun i => (pinEnergy Δ D S i : ℂ)) := by
  unfold touchHamiltonian
  rw [list_sum_zero _ _ (fun j => interactions_zero j _), zero_add]
  exact pinning_diagonal Δ D S

private theorem onsite_bounds {Δ : ℝ} (hΔ : 0 ≤ Δ) (q : Qubit n) (b : Bool) :
    0 ≤ onsite Δ q b ∧ onsite Δ q b ≤ 2 * Δ := by
  cases b
  · simp [onsite, hΔ]
  · have hw : 0 ≤ pinningWeight q ∧ pinningWeight q ≤ 2 := by
      rcases q with _ | (_ | _) | _
      · norm_num [pinningWeight]
      · rename_i carrier
        rcases carrier with ⟨j, v, s⟩
        by_cases h : s = 0 <;> simp [pinningWeight, h]
      · norm_num [pinningWeight]
      · norm_num [pinningWeight]
    simp only [onsite, if_true]
    exact ⟨mul_nonneg hΔ hw.1, (mul_le_mul_of_nonneg_left hw.2 hΔ).trans_eq (mul_comm Δ 2)⟩

private theorem pinEnergy_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n)
    (S : Finset (Qubit n)) (i : Sector n) : 0 ≤ pinEnergy Δ D S i :=
  Finset.sum_nonneg fun q _ => (onsite_bounds hΔ q _).1

private theorem pinEnergy_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n)
    (S : Finset (Qubit n)) (i : Sector n) : pinEnergy Δ D S i ≤ S.card * (2 * Δ) := by
  unfold pinEnergy
  calc
    _ ≤ ∑ _ ∈ S, 2 * Δ := Finset.sum_le_sum fun q _ => (onsite_bounds hΔ q _).2
    _ = _ := by simp [nsmul_eq_mul]

private theorem spectral_diagonal {a : Type} [Fintype a] [DecidableEq a] (d : a → ℂ) :
    spectralNorm (diagonal d) = ‖d‖ := by
  rw [ScalablePassiveQRAM.Device.spectralNorm, l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]

private theorem touch_norm_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n)
    (S : Finset (Qubit n)) : spectralNorm (touchHamiltonian n 0 Δ D S) ≤ S.card * (2 * Δ) := by
  rw [touch_zero, spectral_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simpa [Real.norm_of_nonneg (pinEnergy_nonneg hΔ D S i)] using pinEnergy_le hΔ D S i

private theorem touched_energy_le_norm {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n)
    (S : Finset (Qubit n)) (i : Sector n) :
    pinEnergy Δ D S i ≤ spectralNorm (touchHamiltonian n 0 Δ D S) := by
  rw [touch_zero, spectral_diagonal]
  simpa [Real.norm_of_nonneg (pinEnergy_nonneg hΔ D S i)] using
    norm_le_pi_norm (fun j : Sector n => (pinEnergy Δ D S j : ℂ)) i

set_option maxHeartbeats 800000 in
private theorem expected_zero (Δ : ℝ) (D : Database n) (X : Op (EnergyBasis n)) :
    expectedEnergy n 0 Δ D X =
      ∑ i : EnergyBasis n, pinEnergy Δ D Finset.univ i.2 * (X i i).re := by
  unfold expectedEnergy
  rw [sector_zero]
  simp only [trace, diag_apply, diagonal_mul, WildeQIT.partialTraceLeft, Matrix.of_apply,
    Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  calc
    (∑ b : Sector n, ∑ a : PortBasis n, pinEnergy Δ D Finset.univ b * (X (a,b) (a,b)).re) =
        ∑ a : PortBasis n, ∑ b : Sector n, pinEnergy Δ D Finset.univ b * (X (a,b) (a,b)).re :=
      Finset.sum_comm
    _ = _ := (Fintype.sum_prod_type (fun i : EnergyBasis n =>
      pinEnergy Δ D Finset.univ i.2 * (X i i).re)).symm

section DiagonalWeights

variable {a : Type} [Fintype a]

private def weights (X : Op a) : a → ℝ := fun i => (X i i).re

private def normalized (p : a → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

private def push (f : a → a) (p : a → ℝ) (j : a) : ℝ :=
  ∑ i, if f i = j then p i else 0

private theorem mean_push (f : a → a) (p g : a → ℝ) :
    ∑ j, g j * push f p j = ∑ i, g (f i) * p i := by
  simp only [push, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [eq_comm]

private theorem normalized_push {f : a → a} {p : a → ℝ} (h : normalized p) :
    normalized (push f p) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs <;> first | exact h.1 i | exact le_rfl
  · simpa [h.2] using mean_push f p (fun _ => 1)

private theorem normalized_density (X : Op a) (h : WildeQIT.IsDensityOperator X) :
    normalized (weights X) := by
  refine ⟨fun i => ?_, ?_⟩
  · exact (Complex.nonneg_iff.mp (h.1.diag_nonneg (i := i))).1
  · simp only [weights, ← Complex.re_sum]
    change X.trace.re = 1
    rw [h.2, Complex.one_re]

end DiagonalWeights

private def overwrite {q : Type} (S : Finset q) (c x : q → Bool) : q → Bool :=
  fun s => if s ∈ S then c s else x s

private theorem replace_diag {q : Type} [Fintype q] [DecidableEq q]
    (S : Finset q) (c : q → Bool) (X : Op (q → Bool)) (u : q → Bool) :
    replace S c X u u = ∑ v, if overwrite S c v = u then X v v else 0 := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have he (v : {s // s ∈ S} → Bool) (w : {s // s ∉ S} → Bool) :
      overwrite S c (e.symm (v,w)) = u ↔ (∀ s ∈ S, u s = c s) ∧ w = (e u).2 := by
    constructor
    · intro h
      exact ⟨fun s hs => by simpa [overwrite, hs] using (congrFun h s).symm,
        funext fun s => by simpa [overwrite, e, s.property] using congrFun h s.val⟩
    · rintro ⟨h, rfl⟩
      funext s
      by_cases hs : s ∈ S
      · simp [overwrite, hs, h s hs]
      · simp [overwrite, e, hs]
  simp_rw [he]
  by_cases h : ∀ s ∈ S, u s = c s
  · simp_rw [and_iff_right h]
    simp only [replace, and_self, if_pos h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · simp only [replace, and_self, h, false_and, if_false, Finset.sum_const_zero]

private def overwriteAux (S : Finset (Auxiliary n)) (c : AuxBasis n)
    (i : EnergyBasis n) : EnergyBasis n :=
  (i.1, i.2.1, overwrite S c i.2.2)

private theorem push_keep_left {a b : Type} [Fintype a] [Fintype b]
    (f : b → b) (p : a × b → ℝ) (i : a) (j : b) :
    push (fun x => (x.1, f x.2)) p (i,j) = push f (fun k => p (i,k)) j := by
  simp only [push, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · simp only [true_and]
  · intro k _ hk
    simp [hk]
  · simp

private theorem replace_push {q : Type} [Fintype q] [DecidableEq q]
    (S : Finset q) (c : q → Bool) (X : Op (q → Bool)) (u : q → Bool) :
    (replace S c X u u).re = push (overwrite S c) (weights X) u := by
  rw [replace_diag, Complex.re_sum]
  simp only [push, weights, apply_ite Complex.re, Complex.zero_re]
  refine Finset.sum_congr (Finset.ext fun x => by simp only [Finset.mem_univ]) ?_
  intro x _
  by_cases hx : overwrite S c x = u
  · simp only [if_pos hx]
  · simp only [if_neg hx]

set_option maxHeartbeats 800000 in
private theorem push_overwriteAux (S : Finset (Auxiliary n)) (c : AuxBasis n)
    (X : Op (EnergyBasis n)) (i : EnergyBasis n) :
    (replace S c (fun a b => X (i.1, (i.2.1, a)) (i.1, (i.2.1, b))) i.2.2 i.2.2).re =
      push (overwriteAux S c) (weights X) i := by
  let Xblock : Op (AuxBasis n) := fun a b => X (i.1, (i.2.1, a)) (i.1, (i.2.1, b))
  let p : AuxBasis n → ℝ := weights Xblock
  have h₀ : (replace S c Xblock i.2.2 i.2.2).re =
      @push (AuxBasis n) Pi.instFintype (overwrite S c) p i.2.2 :=
    replace_push S c Xblock i.2.2
  have hf : (Pi.instFintype : Fintype (AuxBasis n)) = auxBasisFintype n := Subsingleton.elim _ _
  have hp₁ : push (overwriteAux S c) (weights X) i =
      push (fun j : Sector n => (j.1, overwrite S c j.2))
        (fun j => weights X (i.1, j)) i.2 :=
    push_keep_left (fun j : Sector n => (j.1, overwrite S c j.2)) (weights X) i.1 i.2
  have hp₂ : push (fun j : Sector n => (j.1, overwrite S c j.2))
      (fun j => weights X (i.1, j)) i.2 = push (overwrite S c) p i.2.2 :=
    push_keep_left (overwrite S c) (fun j : Sector n => weights X (i.1,j)) i.2.1 i.2.2
  rw [hf] at h₀
  exact h₀.trans (hp₁.trans hp₂).symm

private theorem replace_instances {q : Type} (f₁ f₂ : Fintype q) (e₁ e₂ : DecidableEq q)
    (S : Finset q) (c : q → Bool) : @replace q f₁ e₁ S c = @replace q f₂ e₂ S c := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim e₁ e₂
  rfl

private def applyBits (n : ℕ) : RootOperation → EnergyBasis n → EnergyBasis n
  | .swap k => swapped n k
  | .prepare => overwriteAux (rootCarrier n 0) (startCarrier n)
  | .reset j => overwriteAux (rootCarrier n j) (fun _ => false)

private theorem swapped_involutive (k : ℕ) : Function.Involutive (swapped n k) := by
  rintro ⟨a, b, c⟩
  simp only [swapped, Prod.mk.injEq, and_true]
  constructor <;> funext q <;> by_cases h : q.1.val = k <;> simp [h]

private theorem boundary_push (op : RootOperation) (X : Op (EnergyBasis n)) :
    weights (boundaryMap n op X) = push (applyBits n op) (weights X) := by
  funext i
  cases op with
  | swap k =>
      change weights X (swapped n k i) = push (swapped n k) (weights X) i
      have h := swapped_involutive (n := n) k
      simp only [push, show ∀ x, swapped n k x = i ↔ x = swapped n k i from
        fun x => ⟨fun e => by rw [← e, h x], fun e => by rw [e, h i]⟩,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | prepare =>
      change (prepareCarrier n (fun a b => X (i.1,(i.2.1,a)) (i.1,(i.2.1,b))) i.2.2 i.2.2).re = _
      have h : prepareCarrier n = replace (rootCarrier n 0) (startCarrier n) := by
        unfold prepareCarrier
        exact replace_instances _ _ _ _ _ _
      rw [h]
      exact push_overwriteAux _ _ _ _
  | reset j =>
      unfold weights boundaryMap
      exact push_overwriteAux _ _ _ _

private theorem overwrite_support (R : Finset (Auxiliary n)) (c : AuxBasis n)
    (D : Database n) (i : EnergyBasis n) (q : Qubit n)
    (hq : q ∉ R.image (fun a => .inr (.inl a))) :
    assemble n (overwriteAux R c i).2.1 (overwriteAux R c i).2.2 D q =
      assemble n i.2.1 i.2.2 D q := by
  rcases q with port | (aux | mem)
  · rfl
  · have ha : aux ∉ R := fun h => hq (Finset.mem_image_of_mem _ h)
    simp only [overwriteAux, assemble, overwrite, if_neg ha]
  · rfl

private theorem outside_support (op : RootOperation) (D : Database n) (i : EnergyBasis n)
    (q : Qubit n) (hq : q ∉ rootSupport n op) :
    assemble n (applyBits n op i).2.1 (applyBits n op i).2.2 D q =
      assemble n i.2.1 i.2.2 D q := by
  cases op with
  | prepare => exact overwrite_support _ _ D i q hq
  | reset j => exact overwrite_support _ _ D i q hq
  | swap k =>
      rcases q with port | (aux | mem)
      · have hv : port.1.val ≠ k := by
          rintro h
          have hp : Sum.inl port = portQ n k port.2 := by
            simp only [portQ, Sum.inl.injEq]
            refine Prod.ext (Fin.ext ?_) rfl
            change port.1.val = k % (n + 1)
            rw [← h, Nat.mod_eq_of_lt port.1.isLt]
          apply hq
          rw [hp]
          cases port.2 <;> simp [rootSupport]
        simp only [applyBits, swapped, assemble, if_neg hv]
      · rfl
      · rfl

private theorem pinEnergy_split (Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) (i : Sector n) :
    pinEnergy Δ D Finset.univ i = pinEnergy Δ D S i + pinEnergy Δ D Sᶜ i := by
  exact (Finset.sum_add_sum_compl S _).symm

private theorem boundary_pointwise {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n)
    (op : RootOperation) (i : EnergyBasis n) :
    |pinEnergy Δ D Finset.univ (applyBits n op i).2 - pinEnergy Δ D Finset.univ i.2| ≤
      spectralNorm (touchHamiltonian n 0 Δ D (rootSupport n op)) := by
  let S := rootSupport n op
  have hcompl : pinEnergy Δ D Sᶜ (applyBits n op i).2 = pinEnergy Δ D Sᶜ i.2 := by
    unfold pinEnergy
    exact Finset.sum_congr rfl fun q hq => by rw [outside_support op D i q (Finset.mem_compl.mp hq)]
  rw [pinEnergy_split Δ D S, pinEnergy_split Δ D S, hcompl, add_sub_add_right_eq_sub]
  have hi₀ := pinEnergy_nonneg hΔ D S i.2
  have hf₀ := pinEnergy_nonneg hΔ D S (applyBits n op i).2
  have hi := touched_energy_le_norm hΔ D S i.2
  have hf := touched_energy_le_norm hΔ D S (applyBits n op i).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem boundary_delta {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n)
    (op : RootOperation) (X : Op (EnergyBasis n)) (hX : normalized (weights X)) :
    |expectedEnergy n 0 Δ D (boundaryMap n op X) - expectedEnergy n 0 Δ D X| ≤
      2 * spectralNorm (touchHamiltonian n 0 Δ D (rootSupport n op)) := by
  let f := applyBits n op
  let g : EnergyBasis n → ℝ := fun i => pinEnergy Δ D Finset.univ i.2
  let N := spectralNorm (touchHamiltonian n 0 Δ D (rootSupport n op))
  rw [expected_zero, expected_zero]
  change |(∑ i, g i * weights (boundaryMap n op X) i) - ∑ i, g i * weights X i| ≤ 2 * N
  rw [boundary_push, mean_push, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  have hbound : |∑ i, (g (f i) - g i) * weights X i| ≤ N := by
    calc
      _ ≤ ∑ i, |(g (f i) - g i) * weights X i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |g (f i) - g i| * weights X i := by
        simp only [abs_mul, abs_of_nonneg (hX.1 _)]
      _ ≤ ∑ i, N * weights X i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (boundary_pointwise hΔ D op i) (hX.1 i)
      _ = N := by rw [← Finset.mul_sum, hX.2, mul_one]
  linarith [abs_nonneg (∑ i, (g (f i) - g i) * weights X i)]

/-- The diagonal of a state is unchanged by a diagonal unitary, including in the presence of
an external reference. -/
private theorem diagonal_evolution (Δ : ℝ) (D : Database n) (t : ℝ) (X : Op (EnergyBasis n)) :
    weights (extend (conjugate (evolve (sectorHamiltonian n 0 Δ D) t)) X) = weights X := by
  let d : Sector n → ℂ := fun b => Complex.exp (-(t : ℂ) * Complex.I * (pinEnergy Δ D Finset.univ b : ℂ))
  have hU : evolve (sectorHamiltonian n 0 Δ D) t = diagonal d := by
    unfold evolve
    rw [sector_zero, ← diagonal_smul, exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp]
    change NormedSpace.exp _ = Complex.exp _
    rw [Complex.exp_eq_exp_ℂ]
    rfl
  have hunit (b : Sector n) : d b * star (d b) = 1 := by
    unfold d
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h : -(t : ℂ) * Complex.I * (pinEnergy Δ D Finset.univ b : ℂ) +
        star (-(t : ℂ) * Complex.I * (pinEnergy Δ D Finset.univ b : ℂ)) = 0 := by
      simp [Complex.conj_ofReal]
    rw [← Complex.star_def, h, Complex.exp_zero]
  funext i
  rw [hU]
  let Xblock : Op (Sector n) := fun a b => X (i.1,a) (i.1,b)
  change (((diagonal d * Xblock) * (diagonal d)ᴴ) i.2 i.2).re = (X i i).re
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  change (d i.2 * X (i.1,i.2) (i.1,i.2) * star (d i.2)).re = (X i i).re
  rw [mul_right_comm, hunit i.2, one_mul]

private theorem free_zero (Δ : ℝ) (D : Database n) (t : ℝ) (X : Op (EnergyBasis n)) :
    expectedEnergy n 0 Δ D (extend (conjugate (evolve (sectorHamiltonian n 0 Δ D) t)) X) =
      expectedEnergy n 0 Δ D X := by
  rw [expected_zero, expected_zero]
  change (∑ i, pinEnergy Δ D Finset.univ i.2 *
    weights (extend (conjugate (evolve (sectorHamiltonian n 0 Δ D) t)) X) i) =
      ∑ i, pinEnergy Δ D Finset.univ i.2 * weights X i
  rw [diagonal_evolution]

private theorem event_normalized (Δ : ℝ) (D : Database n) (e : QueryEvent) (X : Op (EnergyBasis n))
    (hX : normalized (weights X)) : normalized (weights (eventMap n 0 Δ D e X)) := by
  cases e with
  | free => simpa only [eventMap, diagonal_evolution] using hX
  | boundary op =>
      rw [eventMap, boundary_push]
      exact normalized_push hX

private theorem fold_normalized (Δ : ℝ) (D : Database n) (l : List QueryEvent) (X : Op (EnergyBasis n))
    (hX : normalized (weights X)) :
    normalized (weights (l.foldl (fun σ e => eventMap n 0 Δ D e σ) X)) := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih => exact ih _ (event_normalized Δ D e X hX)

private def eventBudget (n : ℕ) (Δ : ℝ) (D : Database n) : QueryEvent → ℝ
  | .boundary op => 2 * spectralNorm (touchHamiltonian n 0 Δ D (rootSupport n op))
  | .free => 0

private theorem map_indices {a b : Type} (l : List a) (g : a → b) :
    (List.finRange l.length).map (fun j => g l[j]) = l.map g := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem cost_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n) (X : Op (EnergyBasis n))
    (hX : WildeQIT.IsDensityOperator X) : boundaryCost n 0 Δ D X ≤ touchBudget n 0 Δ D := by
  unfold boundaryCost
  refine (List.sum_le_sum (g := fun j : Fin (events n).length => eventBudget n Δ D (events n)[j]) ?_).trans ?_
  · intro j _
    have hstep : energyState n (j.val + 1) 0 Δ D X =
        eventMap n 0 Δ D (events n)[j] (energyState n j.val 0 Δ D X) := by
      unfold energyState
      rw [List.take_succ_eq_append_getElem j.isLt, List.foldl_append]
      rfl
    rw [hstep]
    cases h : (events n)[j] with
    | free => exact le_rfl
    | boundary op =>
        exact boundary_delta hΔ D op _ (fold_normalized Δ D _ X (normalized_density X hX))
  · rw [map_indices]
    simp only [events, rootOperations, touchBudget, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eventBudget,
      add_zero, le_refl]

private theorem rootCarrier_card (l : ℕ) (hl : l ≤ length n) : (rootCarrier n l).card = 3 := by
  let carrier (s : Fin 3) : Auxiliary n := .inl ⟨⟨l, by omega⟩, (fun _ => false, s)⟩
  have hset : rootCarrier n l = Finset.univ.image carrier := by
    ext c
    simp only [rootCarrier, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, carrier]
    constructor
    · rintro h
      rcases c with ⟨⟨k, hk⟩, v, s⟩ | s
      · obtain ⟨h₁, h₂⟩ := h
        change k = l at h₁
        subst k
        subst v
        exact ⟨s, rfl⟩
      · contradiction
    · rintro ⟨s, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro s t h
    simpa [carrier] using h

private theorem support_swap_card (k : ℕ) : (rootSupport n (.swap k)).card = 2 := by
  unfold rootSupport
  rw [Finset.card_pair]
  simp [portQ]

private theorem support_prepare_card : (rootSupport n .prepare).card = 3 := by
  unfold rootSupport
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), rootCarrier_card _ (Nat.zero_le _)]

private theorem support_reset_card (l : ℕ) (hl : l ≤ length n) : (rootSupport n (.reset l)).card = 3 := by
  unfold rootSupport
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), rootCarrier_card _ hl]

private theorem jStar_zero (n : ℕ) : jStar n 0 = 0 := by
  have h (l : List ℕ) : (l.map (coupling n 0)).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih => simpa only [List.map_cons, List.foldl_cons, coupling, zero_div, zero_mul, max_self] using ih
  exact h _

private theorem budget_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) (D : Database n) :
    touchBudget n 0 Δ D ≤ (4*n+13)*(4*Δ+8*jStar n 0) := by
  unfold touchBudget
  refine (List.sum_le_sum (g := fun op => ((rootSupport n op).card : ℝ) * (4 * Δ)) ?_).trans ?_
  · intro op _
    linarith [touch_norm_le hΔ D (rootSupport n op)]
  · simp only [jStar_zero, mul_zero, add_zero, rootOperations, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      support_swap_card, support_prepare_card, support_reset_card 0 (Nat.zero_le _),
      support_reset_card _ le_rfl]
    simp
    ring_nf
    exact le_rfl

end RootEnergy

local instance root_energy_per_queryDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance root_energy_per_queryDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ)
    (D : Database n) (ρ : Op (EnergyBasis n)) (hρ : WildeQIT.IsDensityOperator ρ) :
    boundaryCost n Ω Δ D ρ ≤ touchBudget n Ω Δ D ∧
    touchBudget n Ω Δ D ≤ (4*n+13)*(4*Δ+8*jStar n Ω) ∧
    ∀ t : ℝ, expectedEnergy n Ω Δ D
      (extend (conjugate (evolve (sectorHamiltonian n Ω Δ D) t)) ρ) =
        expectedEnergy n Ω Δ D ρ := by
  rcases hΩ.eq_or_lt with rfl | hΩ'
  · exact ⟨RootEnergy.cost_zero hΔ D ρ hρ, RootEnergy.budget_zero hΔ D,
      fun t => RootEnergy.free_zero Δ D t ρ⟩
  · obtain ⟨_, _, hbudget, _, hcost, hfree⟩ := quantum_boundary_energy.1 n hn Ω Δ hΩ' hΔ D
    exact ⟨hcost ρ hρ, hbudget, fun t => hfree ρ t hρ⟩
