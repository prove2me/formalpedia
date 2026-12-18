-- Prove2me | solution 1 for ExplicitSuperadd.circuit_implementation
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:06:10.884019+00:00
-- url     : https://prove2.me/submissions/5f191406-0bb4-4747-8cfc-a1b43b8a5c00

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Definitions.hex_29.hex_8d.Def_ExplicitSuperadd_Circuit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace CIcl

variable {Q : ℕ} [NeZero Q]

lemma e_eq (y : ZMod Q) :
    Complex.exp (2 * Real.pi * Complex.I * (y.val : ℂ) / (Q : ℂ)) = ZMod.stdAddChar y := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma weylX_pow (m : ℕ) (u v : ZMod Q) :
    (weylX Q ^ m) u v = if u = v + (m : ZMod Q) then 1 else 0 := by
  induction m generalizing u v with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, weylX, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (v + 1)]
    · simp only [if_true]
      congr 1
      apply propext
      push_cast
      constructor <;> intro h <;> rw [h] <;> ring
    · intro w _ hw
      rw [if_neg (fun h => hw h)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h

lemma weylZ_pow (n : ℕ) :
    weylZ Q ^ n = Matrix.diagonal (fun x => (ZMod.stdAddChar x) ^ n) := by
  rw [weylZ, Matrix.diagonal_pow]
  congr 1
  funext x
  simp only [Pi.pow_apply]
  rw [e_eq]

lemma XZ_apply (m n : ℕ) (u v : ZMod Q) :
    (weylX Q ^ m * weylZ Q ^ n) u v =
      (if u = v + (m : ZMod Q) then 1 else 0) * ZMod.stdAddChar ((n : ZMod Q) * v) := by
  rw [weylZ_pow, Matrix.mul_diagonal, weylX_pow]
  congr 1
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

lemma pauli2_apply (a b x y : ZMod Q × ZMod Q) :
    pauli2 Q a b x y = (if x.1 = y.1 + a.1 ∧ x.2 = y.2 + a.2 then 1 else 0) *
      ZMod.stdAddChar (b.1 * y.1 + b.2 * y.2) := by
  simp only [pauli2, XZ_apply, ZMod.natCast_zmod_val, AddChar.map_add_eq_mul]
  by_cases h1 : x.1 = y.1 + a.1 <;> by_cases h2 : x.2 = y.2 + a.2 <;> simp [h1, h2] <;> ring

/-- Permutation matrix of `g`. -/
def permM (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = g y then 1 else 0

lemma permM_conj (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) (A : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ)
    (x y : ZMod Q × ZMod Q) : (permM g * A * (permM g)ᴴ) x y = A (g.symm x) (g.symm y) := by
  have hiff : ∀ x z : ZMod Q × ZMod Q, (x = g z) ↔ (z = g.symm x) := by
    intro x z; constructor <;> intro h <;> subst h <;> simp
  have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
    intro c _; split_ifs <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permM, hiff]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hs,
    mul_ite, mul_one, mul_zero]

lemma permM_unitary (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) :
    permM g ∈ Matrix.unitaryGroup (ZMod Q × ZMod Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h := permM_conj g 1
  rw [Matrix.mul_one] at h
  ext x y
  rw [h, Matrix.one_apply, Matrix.one_apply]
  simp

lemma permM_clifford (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q)
    (h : ∀ a b : ZMod Q × ZMod Q, ∃ a' b' : ZMod Q × ZMod Q, ∀ x y,
      pauli2 Q a b (g.symm x) (g.symm y) = pauli2 Q a' b' x y) :
    IsClifford2 Q (permM g) := by
  refine ⟨permM_unitary g, fun a b => ?_⟩
  obtain ⟨a', b', hab⟩ := h a b
  refine ⟨1, a', b', norm_one, ?_⟩
  ext x y
  rw [permM_conj, hab, one_smul]

lemma clifford_one : IsClifford2 Q 1 := by
  refine ⟨one_mem _, fun a b => ⟨1, a, b, norm_one, ?_⟩⟩
  simp

lemma clifford_mul {U V : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ}
    (hU : IsClifford2 Q U) (hV : IsClifford2 Q V) : IsClifford2 Q (U * V) := by
  refine ⟨mul_mem hU.1 hV.1, fun a b => ?_⟩
  obtain ⟨c, a', b', hc, h1⟩ := hV.2 a b
  obtain ⟨c', a'', b'', hc', h2⟩ := hU.2 a' b'
  refine ⟨c * c', a'', b'', by rw [norm_mul, hc, hc', one_mul], ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc U * V * pauli2 Q a b * (Vᴴ * Uᴴ) = U * (V * pauli2 Q a b * Vᴴ) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (c • pauli2 Q a' b') * Uᴴ := by rw [h1]
    _ = c • (U * pauli2 Q a' b' * Uᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (c * c') • pauli2 Q a'' b'' := by rw [h2, smul_smul]

lemma clifford_pow {U : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ} (hU : IsClifford2 Q U)
    (n : ℕ) : IsClifford2 Q (U ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact clifford_one
  | succ n ih => rw [pow_succ]; exact clifford_mul ih hU

def gBA : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1 + 2 * y.2, y.2)
  invFun x := (x.1 - 2 * x.2, x.2)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

def gAB : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1, y.2 + 2 * y.1)
  invFun x := (x.1, x.2 - 2 * x.1)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

def gBAi : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1 - 2 * y.2, y.2)
  invFun x := (x.1 + 2 * x.2, x.2)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

lemma addBA_clifford : IsClifford2 Q (addBA Q) := by
  have e : addBA Q = permM gBA := rfl
  rw [e]
  apply permM_clifford
  intro a b
  refine ⟨(a.1 + 2 * a.2, a.2), (b.1, b.2 - 2 * b.1), fun x y => ?_⟩
  rw [pauli2_apply, pauli2_apply]
  simp only [gBA, Equiv.coe_fn_symm_mk]
  congr 1
  · congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h2] at h1; linear_combination h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; ring, h2⟩
  · congr 1; ring

lemma addAB_clifford : IsClifford2 Q (addAB Q) := by
  have e : addAB Q = permM gAB := rfl
  rw [e]
  apply permM_clifford
  intro a b
  refine ⟨(a.1, a.2 + 2 * a.1), (b.1 - 2 * b.2, b.2), fun x y => ?_⟩
  rw [pauli2_apply, pauli2_apply]
  simp only [gAB, Equiv.coe_fn_symm_mk]
  congr 1
  · congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1] at h2; linear_combination h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]; ring⟩
  · congr 1; ring

lemma addBAInv_clifford : IsClifford2 Q (addBAInv Q) := by
  have e : addBAInv Q = permM gBAi := rfl
  rw [e]
  apply permM_clifford
  intro a b
  refine ⟨(a.1 - 2 * a.2, a.2), (b.1, b.2 + 2 * b.1), fun x y => ?_⟩
  rw [pauli2_apply, pauli2_apply]
  simp only [gBAi, Equiv.coe_fn_symm_mk]
  congr 1
  · congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h2] at h1; linear_combination h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; ring, h2⟩
  · congr 1; ring

lemma Tadd_clifford (M : ℕ) (i : Fin M) : IsClifford2 Q (Tadd Q M i) :=
  clifford_mul (clifford_mul (clifford_pow addBA_clifford _) addAB_clifford)
    (clifford_pow addBAInv_clifford _)

end CIcl

namespace CIab

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma csq (k : ℕ) : ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ((Real.sqrt k : ℝ) : ℂ)⁻¹ = (k : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]
  push_cast; rfl

lemma star_c (k : ℕ) : star (((Real.sqrt k : ℝ) : ℂ)⁻¹) = ((Real.sqrt k : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma stine_iso {E : Type} [Fintype E] [DecidableEq E] (hE : (Fintype.card E : ℂ) ≠ 0)
    (U : E → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ) :
    (stineV U)ᴴ * stineV U = 1 := by
  have hUU : ∀ e, (U e)ᴴ * U e = 1 := fun e => (Matrix.mem_unitaryGroup_iff').mp (hU e)
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stineV, Fintype.sum_prod_type,
    star_mul', star_c]
  have h1 : ∀ x e, ((Real.sqrt (Fintype.card E) : ℝ) : ℂ)⁻¹ * star (U e x a) *
      (((Real.sqrt (Fintype.card E) : ℝ) : ℂ)⁻¹ * U e x b) =
      (Fintype.card E : ℂ)⁻¹ * (star (U e x a) * U e x b) := by
    intro x e
    rw [← csq]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h2 : ∀ e, ∑ x, star (U e x a) * U e x b = (1 : Matrix ι ι ℂ) a b := by
    intro e
    rw [← hUU e, Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma VrhoV_entry {E : Type} [Fintype E] (U : E → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (a b : ι) (e e' : E) :
    (stineV U * ρ * (stineV U)ᴴ) (a, e) (b, e') =
      (Fintype.card E : ℂ)⁻¹ * (U e * ρ * (U e')ᴴ) a b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stineV, star_mul', star_c]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← csq]; ring

lemma stine_mixed {E : Type} [Fintype E] (U : E → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    SuperaddPerm.stinespring (stineV U) ρ = mixedUnitary U ρ := by
  ext a b
  simp only [SuperaddPerm.stinespring, SuperaddPerm.ptrace2, VrhoV_entry, mixedUnitary,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]

lemma ptraceSys_stine {E : Type} [Fintype E] (U : E → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    ptraceSys (stineV U * ρ * (stineV U)ᴴ) = phi0 U ρ := by
  ext I J
  simp only [ptraceSys, VrhoV_entry, phi0, Matrix.trace, Matrix.diag, Finset.mul_sum]

lemma plusVec_eq (ℓ : ℕ) : plusVec ℓ = (fun _ => (((Real.sqrt ((2 : ℝ) ^ ℓ)) : ℝ) : ℂ)⁻¹) := by
  funext x
  simp only [plusVec, Matrix.mulVec, dotProduct, hadamardPow]
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [Pi.single_eq_same, mul_one]
    have h : ∀ t, ExplicitSuperadd.hadamard (x t) ((fun _ => (0 : Fin 2)) t) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      intro t
      simp [ExplicitSuperadd.hadamard]
    have hs : Real.sqrt ((2 : ℝ) ^ ℓ) = Real.sqrt 2 ^ ℓ := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt (by norm_num)]
    rw [Finset.prod_congr rfl (fun t _ => h t), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hs]
    push_cast
    rw [inv_pow]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma label_eq {ℓ : ℕ} (U : (Fin ℓ → Fin 2) → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) :
    labelCircuit U σ = phi0 U σ := by
  have hpp : ∀ x y, plusVec ℓ x * star (plusVec ℓ y) =
      (Fintype.card (Fin ℓ → Fin 2) : ℂ)⁻¹ := by
    intro x y
    rw [plusVec_eq]
    have hc : (Fintype.card (Fin ℓ → Fin 2) : ℝ) = (2 : ℝ) ^ ℓ := by simp
    have := csq (Fintype.card (Fin ℓ → Fin 2))
    rw [hc] at this
    simp only
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← this]
  have hsi : ∀ (c : Prop) [Decidable c] (a b : ℂ), star (if c then a else b) =
      if c then star a else star b := fun c _ a b => by split_ifs <;> rfl
  have hrow : ∀ (e : Fin ℓ → Fin 2) (a : ι) (Mx : Matrix ((Fin ℓ → Fin 2) × ι) ((Fin ℓ → Fin 2) × ι) ℂ)
      (w : (Fin ℓ → Fin 2) × ι),
      (ctrlU U * Mx) (e, a) w = ∑ z2, U e a z2 * Mx (e, z2) w := by
    intro e a Mx w
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single e]
    · simp [ctrlU]
    · intro z1 _ hz1
      simp [ctrlU, Ne.symm hz1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol : ∀ (e' : Fin ℓ → Fin 2) (a : ι) (Mx : Matrix ((Fin ℓ → Fin 2) × ι) ((Fin ℓ → Fin 2) × ι) ℂ)
      (v : (Fin ℓ → Fin 2) × ι),
      (Mx * (ctrlU U)ᴴ) v (e', a) = ∑ w2, Mx v (e', w2) * star (U e' a w2) := by
    intro e' a Mx v
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single e']
    · simp [ctrlU, Matrix.conjTranspose_apply]
    · intro z1 _ hz1
      simp [ctrlU, Matrix.conjTranspose_apply, Ne.symm hz1]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext e e'
  simp only [labelCircuit, phi0, Matrix.trace, Matrix.diag]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [hcol]
  simp only [hrow, plusTensor, hpp]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w2 _ => Finset.sum_congr rfl (fun z2 _ => ?_))
  ring

lemma hc_mul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g * hS.cfc h = hS.cfc (fun x => g x * h x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2
  calc (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
        ((hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) *
        diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        simp

lemma hc_congr {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ)
    (hgh : ∀ i, g (hS.eigenvalues i) = h (hS.eigenvalues i)) : hS.cfc g = hS.cfc h := by
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [hgh i]

lemma hc_id {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun x => x) = S := by
  rw [← hS.cfc_eq]
  exact cfc_id' ℝ S hS

lemma hc_one {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 1) = 1 := by
  rw [← hS.cfc_eq]
  exact cfc_const_one ℝ S hS

lemma hc_zero {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 0) = 0 := by
  rw [← hS.cfc_eq]
  exact cfc_const_zero ℝ S

lemma hc_herm {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ) : (hS.cfc g)ᴴ = hS.cfc g := by
  rw [← hS.cfc_eq]
  exact (cfc_predicate g S).star_eq

lemma hc_psd {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hS.eigenvalues i)) : (hS.cfc g).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hD : (diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    show (0 : ℂ) ≤ ((g (hS.eigenvalues i) : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (hg i)
  have := hD.mul_mul_conjTranspose_same (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma one_sub_sq_psd (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) :
    (1 - H * H).PosSemidef := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ H := hH0.nonneg
  have h1 : H ≤ 1 := by rw [Matrix.le_iff]; exact hH1
  have hn : ‖H‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg H h0).mpr h1
  have h2 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := H)
  have hstar : star H = H := by rw [Matrix.star_eq_conjTranspose]; exact hH0.1.eq
  rw [hstar] at h2
  have h3 : algebraMap ℝ (Matrix ι ι ℂ) (‖H‖ ^ 2) ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
    have e : (1 : Matrix ι ι ℂ) - (‖H‖ ^ 2) • (1 : Matrix ι ι ℂ) =
        ((1 - ‖H‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, hij]
    rw [e]
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by nlinarith [norm_nonneg H]))
  have h4 := le_trans h2 h3
  rw [Matrix.le_iff] at h4
  exact h4


lemma G_facts (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) :
    (SuperaddPerm.msqrt (1 - H * H))ᴴ = SuperaddPerm.msqrt (1 - H * H) ∧
    SuperaddPerm.msqrt (1 - H * H) * SuperaddPerm.msqrt (1 - H * H) = 1 - H * H ∧
    H * SuperaddPerm.msqrt (1 - H * H) = SuperaddPerm.msqrt (1 - H * H) * H := by
  have hP : (1 - H * H).PosSemidef := one_sub_sq_psd H hH0 hH1
  have h1 := hP.1
  have hG : SuperaddPerm.msqrt (1 - H * H) = h1.cfc Real.sqrt := by
    unfold SuperaddPerm.msqrt SuperaddPerm.hermFun
    rw [dif_pos h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]; exact hc_herm _ _
  · rw [hG, hc_mul, hc_congr h1 _ (fun x => x) (fun i => Real.mul_self_sqrt (hP.eigenvalues_nonneg i)),
      hc_id]
  · rw [hG, ← h1.cfc_eq]
    have hc : Commute (1 - H * H) H := by
      refine Commute.sub_left (Commute.one_left H) ?_
      exact Commute.mul_left (Commute.refl H) (Commute.refl H)
    exact (Commute.cfc_real hc Real.sqrt).eq.symm

lemma uH_unitary (H G : Matrix ι ι ℂ) (hH : Hᴴ = H) (hG : Gᴴ = G) (hGG : G * G = 1 - H * H)
    (hHG : H * G = G * H) : uH H G ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hentry : ∀ (X Y : Matrix ι ι ℂ) (a b : ι), ∑ c, X a c * star (Y b c) = (X * Yᴴ) a b := by
    intro X Y a b; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have k00 : H * Hᴴ + (-G) * (-G)ᴴ = 1 := by
    rw [hH, Matrix.conjTranspose_neg, hG, neg_mul_neg, hGG]; abel
  have k01 : H * Gᴴ + (-G) * Hᴴ = 0 := by
    rw [hH, hG, neg_mul, hHG]; abel
  have k10 : G * Hᴴ + H * (-G)ᴴ = 0 := by
    rw [hH, Matrix.conjTranspose_neg, hG, mul_neg, hHG]; abel
  have k11 : G * Gᴴ + H * Hᴴ = 1 := by
    rw [hH, hG, hGG]; abel
  ext ⟨a, α⟩ ⟨b, β⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, uH, Fin.sum_univ_two]
  rw [hentry, hentry, ← Matrix.add_apply]
  fin_cases α <;> fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
  · rw [k00, Matrix.one_apply, Matrix.one_apply]; simp
  · rw [k01, Matrix.one_apply]; simp
  · rw [k10, Matrix.one_apply]; simp
  · rw [k11, Matrix.one_apply, Matrix.one_apply]; simp

lemma postMeas_eq (H G : Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (m : Fin 2) :
    postMeas (uH H G) (withAncilla0 ρ) m =
      (![![H, -G], ![G, H]] : Fin 2 → Fin 2 → Matrix ι ι ℂ) m 0 * ρ *
        ((![![H, -G], ![G, H]] : Fin 2 → Fin 2 → Matrix ι ι ℂ) m 0)ᴴ := by
  ext a b
  simp only [postMeas, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    withAncilla0, uH, Fin.sum_univ_two]
  simp

end CIab

namespace CIab
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma phi0_trace {E : Type} [Fintype E] [DecidableEq E] (hE : (Fintype.card E : ℂ) ≠ 0)
    (U : E → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    (phi0 U X).trace = X.trace := by
  have hUU : ∀ e, (U e)ᴴ * U e = 1 := fun e => (Matrix.mem_unitaryGroup_iff').mp (hU e)
  have h1 : ∀ e, (U e * X * (U e)ᴴ).trace = X.trace := by
    intro e
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  show ∑ I, (Fintype.card E : ℂ)⁻¹ * (U I * X * (U I)ᴴ).trace = X.trace
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma chan_id2 {E : Type} [Fintype E] [DecidableEq E] (U : E → Matrix ι ι ℂ) (H ρ : Matrix ι ι ℂ) :
    phi0 U (H * ρ * H) + ((1 - H * H) * ρ).trace •
      ((Fintype.card E : ℂ)⁻¹ • (1 : Matrix E E ℂ)) = chanPhi U H ρ := by
  ext I J
  simp only [Matrix.add_apply, phi0, Matrix.smul_apply, Matrix.one_apply, chanPhi, smul_eq_mul]
  have e : U I * (H * ρ * H) * (U J)ᴴ = U I * H * ρ * H * (U J)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e]
  split_ifs <;> ring

end CIab

open CIab CIcl in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : ℕ)
    (U : (Fin ℓ → Fin 2) → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) :
    (uH H (SuperaddPerm.msqrt (1 - H * H)) ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ ∧
      ∀ ρ : Matrix ι ι ℂ,
        postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) 0 = H * ρ * H ∧
        postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) 1 =
          SuperaddPerm.msqrt (1 - H * H) * ρ * SuperaddPerm.msqrt (1 - H * H)) ∧
    (plusVec ℓ = (fun _ => (((Real.sqrt ((2 : ℝ) ^ ℓ)) : ℝ) : ℂ)⁻¹) ∧
      (∀ σ : Matrix ι ι ℂ, labelCircuit U σ = phi0 U σ) ∧
      (stineV U)ᴴ * stineV U = 1 ∧
      (∀ ρ : Matrix ι ι ℂ, SuperaddPerm.stinespring (stineV U) ρ = mixedUnitary U ρ) ∧
      (∀ ρ : Matrix ι ι ℂ, ptraceSys (stineV U * ρ * (stineV U)ᴴ) = phi0 U ρ)) ∧
    (∀ ρ : Matrix ι ι ℂ,
      ∑ m : Fin 2, depol m (labelCircuit U
          (postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) m)) =
        chanPhi U H ρ ∧
      phi0 U (H * ρ * H) + ((1 - H * H) * ρ).trace •
          (((Fintype.card (Fin ℓ → Fin 2) : ℂ))⁻¹ • (1 : Matrix (Fin ℓ → Fin 2) (Fin ℓ → Fin 2) ℂ)) =
        chanPhi U H ρ) ∧
    (∀ q : ℕ, 1 ≤ q →
      IsClifford2 (2 ^ q) (addBA (2 ^ q)) ∧ IsClifford2 (2 ^ q) (addAB (2 ^ q)) ∧
      ∀ (M : ℕ) (i : Fin M), IsClifford2 (2 ^ q) (Tadd (2 ^ q) M i)) := by
  obtain ⟨hGH, hGG, hHG⟩ := G_facts H hH0 hH1
  have hH : Hᴴ = H := hH0.1.eq
  have hk : (Fintype.card (Fin ℓ → Fin 2) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (Fin ℓ → Fin 2) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hpm0 : ∀ ρ : Matrix ι ι ℂ,
      postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) 0 = H * ρ * H := by
    intro ρ
    rw [postMeas_eq]
    simp [hH]
  have hpm1 : ∀ ρ : Matrix ι ι ℂ,
      postMeas (uH H (SuperaddPerm.msqrt (1 - H * H))) (withAncilla0 ρ) 1 =
        SuperaddPerm.msqrt (1 - H * H) * ρ * SuperaddPerm.msqrt (1 - H * H) := by
    intro ρ
    rw [postMeas_eq]
    simp [hGH]
  refine ⟨⟨uH_unitary H _ hH hGH hGG hHG, fun ρ => ⟨hpm0 ρ, hpm1 ρ⟩⟩,
    ⟨plusVec_eq ℓ, label_eq U, stine_iso hk U hU, stine_mixed U, ptraceSys_stine U⟩,
    fun ρ => ⟨?_, chan_id2 U H ρ⟩,
    fun q hq => ⟨addBA_clifford, addAB_clifford, fun M i => Tadd_clifford M i⟩⟩
  have htr : (phi0 U (SuperaddPerm.msqrt (1 - H * H) * ρ * SuperaddPerm.msqrt (1 - H * H))).trace =
      ((1 - H * H) * ρ).trace := by
    rw [phi0_trace hk U hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGG]
  rw [Fin.sum_univ_two, hpm0, hpm1, label_eq, label_eq]
  simp only [depol, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [htr]
  exact chan_id2 U H ρ
