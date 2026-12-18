-- Prove2me | solution 1 for PDPCPolar.degradable_maximizer_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:27:28.563747+00:00
-- url     : https://prove2.me/submissions/c4f56232-8e08-47c0-9dbd-3fb987160885

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Theorems.hex_21.hex_13.Thm_WildeQIT_Compression_Supplement_theorem_13_5_2
import Theorems.hex_26.hex_54.Thm_HarlowTASI_vonNeumannEntropy_mul_conjTranspose_comm

open Matrix
open scoped ComplexOrder

open PDPCPolar

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace DM

section Ent

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The entropy as a sum over eigenvalues. -/
lemma vn_eig {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ZeroCapacityChannels.vnEntropy ρ = (∑ i, Real.negMulLog (hρ.eigenvalues i)) / Real.log 2 := by
  unfold ZeroCapacityChannels.vnEntropy
  rw [hρ.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp_apply, RCLike.ofReal_re, Real.negMulLog, Real.logb]
  erw [Complex.ofReal_re]
  rw [Algebra.algebraMap_self_apply]
  ring

lemma vn_charpoly {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) :
    ZeroCapacityChannels.vnEntropy A = ZeroCapacityChannels.vnEntropy B := by
  rw [vn_eig hA, vn_eig hB, (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h]

lemma vn_unitary {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    ZeroCapacityChannels.vnEntropy (U * ρ * Uᴴ) = ZeroCapacityChannels.vnEntropy ρ := by
  apply vn_charpoly (Matrix.isHermitian_mul_mul_conjTranspose U hρ) hρ
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma vn_transpose {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ZeroCapacityChannels.vnEntropy ρᵀ = ZeroCapacityChannels.vnEntropy ρ :=
  vn_charpoly hρ.transpose hρ (Matrix.charpoly_transpose ρ)

lemma vn_harlow {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ZeroCapacityChannels.vnEntropy ρ = HarlowTASI.vonNeumannEntropy ρ / Real.log 2 := by
  rw [vn_eig hρ]
  unfold HarlowTASI.vonNeumannEntropy
  rw [dif_pos hρ]

lemma vn_mul_comm {m : Type} [Fintype m] [DecidableEq m] (A : Matrix n m ℂ) :
    ZeroCapacityChannels.vnEntropy (A * Aᴴ) = ZeroCapacityChannels.vnEntropy (Aᴴ * A) := by
  rw [vn_harlow (Matrix.isHermitian_mul_conjTranspose_self A),
    vn_harlow (Matrix.isHermitian_conjTranspose_mul_self A),
    HarlowTASI.vonNeumannEntropy_mul_conjTranspose_comm]

end Ent

end DM

namespace L4

variable {d : ℕ} [hd : Fact d.Prime]

lemma prim : IsPrimitiveRoot (omega d) d := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp d hd.out.ne_zero

lemma omega_pow_mod (n : ℕ) : omega d ^ (n % d) = omega d ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d]
  rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]

lemma omegaPow_add (x y : ZMod d) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  unfold omegaPow
  rw [ZMod.val_add, omega_pow_mod, pow_add]

lemma omegaPow_zero : omegaPow (0 : ZMod d) = 1 := by
  unfold omegaPow; simp

lemma omegaPow_neg (x : ZMod d) : omegaPow (-x) * omegaPow x = 1 := by
  rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]

lemma omegaPow_norm (x : ZMod d) : ‖omegaPow x‖ = 1 := by
  unfold omegaPow
  rw [norm_pow, prim.norm'_eq_one hd.out.ne_zero, one_pow]

lemma omegaPow_star (x : ZMod d) : star (omegaPow x) = omegaPow (-x) := by
  have h1 := omegaPow_neg x
  have h2 : star (omegaPow x) * omegaPow x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    have := omegaPow_norm x
    rw [Complex.normSq_eq_norm_sq, this]; simp
  have hne : omegaPow x ≠ 0 := by
    intro h; have := omegaPow_norm x; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

lemma charsum (k : ZMod d) : ∑ x : ZMod d, omegaPow (x * k) = if k = 0 then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd.out.ne_zero⟩
  by_cases hk : k = 0
  · subst hk
    simp [omegaPow_zero, ZMod.card]
  · rw [if_neg hk]
    rw [Fintype.sum_equiv (Equiv.mulRight₀ k hk) (fun x => omegaPow (x * k)) (fun y => omegaPow y)
      (fun x => rfl)]
    unfold omegaPow
    have h : ∑ y : ZMod d, omega d ^ y.val = ∑ n ∈ Finset.range d, omega d ^ n := by
      apply Finset.sum_nbij' (fun (y : ZMod d) => (y.val : ℕ)) (fun (n : ℕ) => (n : ZMod d))
      · intro y _; simp [ZMod.val_lt]
      · intro n _; simp
      · intro y _; simp [ZMod.natCast_zmod_val]
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_range] at hn
        exact ZMod.val_cast_of_lt hn
      · intro y _; rfl
    rw [h]
    exact prim.geom_sum_eq_zero hd.out.one_lt

lemma omegaPow_sum {ι : Type} (s : Finset ι) (f : ι → ZMod d) :
    omegaPow (∑ j ∈ s, f j) = ∏ j ∈ s, omegaPow (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma dC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.out.ne_zero

end L4

namespace DM

open L4

section Chan

variable {d : ℕ} [hd : Fact d.Prime]

lemma kraus_complete (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) :
    ∑ y, (kraus α y)ᴴ * kraus α y = 1 := by
  ext x x'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus]
  have e : ∀ y, ∑ b, star (if b = x - y then α x y else 0) * (if b = x' - y then α x' y else 0) =
      if x = x' then ((‖α x y‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro y
    rw [Finset.sum_eq_single (x - y)]
    · by_cases h : x = x'
      · subst h
        simp only [if_true]
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        all_goals (first | (push_cast; ring) | push_cast | rfl)
      · have h' : ¬ (x - y = x' - y) := fun hc => h (sub_left_inj.mp hc)
        simp [h, h']
    · intro b _ hb; simp [hb]
    · simp
  simp only [e]
  by_cases h : x = x'
  · subst h
    simp only [if_true, Matrix.one_apply_eq]
    rw [← Complex.ofReal_sum, hα x, Complex.ofReal_one]
  · simp [h, Matrix.one_apply_ne h]

/-- The PDPC channel as a `WildeQIT.QChannel` with Kraus family `kraus α`. -/
noncomputable def Nα (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) : WildeQIT.QChannel (ZMod d) (ZMod d) where
  ι := ZMod d
  K := kraus α
  complete := kraus_complete α hα

lemma Nα_apply (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    (Nα α hα).apply ρ = channel α ρ := rfl

lemma Nα_compl (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    WildeQIT.Degradable.complementaryApply (Nα α hα) ρ = PDPCPolar.compl α ρ := by
  ext y y'
  simp only [WildeQIT.Degradable.complementaryApply, WildeQIT.partialTraceLeft,
    WildeQIT.Degradable.isometricExtension, PDPCPolar.compl, Matrix.of_apply, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

lemma Nα_degr (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) (hdeg : IsDegradable α) :
    WildeQIT.Degradable.IsDegradable (Nα α hα) := by
  obtain ⟨D, hD⟩ := hdeg
  exact ⟨D, fun ρ _ => (Nα_compl α hα ρ).trans (hD ρ).symm⟩

/-- The phase operator `Z^s`. -/
noncomputable def Zs (s : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  diagonal (fun x => omegaPow (s * x))

lemma Zs_unitary (s : ZMod d) : (Zs s)ᴴ * Zs s = 1 := by
  unfold Zs
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [show (fun x => (star (fun x => omegaPow (s * x))) x * omegaPow (s * x)) = fun _ => (1 : ℂ) from
    funext fun x => by simp only [Pi.star_apply]; rw [omegaPow_star, omegaPow_neg]]
  exact Matrix.diagonal_one

lemma kraus_Z (α : ZMod d → ZMod d → ℂ) (s y : ZMod d) :
    kraus α y * Zs s = omegaPow (s * y) • (Zs s * kraus α y) := by
  ext b x
  simp only [Zs, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, kraus]
  by_cases h : b = x - y
  · rw [if_pos h, h]
    rw [show omegaPow (s * x) = omegaPow (s * y) * omegaPow (s * (x - y)) by
      rw [← omegaPow_add]; ring_nf]
    ring
  · rw [if_neg h]; ring

lemma conj_kraus (α : ZMod d → ZMod d → ℂ) (s y y' : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    kraus α y * (Zs s * ρ * (Zs s)ᴴ) * (kraus α y')ᴴ =
      (omegaPow (s * y) * star (omegaPow (s * y'))) •
        (Zs s * (kraus α y * ρ * (kraus α y')ᴴ) * (Zs s)ᴴ) := by
  have h1 : kraus α y * (Zs s * ρ * (Zs s)ᴴ) * (kraus α y')ᴴ =
      (kraus α y * Zs s) * ρ * (kraus α y' * Zs s)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, kraus_Z, kraus_Z, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  try simp only [Matrix.mul_assoc]

lemma channel_cov (α : ZMod d → ZMod d → ℂ) (s : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    channel α (Zs s * ρ * (Zs s)ᴴ) = Zs s * channel α ρ * (Zs s)ᴴ := by
  unfold channel
  simp only [conj_kraus]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [omegaPow_star, ← omegaPow_add, add_neg_cancel, omegaPow_zero, one_smul]
  try simp only [Matrix.mul_assoc]

lemma diag_conj (f : ZMod d → ℂ) (M : Matrix (ZMod d) (ZMod d) ℂ) (i j : ZMod d) :
    (diagonal f * M * (diagonal f)ᴴ) i j = f i * M i j * star (f j) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

lemma compl_cov (α : ZMod d → ZMod d → ℂ) (s : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    PDPCPolar.compl α (Zs s * ρ * (Zs s)ᴴ) = Zs s * PDPCPolar.compl α ρ * (Zs s)ᴴ := by
  ext y y'
  have htr : (Zs s * (kraus α y * ρ * (kraus α y')ᴴ) * (Zs s)ᴴ).trace =
      (kraus α y * ρ * (kraus α y')ᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Zs_unitary, Matrix.one_mul]
  have lhs : PDPCPolar.compl α (Zs s * ρ * (Zs s)ᴴ) y y' =
      omegaPow (s * y) * star (omegaPow (s * y')) * PDPCPolar.compl α ρ y y' := by
    unfold PDPCPolar.compl
    rw [conj_kraus, Matrix.trace_smul, htr, smul_eq_mul]
  rw [lhs]
  unfold Zs
  rw [diag_conj]
  ring

lemma pinch (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ s : ZMod d, (((1 : ℝ) / d : ℝ) : ℂ) • (Zs s * ρ * (Zs s)ᴴ) = diagonal (fun x => ρ x x) := by
  ext x x'
  rw [Matrix.sum_apply]
  simp only [Zs, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_conjTranspose, Pi.star_apply, smul_eq_mul, omegaPow_star]
  have e : ∀ s : ZMod d, (((1 : ℝ) / d : ℝ) : ℂ) * (omegaPow (s * x) * ρ x x' * omegaPow (-(s * x'))) =
      (((1 : ℝ) / d : ℝ) : ℂ) * ρ x x' * omegaPow (s * (x - x')) := by
    intro s
    rw [show s * (x - x') = s * x + -(s * x') by ring, omegaPow_add]
    ring
  simp only [e, ← Finset.mul_sum, charsum]
  by_cases h : x = x'
  · subst h
    simp only [sub_self, if_true, Matrix.diagonal_apply_eq]
    push_cast
    rw [mul_comm, ← mul_assoc, mul_one_div_cancel (dC_ne (d := d)), one_mul]
  · rw [if_neg (sub_ne_zero.mpr h), Matrix.diagonal_apply_ne _ h, mul_zero]

end Chan

end DM

namespace DM

open L4

section Marg

variable {d : ℕ} [hd : Fact d.Prime]

/-- The input marginal `ρ = Tr_A |χ⟩⟨χ|` (on the channel input `B`). -/
noncomputable def rhoB (χ : ZMod d × ZMod d → ℂ) : Matrix (ZMod d) (ZMod d) ℂ :=
  ZeroCapacityChannels.ptraceLeft (pureDens χ)

lemma rhoB_apply (χ : ZMod d × ZMod d → ℂ) (x x' : ZMod d) :
    rhoB χ x x' = ∑ a, χ (a, x) * star (χ (a, x')) := by
  simp [rhoB, ZeroCapacityChannels.ptraceLeft, pureDens, Matrix.vecMulVec_apply]

lemma rhoB_density (χ : ZMod d × ZMod d → ℂ) (hχ : IsUnitVec χ) :
    WildeQIT.IsDensityOperator (rhoB χ) := by
  constructor
  · have : rhoB χ = (Matrix.of fun a x => χ (a, x))ᵀ * (Matrix.of fun a x => χ (a, x))ᵀᴴ := by
      ext x x'
      rw [rhoB_apply, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply]
    rw [this]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · rw [Matrix.trace]
    simp only [Matrix.diag, rhoB_apply]
    rw [Finset.sum_comm]
    have : star χ ⬝ᵥ χ = 1 := hχ
    rw [← this, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => ?_))
    simp [mul_comm]

/-- The Stinespring amplitude `Ψ((a, b), y) = ∑_x K_y(b, x) χ(a, x)`. -/
noncomputable def Psi (α : ZMod d → ZMod d → ℂ) (χ : ZMod d × ZMod d → ℂ) :
    Matrix (ZMod d × ZMod d) (ZMod d) ℂ :=
  fun ab y => ∑ x, kraus α y ab.2 x * χ (ab.1, x)

lemma trace_mul_ct (A B : Matrix (ZMod d) (ZMod d) ℂ) :
    (A * Bᴴ).trace = ∑ b, ∑ a, A b a * star (B b a) := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma cohInfo_eq (α : ZMod d → ZMod d → ℂ) (χ : ZMod d × ZMod d → ℂ) :
    cohInfo α χ = ZeroCapacityChannels.vnEntropy (channel α (rhoB χ)) -
      ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α (rhoB χ)) := by
  set M : Matrix (ZMod d) (ZMod d) ℂ := Matrix.of fun a x => χ (a, x) with hM
  have hρ : rhoB χ = Mᵀ * Mᵀᴴ := by
    ext x x'
    rw [rhoB_apply, Matrix.mul_apply]
    simp [hM, Matrix.conjTranspose_apply]
  have hΨ : ∀ a b y, Psi α χ (a, b) y = (kraus α y * Mᵀ) b a := by
    intro a b y
    simp [Psi, Matrix.mul_apply, hM]
  set σ : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ := fun ab ab' => ∑ y, ∑ x, ∑ x',
    kraus α y ab.2 x * pureDens χ (ab.1, x) (ab'.1, x') * star (kraus α y ab'.2 x') with hσ
  have h2 : σ = Psi α χ * (Psi α χ)ᴴ := by
    ext ab ab'
    simp only [hσ, Psi, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      pureDens, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    ring
  have h1 : ZeroCapacityChannels.ptraceLeft σ = channel α (rhoB χ) := by
    rw [h2, hρ]
    ext b b'
    simp only [ZeroCapacityChannels.ptraceLeft, Matrix.of_apply, channel, Matrix.sum_apply]
    have e : ∀ y, (kraus α y * (Mᵀ * Mᵀᴴ) * (kraus α y)ᴴ) b b' =
        ∑ a, (kraus α y * Mᵀ) b a * star ((kraus α y * Mᵀ) b' a) := by
      intro y
      rw [show kraus α y * (Mᵀ * Mᵀᴴ) * (kraus α y)ᴴ = (kraus α y * Mᵀ) * (kraus α y * Mᵀ)ᴴ by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Matrix.conjTranspose_apply]
    simp only [e, Matrix.mul_apply, Matrix.conjTranspose_apply, hΨ]
    exact Finset.sum_comm
  have h3 : PDPCPolar.compl α (rhoB χ) = (Psi α χ)ᵀ * ((Psi α χ)ᵀ)ᴴ := by
    rw [hρ]
    ext y y'
    have e : (kraus α y * (Mᵀ * Mᵀᴴ) * (kraus α y')ᴴ).trace =
        ∑ b, ∑ a, (kraus α y * Mᵀ) b a * star ((kraus α y' * Mᵀ) b a) := by
      rw [show kraus α y * (Mᵀ * Mᵀᴴ) * (kraus α y')ᴴ = (kraus α y * Mᵀ) * (kraus α y' * Mᵀ)ᴴ by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc], trace_mul_ct]
    simp only [PDPCPolar.compl, e, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, hΨ]
    exact Finset.sum_comm
  have h4 : ((Psi α χ)ᵀ)ᴴ * (Psi α χ)ᵀ = (Psi α χ * (Psi α χ)ᴴ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  unfold cohInfo negCondEnt condEnt
  rw [h1, h3, vn_mul_comm, h4, vn_transpose (Matrix.isHermitian_mul_conjTranspose_self _), ← h2]
  ring

end Marg

end DM

namespace DM

open L4

section Diag

lemma vn_diag {n : Type} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    ZeroCapacityChannels.vnEntropy (diagonal (fun i => (v i : ℂ))) =
      (∑ i, Real.negMulLog (v i)) / Real.log 2 := by
  have hD : (diagonal (fun i => (v i : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [Complex.conj_ofReal]
  rw [vn_eig hD]
  congr 1
  have h1 := hD.roots_charpoly_eq_eigenvalues
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
  · simp only [Polynomial.roots_X_sub_C] at h1
    rw [Multiset.bind_singleton] at h1
    have h2 := congrArg (fun s => (Multiset.map (fun z : ℂ => Real.negMulLog z.re) s).sum) h1
    simp only [Multiset.map_map, Function.comp_def] at h2
    have e1 : ∀ r : ℝ, ((r : ℂ)).re = r := fun r => rfl
    have e2 : ∀ r : ℝ, ((RCLike.ofReal r : ℂ)).re = r := fun r => rfl
    simp only [e1, e2] at h2
    simp only [Finset.sum_eq_multiset_sum]
    exact h2.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

end Diag

end DM

namespace DM

open L4

section Diag2

variable {d : ℕ} [hd : Fact d.Prime]

lemma kraus_conj_diag (α : ZMod d → ZMod d → ℂ) (y : ZMod d) (q : ZMod d → ℝ) (b b' : ZMod d) :
    (kraus α y * diagonal (fun x => (q x : ℂ)) * (kraus α y)ᴴ) b b' =
      if b = b' then ((q (b + y) * ‖α (b + y) y‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, kraus]
  rw [Finset.sum_eq_single (b + y)]
  · rw [if_pos (by ring)]
    by_cases h : b = b'
    · subst h
      rw [if_pos (by ring), if_pos rfl, Complex.star_def, mul_assoc, mul_comm (q (b + y) : ℂ),
        ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · rw [if_neg (by intro hc; apply h; rw [hc]; ring), if_neg h, star_zero, mul_zero]
  · intro x _ hx
    rw [if_neg (by intro hc; apply hx; rw [hc]; ring), zero_mul, zero_mul]
  · simp

lemma channel_diag (α : ZMod d → ZMod d → ℂ) (q : ZMod d → ℝ) :
    channel α (diagonal (fun x => (q x : ℂ))) =
      diagonal (fun b => ((∑ y, q (b + y) * ‖α (b + y) y‖ ^ 2 : ℝ) : ℂ)) := by
  ext b b'
  rw [channel, Matrix.sum_apply]
  simp only [kraus_conj_diag]
  by_cases h : b = b'
  · subst h; simp
  · simp [h]

lemma compl_diag (α : ZMod d → ZMod d → ℂ) (q : ZMod d → ℝ) :
    PDPCPolar.compl α (diagonal (fun x => (q x : ℂ))) =
      diagonal (fun y => ((∑ x, q x * ‖α x y‖ ^ 2 : ℝ) : ℂ)) := by
  have e : ∀ y y', (kraus α y * diagonal (fun x => (q x : ℂ)) * (kraus α y')ᴴ).trace =
      ∑ b, ∑ x, kraus α y b x * (q x : ℂ) * star (kraus α y' b x) := by
    intro y y'
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  ext y y'
  rw [show PDPCPolar.compl α (diagonal (fun x => (q x : ℂ))) y y' =
    (kraus α y * diagonal (fun x => (q x : ℂ)) * (kraus α y')ᴴ).trace from rfl, e]
  simp only [kraus]
  rw [Finset.sum_comm]
  by_cases h : y = y'
  · subst h
    rw [Matrix.diagonal_apply_eq]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (x - y)]
    · rw [if_pos rfl, Complex.star_def, mul_assoc, mul_comm (q x : ℂ), ← mul_assoc,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro b _ hb; rw [if_neg hb, zero_mul, zero_mul]
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun b _ => ?_))
    by_cases h1 : b = x - y
    · have h2 : ¬ b = x - y' := by
        intro hc; apply h; rw [h1] at hc; exact sub_right_inj.mp hc
      rw [if_neg h2, star_zero, mul_zero]
    · rw [if_neg h1, zero_mul, zero_mul]

lemma rhoB_chiP (q : ZMod d → ℝ) (hq : ∀ x, 0 ≤ q x) :
    rhoB (chiP q) = diagonal (fun x => (q x : ℂ)) := by
  ext x x'
  rw [rhoB_apply]
  simp only [chiP]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = x'
    · subst h
      simp only [if_true, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq x)]
    · rw [if_neg h, Matrix.diagonal_apply_ne _ h, star_zero, mul_zero]
  · intro a _ ha; rw [if_neg ha, zero_mul]
  · simp

/-- The coherent information of `χ_q` as an explicit function of `q`. -/
noncomputable def G (α : ZMod d → ZMod d → ℂ) (q : ZMod d → ℝ) : ℝ :=
  (∑ b, Real.negMulLog (∑ y, q (b + y) * ‖α (b + y) y‖ ^ 2)) / Real.log 2 -
    (∑ y, Real.negMulLog (∑ x, q x * ‖α x y‖ ^ 2)) / Real.log 2

lemma cohInfo_chiP (α : ZMod d → ZMod d → ℂ) (q : ZMod d → ℝ) (hq : ∀ x, 0 ≤ q x) :
    cohInfo α (chiP q) = G α q := by
  rw [cohInfo_eq, rhoB_chiP q hq, channel_diag, compl_diag, vn_diag, vn_diag]
  rfl

lemma G_cont (α : ZMod d → ZMod d → ℂ) : Continuous (G α) := by
  unfold G
  apply Continuous.sub
  · apply Continuous.div_const
    refine continuous_finset_sum _ (fun b _ => ?_)
    apply Real.continuous_negMulLog.comp
    refine continuous_finset_sum _ (fun y _ => ?_)
    exact (continuous_apply _).mul continuous_const
  · apply Continuous.div_const
    refine continuous_finset_sum _ (fun y _ => ?_)
    apply Real.continuous_negMulLog.comp
    refine continuous_finset_sum _ (fun x _ => ?_)
    exact (continuous_apply _).mul continuous_const

end Diag2

end DM

namespace DM

open L4

section Concave

variable {d : ℕ} [hd : Fact d.Prime]

lemma channel_herm (α : ZMod d → ZMod d → ℂ) (ρ : Matrix (ZMod d) (ZMod d) ℂ)
    (hρ : ρ.IsHermitian) : (channel α ρ).IsHermitian := by
  unfold Matrix.IsHermitian channel
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  exact Matrix.isHermitian_mul_mul_conjTranspose (kraus α y) hρ

lemma compl_herm (α : ZMod d → ZMod d → ℂ) (ρ : Matrix (ZMod d) (ZMod d) ℂ)
    (hρ : ρ.IsHermitian) : (PDPCPolar.compl α ρ).IsHermitian := by
  ext y y'
  rw [Matrix.conjTranspose_apply]
  unfold PDPCPolar.compl
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ.eq]
  simp only [Matrix.mul_assoc]

lemma density_conj (ρ : Matrix (ZMod d) (ZMod d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (s : ZMod d) : WildeQIT.IsDensityOperator (Zs s * ρ * (Zs s)ᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same (Zs s), ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Zs_unitary, Matrix.one_mul]
  exact hρ.2

lemma vn_inst {n : Type} (f1 f2 : Fintype n) (i1 i2 : DecidableEq n) (X : Matrix n n ℂ) :
    @QAlgorithms.vnEntropy n f1 i1 X = @ZeroCapacityChannels.vnEntropy n f2 i2 X := by
  have h1 : f1 = f2 := Subsingleton.elim _ _
  have h2 : i1 = i2 := Subsingleton.elim _ _
  subst h1; subst h2; rfl

lemma vn_compl (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) (i : DecidableEq (Nα α hα).ι)
    (X : Matrix (ZMod d) (ZMod d) ℂ) :
    @QAlgorithms.vnEntropy (Nα α hα).ι _ i (WildeQIT.Degradable.complementaryApply (Nα α hα) X) =
      ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α X) := by
  calc @QAlgorithms.vnEntropy (Nα α hα).ι _ i (WildeQIT.Degradable.complementaryApply (Nα α hα) X)
      = @ZeroCapacityChannels.vnEntropy (ZMod d) _ _
          (WildeQIT.Degradable.complementaryApply (Nα α hα) X) := vn_inst _ _ _ _ _
    _ = ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α X) := by
        congr 1

/-- The uniform distribution on `F_d`. -/
noncomputable def unif : WildeQIT.FinDist (ZMod d) where
  prob := fun _ => (1 : ℝ) / d
  nonneg := fun _ => by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.out.ne_zero
    field_simp

/-- Concavity + covariance: pinching does not decrease the coherent information. -/
lemma concave_step (α : ZMod d → ZMod d → ℂ) (hα : IsPDPC α) (hdeg : IsDegradable α)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ZeroCapacityChannels.vnEntropy (channel α ρ) -
        ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α ρ) ≤
      ZeroCapacityChannels.vnEntropy (channel α (diagonal fun x => ρ x x)) -
        ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α (diagonal fun x => ρ x x)) := by
  classical
  have hT := WildeQIT.Compression.Supplement.theorem_13_5_2 (Nα α hα) (Nα_degr α hα hdeg)
    (unif (d := d)) (fun s => Zs s * ρ * (Zs s)ᴴ) (fun s => density_conj ρ hρ s)
  have hpin : ∑ s, (((unif (d := d)).prob s : ℝ) : ℂ) • (Zs s * ρ * (Zs s)ᴴ) =
      diagonal (fun x => ρ x x) := pinch ρ
  rw [hpin] at hT
  have hterm : ∀ s, QAlgorithms.vnEntropy ((Nα α hα).apply (Zs s * ρ * (Zs s)ᴴ)) -
      QAlgorithms.vnEntropy (WildeQIT.Degradable.complementaryApply (Nα α hα)
        (Zs s * ρ * (Zs s)ᴴ)) =
      ZeroCapacityChannels.vnEntropy (channel α ρ) -
        ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α ρ) := by
    intro s
    have e1 : QAlgorithms.vnEntropy ((Nα α hα).apply (Zs s * ρ * (Zs s)ᴴ)) =
        ZeroCapacityChannels.vnEntropy (channel α ρ) := by
      show ZeroCapacityChannels.vnEntropy (channel α (Zs s * ρ * (Zs s)ᴴ)) = _
      rw [channel_cov, vn_unitary (channel_herm α ρ hρ.1.1) _ (Zs_unitary s)]
    have e2 : QAlgorithms.vnEntropy (WildeQIT.Degradable.complementaryApply (Nα α hα)
        (Zs s * ρ * (Zs s)ᴴ)) = ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α ρ) := by
      rw [vn_compl α hα, compl_cov, vn_unitary (compl_herm α ρ hρ.1.1) _ (Zs_unitary s)]
    rw [e1, e2]
  simp only [hterm] at hT
  rw [← Finset.sum_mul, (unif (d := d)).sum_eq_one, one_mul] at hT
  have e3 : QAlgorithms.vnEntropy ((Nα α hα).apply (diagonal fun x => ρ x x)) =
      ZeroCapacityChannels.vnEntropy (channel α (diagonal fun x => ρ x x)) := rfl
  have e4 : QAlgorithms.vnEntropy (WildeQIT.Degradable.complementaryApply (Nα α hα)
      (diagonal fun x => ρ x x)) =
      ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α (diagonal fun x => ρ x x)) := by
    rw [vn_compl α hα]
  rw [e3, e4] at hT
  exact hT

end Concave

end DM

open DM in
/-- arXiv:2610.03674v1, Sec. 2.4, p. 5. -/
theorem solution (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ)
    (hα : IsPDPC α) (hdeg : IsDegradable α) :
    ∃ p : ZMod d → ℝ, IsProbVec p ∧
      ∀ χ : ZMod d × ZMod d → ℂ, IsUnitVec χ → cohInfo α χ ≤ cohInfo α (chiP p) := by
  obtain ⟨p, hpS, hpmax⟩ := (isCompact_stdSimplex ℝ (ZMod d)).exists_isMaxOn
    ⟨_, ite_eq_mem_stdSimplex ℝ (0 : ZMod d)⟩ (G_cont α).continuousOn
  refine ⟨p, hpS, fun χ hχ => ?_⟩
  have hρ := rhoB_density χ hχ
  set ρ := rhoB χ with hρdef
  set q : ZMod d → ℝ := fun x => (ρ x x).re with hq
  have hq0 : ∀ x, 0 ≤ q x := fun x => (Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := x))).1
  have hqS : q ∈ stdSimplex ℝ (ZMod d) := by
    refine ⟨hq0, ?_⟩
    have h := congrArg Complex.re hρ.2
    rw [Matrix.trace, Complex.re_sum] at h
    simpa using h
  have hdiag : (diagonal fun x => ρ x x) = diagonal (fun x => (q x : ℂ)) := by
    congr 1
    funext x
    have him : (ρ x x).im = 0 := by
      have h := congrFun (congrFun hρ.1.1 x) x
      rw [Matrix.conjTranspose_apply] at h
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · simp [hq]
    · simp [hq, him]
  calc cohInfo α χ = ZeroCapacityChannels.vnEntropy (channel α ρ) -
        ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α ρ) := cohInfo_eq α χ
    _ ≤ ZeroCapacityChannels.vnEntropy (channel α (diagonal fun x => ρ x x)) -
        ZeroCapacityChannels.vnEntropy (PDPCPolar.compl α (diagonal fun x => ρ x x)) :=
        concave_step α hα hdeg ρ hρ
    _ = G α q := by
        rw [hdiag, channel_diag, compl_diag, vn_diag, vn_diag]
        rfl
    _ ≤ G α p := hpmax hqS
    _ = cohInfo α (chiP p) := (cohInfo_chiP α p hpS.1).symm
