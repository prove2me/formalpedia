-- Prove2me | solution 1 for RandQLDPCGV.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:38:04.487487+00:00
-- url     : https://prove2.me/submissions/5df45edc-9d23-4abc-aa72-84d81df66baa

import Mathlib
import Definitions.hex_63.hex_a4.Def_RandQLDPCGV_Quantum

open RandQLDPCGV
open Matrix

namespace H311

variable {p : ℕ} [hp : Fact p.Prime]

theorem p_pos : 0 < p := hp.out.pos

instance : NeZero p := ⟨hp.out.ne_zero⟩

theorem omega_prim : IsPrimitiveRoot (omega p) p := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp p hp.out.ne_zero

theorem omega_pow_p : omega p ^ p = 1 := (omega_prim (p := p)).pow_eq_one

noncomputable def chi (a : ZMod p) : ℂ := omega p ^ a.val

theorem chi_add (a b : ZMod p) : chi (a + b) = chi a * chi b := by
  unfold chi
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) p, pow_add, pow_mul, omega_pow_p, one_pow, mul_one]

theorem chi_zero : chi (0 : ZMod p) = 1 := by unfold chi; simp

theorem chi_norm (a : ZMod p) : ‖chi a‖ = 1 := by
  unfold chi
  rw [norm_pow]
  have : ‖omega p‖ = 1 := (omega_prim (p := p)).norm'_eq_one hp.out.ne_zero
  rw [this, one_pow]

theorem chi_neg (a : ZMod p) : chi (-a) = star (chi a) := by
  have h1 : chi (-a) * chi a = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h2 : star (chi a) * chi a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', chi_norm]; simp
  have hne : chi a ≠ 0 := by
    intro h; have := chi_norm a; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem sum_chi (c : ZMod p) : ∑ a : ZMod p, chi (a * c) = if c = 0 then (p : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [chi_zero, ZMod.card]
  · have hbij : ∑ a : ZMod p, chi (a * c) = ∑ a : ZMod p, chi a :=
      Fintype.sum_equiv ((Equiv.mulRight₀ c hc)) _ _ (fun a => rfl)
    rw [hbij]
    unfold chi
    have key : ∀ m : ℕ, ∑ a : ZMod (m + 1), omega (m + 1) ^ a.val =
        ∑ i ∈ Finset.range (m + 1), omega (m + 1) ^ i := fun m =>
      Fin.sum_univ_eq_sum_range (fun i => omega (m + 1) ^ i) (m + 1)
    have : ∑ a : ZMod p, omega p ^ a.val = ∑ i ∈ Finset.range p, omega p ^ i := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
      subst hm
      exact key m
    rw [this]
    exact (omega_prim (p := p)).geom_sum_eq_zero hp.out.one_lt

theorem ph_norm (a b : ZMod p) : ‖pauliPhase p a b‖ = 1 := by
  unfold pauliPhase
  split_ifs
  · rw [norm_pow, Complex.norm_I, one_pow]
  · simp

theorem pauli1_apply (u : ZMod p × ZMod p) (y x : ZMod p) :
    pauli1 u y x = if y = x + u.1 then pauliPhase p u.1 u.2 * chi (u.2 * x) else 0 := rfl

theorem star_mul_self_eq_one (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', h]; simp

theorem pauli1_unitary (u : ZMod p × ZMod p) : (pauli1 u)ᴴ * pauli1 u = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, pauli1_apply]
  rw [Finset.sum_eq_single (x + u.1)]
  · simp only [if_true]
    by_cases hx : x = x'
    · subst hx
      simp only [if_true]
      have h1 := star_mul_self_eq_one _ (ph_norm u.1 u.2)
      have h2 := star_mul_self_eq_one _ (chi_norm (u.2 * x))
      rw [star_mul']
      linear_combination (star (chi (u.2 * x)) * chi (u.2 * x)) * h1 + h2
    · rw [if_neg (fun h => hx (add_right_cancel h)), if_neg hx, mul_zero]
  · intro y _ hy
    rw [if_neg hy]; simp
  · simp

theorem pauli1_comm (u v : ZMod p × ZMod p) :
    pauli1 u * pauli1 v = chi (u.2 * v.1 - v.2 * u.1) • (pauli1 v * pauli1 u) := by
  ext y x
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [pauli1_apply]
  rw [Finset.sum_eq_single (x + v.1), Finset.sum_eq_single (x + u.1)]
  · simp only [if_true]
    by_cases hy : y = x + v.1 + u.1
    · have hy' : y = x + u.1 + v.1 := by rw [hy]; ring
      rw [if_pos hy, if_pos hy']
      have e1 : chi (u.2 * (x + v.1)) = chi (u.2 * x) * chi (u.2 * v.1) := by rw [← chi_add]; ring_nf
      have e2 : chi (v.2 * (x + u.1)) = chi (v.2 * x) * chi (v.2 * u.1) := by rw [← chi_add]; ring_nf
      have e3 : chi (u.2 * v.1) = chi (u.2 * v.1 - v.2 * u.1) * chi (v.2 * u.1) := by rw [← chi_add]; ring_nf
      rw [e1, e2, e3]
      ring
    · have hy' : ¬ y = x + u.1 + v.1 := by intro h; apply hy; rw [h]; ring
      rw [if_neg hy, if_neg hy']; simp
  · intro z _ hz; rw [if_neg hz]; simp
  · simp
  · intro z _ hz; rw [if_neg hz]; simp
  · simp

theorem pauli1_conj (v w : ZMod p × ZMod p) :
    (pauli1 v)ᴴ * pauli1 w * pauli1 v = chi (w.2 * v.1 - v.2 * w.1) • pauli1 w := by
  rw [Matrix.mul_assoc, pauli1_comm w v, Matrix.mul_smul, ← Matrix.mul_assoc, pauli1_unitary, Matrix.one_mul]

theorem trace_pauli_mul (a : ZMod p × ZMod p) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ((pauli1 a)ᴴ * K).trace = ∑ x : ZMod p, star (pauliPhase p a.1 a.2 * chi (a.2 * x)) * K (x + a.1) x := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, pauli1_apply]
  rw [Finset.sum_eq_single (x + a.1)]
  · simp
  · intro y _ hy; rw [if_neg hy]; simp
  · simp

theorem pauli_expand (K : Matrix (ZMod p) (ZMod p) ℂ) :
    K = ∑ a : ZMod p × ZMod p, pauliCoeff K a • pauli1 a := by
  ext y' x'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pauliCoeff, trace_pauli_mul, pauli1_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (y' - x')]
  · have hy : y' = x' + (y' - x') := by ring
    simp only [if_pos hy]
    -- inner sum over a2
    have e : ∀ a2 : ZMod p, (p : ℂ)⁻¹ * (∑ x : ZMod p, star (pauliPhase p (y' - x') a2 * chi (a2 * x)) *
        K (x + (y' - x')) x) * (pauliPhase p (y' - x') a2 * chi (a2 * x')) =
        (p : ℂ)⁻¹ * ∑ x : ZMod p, chi (a2 * (x' - x)) * K (x + (y' - x')) x := by
      intro a2
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have h1 := star_mul_self_eq_one _ (ph_norm (y' - x') a2)
      have h2 : star (chi (a2 * x)) * chi (a2 * x') = chi (a2 * (x' - x)) := by
        rw [← chi_neg, ← chi_add]; ring_nf
      rw [star_mul']
      calc star (pauliPhase p (y' - x') a2) * star (chi (a2 * x)) * K (x + (y' - x')) x *
            (pauliPhase p (y' - x') a2 * chi (a2 * x'))
          = (star (pauliPhase p (y' - x') a2) * pauliPhase p (y' - x') a2) *
            (star (chi (a2 * x)) * chi (a2 * x')) * K (x + (y' - x')) x := by ring
        _ = chi (a2 * (x' - x)) * K (x + (y' - x')) x := by rw [h1, h2, one_mul]
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_chi]
    rw [Finset.sum_eq_single x']
    · simp only [sub_self, if_true]
      have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [show x' + (y' - x') = y' by ring]
      field_simp
    · intro x _ hx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hx)), zero_mul]
    · simp
  · intro a1 _ ha1
    apply Finset.sum_eq_zero
    intro a2 _
    rw [if_neg]
    · simp
    · intro h; apply ha1; rw [h]; ring
  · simp

section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tprod (F : ι → Matrix (ZMod p) (ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  fun y x => ∏ i, F i (y i) (x i)

theorem tprod_mul (F G : ι → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod F * tprod G = tprod (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tprod]
  rw [Fintype.prod_sum (fun i z => F i (y i) z * G i z (x i))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tprod_conjTranspose (F : ι → Matrix (ZMod p) (ZMod p) ℂ) :
    (tprod F)ᴴ = tprod (fun i => (F i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tprod, star_prod]

theorem tprod_one : tprod (fun _ : ι => (1 : Matrix (ZMod p) (ZMod p) ℂ)) = 1 := by
  ext y x
  simp only [tprod, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tprod_smul (c : ι → ℂ) (F : ι → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod (fun i => c i • F i) = (∏ i, c i) • tprod F := by
  ext y x
  simp only [tprod, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem tprod_sum {A : Type} [Fintype A] (g : ι → A → ℂ) (P : A → Matrix (ZMod p) (ZMod p) ℂ) :
    tprod (fun i => ∑ a, g i a • P a) = ∑ w : ι → A, (∏ i, g i (w i)) • tprod (fun i => P (w i)) := by
  ext y x
  simp only [tprod, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum (fun i a => g i a * P a (y i) (x i))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem pauliMat_eq (u : QV p ι) : pauliMat u = tprod (fun i => pauli1 (u i)) := rfl

theorem pauliMat_unitary (u : QV p ι) : (pauliMat u)ᴴ * pauliMat u = 1 := by
  rw [pauliMat_eq, tprod_conjTranspose, tprod_mul]
  simp_rw [pauli1_unitary]
  exact tprod_one

theorem chi_sum (s : Finset ι) (f : ι → ZMod p) : ∏ i ∈ s, chi (f i) = chi (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, chi_add]

theorem pauliMat_conj (v w : QV p ι) :
    (pauliMat v)ᴴ * pauliMat w * pauliMat v = chi (symp v w) • pauliMat w := by
  rw [pauliMat_eq, pauliMat_eq, tprod_conjTranspose, tprod_mul, tprod_mul]
  simp_rw [pauli1_conj]
  rw [tprod_smul, chi_sum]
  congr 2
  simp only [symp, LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end Tensor

section Transport
variable {N : ℕ}

theorem pauliMat_unitary' (u : QV p (Fin N)) : pauliMat u * (pauliMat u)ᴴ = 1 :=
  mul_eq_one_comm.mp (pauliMat_unitary u)

theorem pauliMat_comm (v w : QV p (Fin N)) :
    pauliMat w * pauliMat v = chi (symp v w) • (pauliMat v * pauliMat w) := by
  have h := pauliMat_conj v w
  have : pauliMat v * ((pauliMat v)ᴴ * pauliMat w * pauliMat v) = pauliMat w * pauliMat v := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliMat_unitary', Matrix.one_mul]
  rw [← this, h, Matrix.mul_smul]

theorem unitary_inner (M : Matrix (Fin N → ZMod p) (Fin N → ZMod p) ℂ) (hM : Mᴴ * M = 1)
    (x y : EuclideanSpace ℂ (Fin N → ZMod p)) :
    inner ℂ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M y) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  show (M *ᵥ WithLp.ofLp y) ⬝ᵥ star (M *ᵥ WithLp.ofLp x) = WithLp.ofLp y ⬝ᵥ star (WithLp.ofLp x)
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM,
    Matrix.one_mulVec, dotProduct_comm]

/-- The isometry of `ℂ^{F_p^N}` given by `P(v)`. -/
noncomputable def Uv (v : QV p (Fin N)) :
    EuclideanSpace ℂ (Fin N → ZMod p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N → ZMod p) :=
  LinearIsometryEquiv.ofSurjective
    (LinearMap.isometryOfInner (Matrix.toEuclideanLin (pauliMat v)) (unitary_inner _ (pauliMat_unitary v)))
    (by
      intro y
      refine ⟨Matrix.toEuclideanLin (pauliMat v)ᴴ y, ?_⟩
      show WithLp.toLp 2 (pauliMat v *ᵥ WithLp.ofLp (WithLp.toLp 2 ((pauliMat v)ᴴ *ᵥ WithLp.ofLp y))) = y
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, pauliMat_unitary', Matrix.one_mulVec, WithLp.toLp_ofLp])

theorem toE_mul (A B : Matrix (Fin N → ZMod p) (Fin N → ZMod p) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  apply LinearMap.ext; intro x
  show WithLp.toLp 2 ((A * B) *ᵥ WithLp.ofLp x) = WithLp.toLp 2 (A *ᵥ WithLp.ofLp (WithLp.toLp 2 (B *ᵥ WithLp.ofLp x)))
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem toE_smul (c : ℂ) (A : Matrix (Fin N → ZMod p) (Fin N → ZMod p) ℂ) :
    Matrix.toEuclideanLin (c • A) = c • Matrix.toEuclideanLin A := map_smul _ c A

theorem Uv_apply (v : QV p (Fin N)) (x : EuclideanSpace ℂ (Fin N → ZMod p)) :
    Uv v x = Matrix.toEuclideanLin (pauliMat v) x := rfl

theorem Uv_symm_apply (v : QV p (Fin N)) (y : EuclideanSpace ℂ (Fin N → ZMod p)) :
    (Uv v).symm y = Matrix.toEuclideanLin (pauliMat v)ᴴ y := by
  apply (Uv v).injective
  rw [LinearIsometryEquiv.apply_symm_apply, Uv_apply]
  show y = WithLp.toLp 2 (pauliMat v *ᵥ WithLp.ofLp (WithLp.toLp 2 ((pauliMat v)ᴴ *ᵥ WithLp.ofLp y)))
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, pauliMat_unitary', Matrix.one_mulVec, WithLp.toLp_ofLp]

theorem mem_shifted {t : ℕ} (u : Fin t → QV p (Fin N)) (s : Fin t → ZMod p)
    (ψ : EuclideanSpace ℂ (Fin N → ZMod p)) :
    ψ ∈ shiftedCode u s ↔ ∀ j, Matrix.toEuclideanLin (pauliMat (u j)) ψ = chi (s j) • ψ := by
  unfold shiftedCode
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  rfl

theorem shifted_map {t : ℕ} (u : Fin t → QV p (Fin N)) (v : QV p (Fin N)) :
    (shiftedCode u 0).map ((Uv v).toLinearEquiv : EuclideanSpace ℂ (Fin N → ZMod p) →ₗ[ℂ] _) =
      shiftedCode u (syndrome u v) := by
  ext φ
  rw [Submodule.mem_map, mem_shifted]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rw [mem_shifted] at hψ
    intro j
    have hc := pauliMat_comm v (u j)
    show Matrix.toEuclideanLin (pauliMat (u j)) (Matrix.toEuclideanLin (pauliMat v) ψ) =
      chi (syndrome u v j) • Matrix.toEuclideanLin (pauliMat v) ψ
    rw [← LinearMap.comp_apply, ← toE_mul, hc, toE_smul, toE_mul, LinearMap.smul_apply, LinearMap.comp_apply,
      hψ j, Pi.zero_apply, chi_zero, one_smul]
    rfl
  · intro hφ
    refine ⟨(Uv v).symm φ, ?_, by simp⟩
    rw [mem_shifted]
    intro j
    rw [Uv_symm_apply, Pi.zero_apply, chi_zero, one_smul]
    set χ := chi (symp v (u j)) with hχ
    have h1 : (pauliMat v)ᴴ * pauliMat (u j) = χ • (pauliMat (u j) * (pauliMat v)ᴴ) := by
      have := congrArg (fun M => M * (pauliMat v)ᴴ) (pauliMat_conj v (u j))
      rw [Matrix.mul_assoc ((pauliMat v)ᴴ * pauliMat (u j)), pauliMat_unitary', Matrix.mul_one,
        Matrix.smul_mul] at this
      exact this
    have hχ1 : star χ * χ = 1 := star_mul_self_eq_one _ (chi_norm _)
    have h2 : pauliMat (u j) * (pauliMat v)ᴴ = star χ • ((pauliMat v)ᴴ * pauliMat (u j)) := by
      rw [h1, smul_smul, hχ1, one_smul]
    have hφj := hφ j
    show Matrix.toEuclideanLin (pauliMat (u j)) (Matrix.toEuclideanLin (pauliMat v)ᴴ φ) =
      Matrix.toEuclideanLin (pauliMat v)ᴴ φ
    rw [← LinearMap.comp_apply, ← toE_mul, h2, toE_smul, toE_mul, LinearMap.smul_apply, LinearMap.comp_apply,
      hφj, map_smul, smul_smul]
    have : syndrome u v j = symp v (u j) := rfl
    rw [this, ← hχ, hχ1, one_smul]

theorem codeState_shift {t : ℕ} (u : Fin t → QV p (Fin N)) (v : QV p (Fin N)) :
    codeState (shiftedCode u (syndrome u v)) = pauliMat v * codeState (shiftedCode u 0) * (pauliMat v)ᴴ := by
  rw [← shifted_map u v]
  unfold codeState
  rw [LinearEquiv.finrank_map_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply, toE_mul, toE_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Submodule.starProjection_map_apply (Uv v) (shiftedCode u 0) x, Uv_symm_apply]
  rfl

end Transport

end H311

namespace H311

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

theorem char_orth (d : QV p (Fin N)) :
    ∑ v : QV p (Fin N), chi (symp v d) = if d = 0 then (p : ℂ) ^ (2 * N) else 0 := by
  have h1 : ∀ v : QV p (Fin N), chi (symp v d) = ∏ i, chi ((v i).1 * (d i).2 - (v i).2 * (d i).1) := by
    intro v
    rw [chi_sum]
    rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (a : ZMod p × ZMod p) => chi (a.1 * (d i).2 - a.2 * (d i).1))]
  have h2 : ∀ i, ∑ a : ZMod p × ZMod p, chi (a.1 * (d i).2 - a.2 * (d i).1) =
      if d i = 0 then (p : ℂ) ^ 2 else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    have e : ∀ a1 a2 : ZMod p, chi (a1 * (d i).2 - a2 * (d i).1) = chi (a1 * (d i).2) * chi (a2 * (-(d i).1)) := by
      intro a1 a2; rw [← chi_add]; ring_nf
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, sum_chi]
    by_cases h : d i = 0
    · rw [if_pos h]
      have h1' : (d i).2 = 0 := by rw [h]; rfl
      have h2' : -(d i).1 = 0 := by rw [h]; simp
      rw [if_pos h1', if_pos h2']; ring
    · rw [if_neg h]
      by_cases h1' : (d i).2 = 0
      · have h2' : ¬ -(d i).1 = 0 := by
          intro hh; apply h; ext
          · simpa using hh
          · simpa using h1'
        rw [if_neg h2', mul_zero]
      · rw [if_neg h1', zero_mul]
  simp_rw [h2]
  by_cases hd : d = 0
  · rw [if_pos hd]
    simp only [hd, Pi.zero_apply, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · rw [if_neg hd]
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hd (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

theorem tK_expand {r : ℕ} (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ) (f : Fin N → Fin r) :
    tensorKraus (ι := Fin N) K f =
      ∑ w : QV p (Fin N), (∏ i, pauliCoeff (K (f i)) (w i)) • pauliMat w := by
  have : tensorKraus (ι := Fin N) K f = tprod (fun i => K (f i)) := rfl
  rw [this]
  conv_lhs => rw [show (fun i => K (f i)) = fun i => ∑ a, pauliCoeff (K (f i)) a • pauli1 a from
    funext (fun i => pauli_expand (K (f i)))]
  rw [tprod_sum]
  rfl

theorem conj_tK {r : ℕ} (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ) (f : Fin N → Fin r) (v : QV p (Fin N)) :
    (pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f * pauliMat v =
      ∑ w : QV p (Fin N), ((∏ i, pauliCoeff (K (f i)) (w i)) * chi (symp v w)) • pauliMat w := by
  rw [tK_expand, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, pauliMat_conj, smul_smul]

end H311

namespace H311

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

theorem trace_term {t r r₀ : ℕ} (u : Fin t → QV p (Fin N)) (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ)
    (B : Fin r₀ → Matrix (Fin N → ZMod p) (Fin N → ZMod p) ℂ) (v : QV p (Fin N)) (i : Fin r₀)
    (f : Fin N → Fin r) :
    (codeState (shiftedCode u (syndrome u v)) *
        ((pauliMat v * B i * (pauliMat v)ᴴ) * tensorKraus (ι := Fin N) K f)).trace =
      ∑ w : QV p (Fin N), ((∏ j, pauliCoeff (K (f j)) (w j)) *
        (codeState (shiftedCode u 0) * B i * pauliMat w).trace) * chi (symp v w) := by
  rw [codeState_shift]
  have hu : (pauliMat v)ᴴ * pauliMat v = 1 := pauliMat_unitary v
  have e1 : pauliMat v * codeState (shiftedCode u 0) * (pauliMat v)ᴴ *
      (pauliMat v * B i * (pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f) =
      pauliMat v * (codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f)) := by
    calc pauliMat v * codeState (shiftedCode u 0) * (pauliMat v)ᴴ *
          (pauliMat v * B i * (pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f)
        = pauliMat v * codeState (shiftedCode u 0) * ((pauliMat v)ᴴ * pauliMat v) * B i *
          (pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f := by
          simp only [Matrix.mul_assoc]
      _ = pauliMat v * (codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f)) := by
          rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm]
  have e2 : codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f) * pauliMat v =
      codeState (shiftedCode u 0) * B i * ((pauliMat v)ᴴ * tensorKraus (ι := Fin N) K f * pauliMat v) := by
    simp only [Matrix.mul_assoc]
  rw [e2, conj_tK, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem sum_sq_char (a : QV p (Fin N) → ℂ) :
    ∑ v : QV p (Fin N), ‖∑ w, a w * chi (symp v w)‖ ^ 2 = (p : ℝ) ^ (2 * N) * ∑ w, ‖a w‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = star z * z := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
  simp_rw [hsq]
  have hexp : ∀ v : QV p (Fin N), star (∑ w, a w * chi (symp v w)) * (∑ w, a w * chi (symp v w)) =
      ∑ w, ∑ w', star (a w) * a w' * chi (symp v (w' - w)) := by
    intro v
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
    rw [star_mul', ← chi_neg, map_sub, sub_eq_add_neg, chi_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun w _ => Finset.sum_comm)]
  have e : ∀ w w' : QV p (Fin N), ∑ v : QV p (Fin N), star (a w) * a w' * chi (symp v (w' - w)) =
      star (a w) * a w' * (if w' - w = 0 then (p : ℂ) ^ (2 * N) else 0) := by
    intro w w'
    rw [← Finset.mul_sum, char_orth]
  simp_rw [e]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_eq_single w]
  · rw [sub_self, if_pos rfl]; ring
  · intro w' _ hw'; rw [if_neg (sub_ne_zero.mpr hw'), mul_zero]
  · simp

end H311

open H311 in
theorem solution {p : ℕ} [Fact p.Prime] {N t r r₀ : ℕ} (u : Fin t → QV p (Fin N))
    (hu : LinearIndependent (ZMod p) u)
    (hiso : IsIsotropic (Submodule.span (ZMod p) (Set.range u)))
    (K : Fin r → Matrix (ZMod p) (ZMod p) ℂ) (hK : IsChannel K)
    (B : Fin r₀ → Matrix (Fin N → ZMod p) (Fin N → ZMod p) ℂ) (hB : IsChannel B) :
    (∑ v : QV p (Fin N), entFidelity (codeState (shiftedCode u (syndrome u v)))
        (composeKraus (fun i => pauliMat v * B i * (pauliMat v)ᴴ)
          (tensorKraus (ι := Fin N) K))) / (p : ℝ) ^ (2 * N) =
      entFidelity (codeState (shiftedCode u 0))
        (composeKraus B (tensorKraus (ι := Fin N) (pauliPartKraus K))) := by
  classical
  set σ0 := codeState (shiftedCode u 0) with hσ0
  set τ : Fin r₀ → QV p (Fin N) → ℂ := fun i w => (σ0 * B i * pauliMat w).trace with hτ
  set c : (Fin N → Fin r) → QV p (Fin N) → ℂ := fun f w => ∏ j, pauliCoeff (K (f j)) (w j) with hc
  have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * N) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  -- left side
  have hL : ∀ v : QV p (Fin N), entFidelity (codeState (shiftedCode u (syndrome u v)))
      (composeKraus (fun i => pauliMat v * B i * (pauliMat v)ᴴ) (tensorKraus (ι := Fin N) K)) =
      ∑ x : Fin r₀ × (Fin N → Fin r), ‖∑ w, (c x.2 w * τ x.1 w) * chi (symp v w)‖ ^ 2 := by
    intro v
    unfold entFidelity composeKraus
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [trace_term u K B v x.1 x.2]
  simp_rw [hL]
  rw [Finset.sum_comm]
  simp_rw [sum_sq_char]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hpos.ne']
  -- right side
  have hR : ∀ x : Fin r₀ × QV p (Fin N),
      ‖(σ0 * composeKraus B (tensorKraus (ι := Fin N) (pauliPartKraus K)) x).trace‖ ^ 2 =
      (∏ j, pauliPart K (x.2 j)) * ‖τ x.1 x.2‖ ^ 2 := by
    intro x
    have htk : tensorKraus (ι := Fin N) (pauliPartKraus K) x.2 =
        (∏ j, ((Real.sqrt (pauliPart K (x.2 j)) : ℝ) : ℂ)) • pauliMat x.2 := by
      have : tensorKraus (ι := Fin N) (pauliPartKraus K) x.2 =
          tprod (fun j => ((Real.sqrt (pauliPart K (x.2 j)) : ℝ) : ℂ) • pauli1 (x.2 j)) := rfl
      rw [this, tprod_smul]
      rfl
    unfold composeKraus
    rw [htk, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow, norm_prod]
    congr 1
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have h0 : 0 ≤ pauliPart K (x.2 j) := Finset.sum_nonneg (fun _ _ => by positivity)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]
    · simp only [hτ, Matrix.mul_assoc]
  unfold entFidelity
  simp_rw [hR]
  -- compare
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e1 : ∀ f : Fin N → Fin r, ∑ w : QV p (Fin N), ‖c f w * τ i w‖ ^ 2 =
      ∑ w : QV p (Fin N), (∏ j, ‖pauliCoeff (K (f j)) (w j)‖ ^ 2) * ‖τ i w‖ ^ 2 := by
    intro f
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [norm_mul, mul_pow, hc]
    simp only [norm_prod, Finset.prod_pow]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  unfold pauliPart
  rw [Fintype.prod_sum (fun j κ => ‖pauliCoeff (K κ) (w j)‖ ^ 2)]
