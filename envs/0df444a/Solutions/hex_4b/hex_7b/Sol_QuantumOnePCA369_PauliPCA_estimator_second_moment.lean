-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.estimator_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:20:28.049933+00:00
-- url     : https://prove2.me/submissions/5e6571bd-9704-4509-b8d8-b3e375f88bb5

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_00.hex_fb.Def_QuantumOnePCA369_PauliPCA_ProjectedPauli
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_20.hex_0b.Def_QuantumOnePCA369_PauliPCA_SubspaceTomography
import Theorems.hex_03.hex_97.Thm_QuantumOnePCA369_PauliPCA_projected_pauli_correct
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
noncomputable def sitePauli (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (if a = 1 ∧ b = 1 then Complex.I else 1) • pauliXZ a b
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
lemma iPow_bit (a b : ZMod 2) :
    iPow ((a.val * b.val : ZMod 4)) = if a = 1 ∧ b = 1 then Complex.I else 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 1 from by decide]
    simp
lemma zval1 : (1 : ZMod 2).val = 1 := rfl
lemma ztwo : (2 : ZMod 2) = 0 := rfl
lemma zoneone : (1 : ZMod 2) + 1 = 0 := rfl
lemma zone_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zzero_ne : (0 : ZMod 2) ≠ 1 := by decide
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensorQ_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ (fun j => c j • M j) = (∏ j, c j) • tensorQ M := by
  ext a b; simp [tensorQ, Finset.prod_mul_distrib]
lemma pauli_eq_tensor {m : ℕ} (x z : Bits m) :
    pauli x z = tensorQ (fun t => sitePauli (x t) (z t)) := by
  unfold pauli sitePauli dot4
  rw [tensorQ_smul, iPow_sum]
  simp only [iPow_bit]
lemma site_complete (d c a b : ZMod 2) :
    ∑ q : ZMod 2 × ZMod 2, sitePauli q.1 q.2 d c * sitePauli q.1 q.2 a b =
      if c = a ∧ d = b then 2 else 0 := by
  rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
  rcases zmod2_cases d with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, sgn, Matrix.mul_apply, zval1, ztwo, zoneone,
      zone_ne, zzero_ne] <;> norm_num [Complex.ext_iff]
lemma prod_site_eq {m : ℕ} (c d a b : Bits m) :
    (∏ t, (if c t = a t ∧ d t = b t then (2 : ℂ) else 0)) =
      if c = a ∧ d = b then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · apply Finset.prod_eq_zero_iff.mpr
    by_contra hc; push Not at hc
    apply h
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · have := hc t (Finset.mem_univ _); split_ifs at this with h' <;> simp_all
    · have := hc t (Finset.mem_univ _); split_ifs at this with h' <;> simp_all
lemma sum_xz_eq {m : ℕ} (F : Bits m → Bits m → ℂ) :
    ∑ x, ∑ z, F x z = ∑ f : Fin m → ZMod 2 × ZMod 2, F (fun t => (f t).1) (fun t => (f t).2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod 2)
    (fun _ => ZMod 2)).symm _ _ (fun _ => rfl))
theorem pauli_complete {m : ℕ} (B : Matrix (Bits m) (Bits m) ℂ) :
    ∑ x, ∑ z, (B * pauli x z).trace • pauli x z = ((2 : ℂ) ^ m) • B := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli_eq_tensor, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  have key : ∀ c d : Bits m, ∑ x : Bits m, ∑ z : Bits m,
      B c d * tensorQ (fun t => sitePauli (x t) (z t)) d c *
        tensorQ (fun t => sitePauli (x t) (z t)) a b =
      B c d * (if c = a ∧ d = b then (2 : ℂ) ^ m else 0) := by
    intro c d
    rw [sum_xz_eq]
    simp only [tensorQ, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← prod_site_eq]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t (q : ZMod 2 × ZMod 2) =>
      sitePauli q.1 q.2 (d t) (c t) * sitePauli q.1 q.2 (a t) (b t))]
    simp only [site_complete]
  calc _ = ∑ p : Bits m × Bits m, ∑ q : Bits m × Bits m,
        B q.1 q.2 * tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) q.2 q.1 *
          tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) a b := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : Bits m × Bits m, ∑ p : Bits m × Bits m,
        B q.1 q.2 * tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) q.2 q.1 *
          tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) a b := Finset.sum_comm
    _ = ∑ q : Bits m × Bits m, B q.1 q.2 * (if q.1 = a ∧ q.2 = b then (2 : ℂ) ^ m else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← key, Fintype.sum_prod_type]
    _ = 2 ^ m * B a b := by
          rw [Fintype.sum_eq_single (a, b)]
          · simp [mul_comm]
          · intro q hq
            have : ¬ (q.1 = a ∧ q.2 = b) := fun h => hq (Prod.ext h.1 h.2)
            simp [this]
lemma tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp [tensorQ, Matrix.conjTranspose_apply, star_prod]
lemma obs_herm (b : PauliBasis) : b.obsᴴ = b.obs := by
  cases b <;> ext u v <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, sgn, zval1,
      zoneone, zone_ne, zzero_ne]
lemma sgn_star (y : ZMod 2) : star (sgn y) = sgn y := by
  rcases zmod2_cases y with rfl | rfl <;> simp [sgn, zval1]
lemma proj_herm (b : PauliBasis) (y : ZMod 2) : (b.proj y)ᴴ = b.proj y := by
  unfold PauliBasis.proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    obs_herm, Matrix.conjTranspose_one, sgn_star]
  simp
lemma born_cast {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.IsHermitian)
    (θ : PauliSetting n) (y : Bits n) :
    ((bornProb ρ θ y : ℝ) : ℂ) = (ρ * tensorQ (fun j => (θ j).proj (y j))).trace := by
  unfold bornProb
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, tensorQ_conjTranspose, hρ.eq]
  simp only [proj_herm]
  exact Matrix.trace_mul_comm _ _
lemma tensor_sum {n : ℕ} (θ : PauliSetting n) (h : Fin n → ZMod 2 → ℂ) :
    ∑ y : Bits n, (∏ i, h i (y i)) • tensorQ (fun i => (θ i).proj (y i)) =
      tensorQ (fun i => ∑ β, h i β • (θ i).proj β) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorQ]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]
lemma zproj_apply (s u v : ZMod 2) :
    PauliBasis.Z.proj s u v = if u = s ∧ v = s then 1 else 0 := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases u with rfl | rfl <;>
    rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliZ, sgn, zval1, zone_ne, zzero_ne] <;> norm_num
lemma site_sum (a b : ZMod 2) :
    ∑ β, (if a = 0 ∧ b = 0 then 1 else sgn β) • (siteBasis a b).proj β = sitePauli a b := by
  rw [sum_zmod2]
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [siteBasis, PauliBasis.proj, PauliBasis.obs, sitePauli, pauliXZ, pauliX, pauliY, pauliZ,
      sgn, zval1, zoneone, zone_ne, zzero_ne, Matrix.mul_apply, sum_zmod2] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> norm_num
lemma prefixBits_eq {ℓ m : ℕ} (y : Bits (ℓ + m)) :
    prefixBits ℓ y = fun i => y (Fin.castAdd m i) := by
  funext i; simp only [prefixBits, dif_pos (show i.val < ℓ + m by omega)]; rfl
lemma suffixBits_eq {ℓ m : ℕ} (y : Bits (ℓ + m)) :
    suffixBits ℓ m y = fun t => y (Fin.natAdd ℓ t) := by
  funext t; simp only [suffixBits, dif_pos (show ℓ + t.val < ℓ + m by omega)]; rfl
lemma joinBits_eq {ℓ m : ℕ} (s : Bits ℓ) (y : Bits m) :
    joinBits (ℓ + m) s y = Fin.append s y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · simp [joinBits, Fin.append_left]
  · simp only [joinBits, Fin.append_right, Fin.val_natAdd]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; simp
noncomputable def hW {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) : Fin (ℓ + m) → ZMod 2 → ℂ :=
  Fin.addCases (fun i β => if β = s i then 1 else 0)
    (fun t β => if x t = 0 ∧ z t = 0 then 1 else sgn β)
lemma g_eq {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) :
    (if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y =
      ∏ i, hW s x z i (y i) := by
  rw [Fin.prod_univ_add]
  simp only [hW, Fin.addCases_left, Fin.addCases_right, pauliOutcome, suffixBits_eq,
    prefixBits_eq]
  congr 1
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma setting_left {ℓ m : ℕ} (x z : Bits m) (i : Fin ℓ) :
    alg3Setting (ℓ + m) ℓ m x z (Fin.castAdd m i) = PauliBasis.Z := by
  simp [alg3Setting]
lemma setting_right {ℓ m : ℕ} (x z : Bits m) (t : Fin m) :
    alg3Setting (ℓ + m) ℓ m x z (Fin.natAdd ℓ t) = siteBasis (x t) (z t) := by
  simp only [alg3Setting, Fin.val_natAdd]
  rw [if_neg (by omega), dif_pos (by omega)]
  congr <;> omega
theorem born_alg3 {ℓ m : ℕ} {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : ρ.IsHermitian)
    (s : Bits ℓ) (x z : Bits m) :
    ∑ y, ((bornProb ρ (alg3Setting (ℓ + m) ℓ m x z) y : ℝ) : ℂ) *
        ((if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y) =
      (prefixBlock ℓ m ρ s * pauli x z).trace := by
  simp only [born_cast hρ, g_eq]
  have h1 : ∀ y : Bits (ℓ + m), (ρ * tensorQ (fun j => (alg3Setting (ℓ + m) ℓ m x z j).proj (y j))).trace *
      ∏ i, hW s x z i (y i) =
      (ρ * ((∏ i, hW s x z i (y i)) • tensorQ (fun j => (alg3Setting (ℓ + m) ℓ m x z j).proj (y j)))).trace := by
    intro y; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, tensor_sum, pauli_eq_tensor]
  have hsum : ∀ F : Bits (ℓ + m) → ℂ, ∑ a, F a = ∑ p : Bits ℓ, ∑ q : Bits m, F (Fin.append p q) := by
    intro F
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv ℓ m) _ _ (fun _ => rfl)).symm
  have hent : ∀ (p p' : Bits ℓ) (q q' : Bits m),
      tensorQ (fun i => ∑ β, hW s x z i β • (alg3Setting (ℓ + m) ℓ m x z i).proj β)
        (Fin.append p' q') (Fin.append p q) =
      (if p' = s ∧ p = s then 1 else 0) * tensorQ (fun t => sitePauli (x t) (z t)) q' q := by
    intro p p' q q'
    unfold tensorQ
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, setting_left, setting_right, hW,
      Fin.addCases_left, Fin.addCases_right, site_sum]
    simp only [ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zproj_apply]
    congr 1
    rw [Fintype.prod_boole]
    simp only [funext_iff, ← forall_and]
    congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, prefixBlock, joinBits_eq]
  rw [hsum]
  simp only [hsum, hent]
  rw [Fintype.sum_eq_single s]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single s]
    · simp
    · intro p' hp'; simp [hp']
  · intro p hp; simp [hp]
lemma tensorQ_one {n : ℕ} : tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma proj_sum (b : PauliBasis) : ∑ β, b.proj β = 1 := by
  rw [sum_zmod2]
  simp only [PauliBasis.proj, sgn, ZMod.val_zero, zval1, pow_zero, pow_one, one_smul, neg_smul]
  rw [← smul_add]
  ext u v; simp [Matrix.add_apply, Matrix.smul_apply]; ring
theorem born_sum_one {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, ((bornProb ρ θ y : ℝ) : ℂ) = 1 := by
  simp only [born_cast hρ.1.isHermitian]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  have := tensor_sum θ (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_smul] at this
  rw [this]
  simp only [proj_sum, tensorQ_one, Matrix.mul_one, hρ.2]
theorem marg_scalar {C B : Type*} [Fintype C] [DecidableEq C] [Fintype B]
    (w : C → B → ℂ) (hw : ∀ c, ∑ b, w c b = 1) (c₀ : C) (g : B → ℂ) :
    ∑ y : C → B, (∏ c, w c (y c)) * g (y c₀) = ∑ b, w c₀ b * g b := by
  have h1 : ∀ y : C → B, (∏ c, w c (y c)) * g (y c₀) =
      ∏ c, (w c (y c) * if c = c₀ then g (y c) else 1) := by
    intro y; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
  simp only [h1]
  rw [← Fintype.prod_sum (fun c b => w c b * if c = c₀ then g b else 1)]
  have h2 : ∀ c, ∑ b, (w c b * if c = c₀ then g b else 1) =
      if c = c₀ then ∑ b, w c₀ b * g b else 1 := by
    intro c; split_ifs with h
    · subst h; rfl
    · simp [hw]
  simp only [h2, Finset.prod_ite_eq', Finset.mem_univ, if_true]
theorem marg {C B V : Type*} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [AddCommMonoid V] [Module ℂ V]
    (w : C → B → ℂ) (hw : ∀ c, ∑ b, w c b = 1) (c₀ : C) (g : B → V) :
    ∑ y : C → B, (∏ c, w c (y c)) • g (y c₀) = ∑ b, w c₀ b • g b := by
  have h1 : ∀ y : C → B, g (y c₀) = ∑ b, (if y c₀ = b then (1 : ℂ) else 0) • g b := by
    intro y; simp [ite_smul, Finset.sum_ite_eq]
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, marg_scalar w hw c₀ (fun b' => if b' = b then (1 : ℂ) else 0)]
  simp
lemma sum_shift {m : ℕ} {V : Type*} [AddCommMonoid V] (v : Bits m) (H : Bits m → V) :
    ∑ c, H (v + c) = ∑ z, H z :=
  Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun _ => rfl)
theorem unbiased_core {ℓ m k₀ R : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (hρ : IsDensity ρ) (r : Fin R) (j s : Bits ℓ) :
    ∑ rnd : Fin R → SymF2 m × Bits m, ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
      ((((Fintype.card (Fin R → SymF2 m × Bits m) : ℝ)⁻¹ *
          ∏ c, bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ) •
        ∑ x : Bits m,
            ((if prefixBits ℓ (out (r, x, j)) = s then (1 : ℂ) else 0) *
                pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) (out (r, x, j))) •
              ((U s).conjTranspose * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s)) =
      (U s).conjTranspose * prefixBlock ℓ m ρ s * U s := by
  classical
  set S := SymF2 m × Bits m
  have step1 : ∀ rnd : Fin R → S,
      ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
        ((((Fintype.card (Fin R → S) : ℝ)⁻¹ *
          ∏ c, bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ) •
        ∑ x : Bits m,
            ((if prefixBits ℓ (out (r, x, j)) = s then (1 : ℂ) else 0) *
                pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) (out (r, x, j))) •
              ((U s).conjTranspose * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s)) =
      ((Fintype.card (Fin R → S) : ℂ)⁻¹) • ∑ x : Bits m,
        (prefixBlock ℓ m ρ s * pauli x ((rnd r).1.1.mulVec x + (rnd r).2)).trace •
          ((U s).conjTranspose * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s) := by
    intro rnd
    rw [Finset.smul_sum]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_prod, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have hm := marg_scalar (C := Fin R × Bits m × Bits ℓ) (B := Bits (ℓ + m))
      (fun c b => ((bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) b : ℝ) : ℂ))
      (fun c => born_sum_one hρ _) (r, x, j)
      (fun b => (if prefixBits ℓ b = s then (1 : ℂ) else 0) *
        pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) b)
    beta_reduce at hm
    refine hm.trans ?_
    exact born_alg3 hρ.1.isHermitian s x _
  rw [Finset.sum_congr rfl fun rnd _ => step1 rnd]
  set G : S → Matrix (Fin k₀) (Fin k₀) ℂ := fun b => ∑ x : Bits m,
        (prefixBlock ℓ m ρ s * pauli x (b.1.1.mulVec x + b.2)).trace •
          ((U s).conjTranspose * pauli x (b.1.1.mulVec x + b.2) * U s) with hG
  have hS : (Fintype.card S : ℂ) ≠ 0 := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨(⟨0, by simp [Matrix.IsSymm]⟩, 0)⟩
    exact_mod_cast this.ne'
  have hcard : ∀ rnd : Fin R → S, ((Fintype.card (Fin R → S) : ℂ)⁻¹) • G (rnd r) =
      (∏ c : Fin R, (fun (_ : Fin R) (_ : S) => (Fintype.card S : ℂ)⁻¹) c (rnd c)) • G (rnd r) := by
    intro rnd
    congr 1
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Nat.cast_pow, inv_pow]
  rw [Finset.sum_congr rfl fun rnd _ => hcard rnd]
  rw [marg (fun (_ : Fin R) (_ : S) => (Fintype.card S : ℂ)⁻¹) (fun _ => by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) r G]
  rw [← Finset.smul_sum, Fintype.sum_prod_type]
  have hA : ∀ A : SymF2 m, ∑ c : Bits m, G (A, c) =
      (U s).conjTranspose * (((2 : ℂ) ^ m) • prefixBlock ℓ m ρ s) * U s := by
    intro A
    simp only [hG]
    rw [Finset.sum_comm]
    rw [← pauli_complete]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_shift (A.1.mulVec x) (fun z => (prefixBlock ℓ m ρ s * pauli x z).trace •
      ((U s).conjTranspose * pauli x z * U s))
  simp only [hA, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have : (Fintype.card S : ℂ)⁻¹ * ((Fintype.card (SymF2 m) : ℂ) * 2 ^ m) = 1 := by
    rw [inv_mul_eq_one₀ hS]
    simp [S, Fintype.card_prod, Fintype.card_fun]
  rw [← mul_assoc] at this
  rw [this, one_smul]
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
lemma pauli_entry_complete {m : ℕ} (a b c d : Bits m) :
    ∑ x : Bits m, ∑ z : Bits m, pauli x z d c * pauli x z a b =
      if c = a ∧ d = b then (2 : ℂ) ^ m else 0 := by
  simp only [pauli_eq_tensor]
  rw [sum_xz_eq]
  simp only [tensorQ]
  rw [← prod_site_eq]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t (q : ZMod 2 × ZMod 2) =>
    sitePauli q.1 q.2 (d t) (c t) * sitePauli q.1 q.2 (a t) (b t))]
  simp only [site_complete]
theorem twirl {m : ℕ} (Y : Matrix (Bits m) (Bits m) ℂ) :
    ∑ x : Bits m, ∑ z : Bits m, pauli x z * Y * pauli x z = ((2 : ℂ) ^ m * Y.trace) • 1 := by
  ext a b
  have e1 : ∀ x z : Bits m, (pauli x z * Y * pauli x z) a b =
      ∑ q : Bits m × Bits m, Y q.1 q.2 * (pauli x z q.2 b * pauli x z a q.1) := by
    intro x z
    rw [Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  calc (∑ x : Bits m, ∑ z : Bits m, pauli x z * Y * pauli x z) a b
      = ∑ p : Bits m × Bits m, ∑ q : Bits m × Bits m,
          Y q.1 q.2 * (pauli p.1 p.2 q.2 b * pauli p.1 p.2 a q.1) := by
        simp only [Matrix.sum_apply, e1, Fintype.sum_prod_type]
    _ = ∑ q : Bits m × Bits m, ∑ p : Bits m × Bits m,
          Y q.1 q.2 * (pauli p.1 p.2 q.2 b * pauli p.1 p.2 a q.1) := by rw [Finset.sum_comm]
    _ = ∑ q : Bits m × Bits m, Y q.1 q.2 * (if b = a ∧ q.2 = q.1 then (2 : ℂ) ^ m else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, Fintype.sum_prod_type, pauli_entry_complete]
    _ = _ := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
        rw [Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          simp [Finset.mul_sum, mul_comm]
        · simp [Ne.symm hab, hab]
lemma site_herm (a b : ZMod 2) : (sitePauli a b)ᴴ = sitePauli a b := by
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, Matrix.conjTranspose_apply, Matrix.mul_apply,
      sum_zmod2, sgn, zval1, zoneone, zone_ne, zzero_ne]
lemma site_sq (a b : ZMod 2) : sitePauli a b * sitePauli a b = 1 := by
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply,
      sum_zmod2, sgn, zval1, zoneone, zone_ne, zzero_ne] <;> ring_nf <;> simp
lemma tensorQ_mul {n : ℕ} (M N : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ M * tensorQ N = tensorQ (fun j => M j * N j) := by
  ext a b
  simp only [Matrix.mul_apply, tensorQ]
  rw [Fintype.prod_sum (fun j β => M j (a j) β * N j β (b j))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
theorem pauli_herm {m : ℕ} (x z : Bits m) : (pauli x z)ᴴ = pauli x z := by
  rw [pauli_eq_tensor, tensorQ_conjTranspose]; simp only [site_herm]
theorem pauli_sq {m : ℕ} (x z : Bits m) : pauli x z * pauli x z = 1 := by
  rw [pauli_eq_tensor, tensorQ_mul]; simp only [site_sq, tensorQ_one]
lemma proj_idem (b : PauliBasis) (y : ZMod 2) : b.proj y * b.proj y = b.proj y := by
  ext u v
  cases b <;> rcases zmod2_cases y with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.one_apply, sum_zmod2, sgn, zval1, zoneone, zone_ne, zzero_ne] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> norm_num
theorem bornProb_nonneg {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.PosSemidef)
    (θ : PauliSetting n) (y : Bits n) : 0 ≤ bornProb ρ θ y := by
  set Q := tensorQ (fun j => (θ j).proj (y j)) with hQ
  have hQh : Qᴴ = Q := by rw [hQ, tensorQ_conjTranspose]; simp only [proj_herm]
  have hQQ : Q * Q = Q := by rw [hQ, tensorQ_mul]; simp only [proj_idem]
  have : (ρ * Q).trace = (Qᴴ * ρ * Q).trace := by
    conv_lhs => rw [← hQQ, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hQh, Matrix.mul_assoc]
  have h0 := (hρ.conjTranspose_mul_mul_same Q).trace_nonneg
  unfold bornProb
  rw [← hQ, this]
  exact (Complex.nonneg_iff.mp h0).1
noncomputable def hW0 {ℓ m : ℕ} (s : Bits ℓ) : Fin (ℓ + m) → ZMod 2 → ℂ :=
  Fin.addCases (fun i β => if β = s i then 1 else 0) (fun _ _ => 1)
lemma g0_eq {ℓ m : ℕ} (s : Bits ℓ) (y : Bits (ℓ + m)) :
    (if prefixBits ℓ y = s then (1 : ℂ) else 0) = ∏ i, hW0 (m := m) s i (y i) := by
  rw [Fin.prod_univ_add]
  simp only [hW0, Fin.addCases_left, Fin.addCases_right, prefixBits_eq,
    Finset.prod_const_one, mul_one]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
theorem born_prefix {ℓ m : ℕ} {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : ρ.IsHermitian)
    (s : Bits ℓ) (x z : Bits m) :
    ∑ y, ((bornProb ρ (alg3Setting (ℓ + m) ℓ m x z) y : ℝ) : ℂ) *
        (if prefixBits ℓ y = s then (1 : ℂ) else 0) =
      (prefixBlock ℓ m ρ s).trace := by
  simp only [born_cast hρ, g0_eq (m := m)]
  have h1 : ∀ y : Bits (ℓ + m), (ρ * tensorQ (fun j => (alg3Setting (ℓ + m) ℓ m x z j).proj (y j))).trace *
      ∏ i, hW0 (m := m) s i (y i) =
      (ρ * ((∏ i, hW0 (m := m) s i (y i)) • tensorQ (fun j => (alg3Setting (ℓ + m) ℓ m x z j).proj (y j)))).trace := by
    intro y; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, tensor_sum]
  have hsum : ∀ F : Bits (ℓ + m) → ℂ, ∑ a, F a = ∑ p : Bits ℓ, ∑ q : Bits m, F (Fin.append p q) := by
    intro F
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv ℓ m) _ _ (fun _ => rfl)).symm
  have hent : ∀ (p p' : Bits ℓ) (q q' : Bits m),
      tensorQ (fun i => ∑ β, hW0 (m := m) s i β • (alg3Setting (ℓ + m) ℓ m x z i).proj β)
        (Fin.append p' q') (Fin.append p q) =
      (if p' = s ∧ p = s then 1 else 0) * (1 : Matrix (Bits m) (Bits m) ℂ) q' q := by
    intro p p' q q'
    unfold tensorQ
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, setting_left, setting_right, hW0,
      Fin.addCases_left, Fin.addCases_right, one_smul, proj_sum]
    simp only [ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zproj_apply]
    congr 1
    · rw [Fintype.prod_boole]
      simp only [funext_iff, ← forall_and]
      congr 1
    · have := congrFun (congrFun (tensorQ_one (n := m)) q') q
      exact this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, prefixBlock, joinBits_eq]
  rw [hsum]
  simp only [hsum, hent]
  rw [Fintype.sum_eq_single s]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single s]
    · simp [Matrix.one_apply]
    · intro p' hp'; simp [hp']
  · intro p hp; simp [hp]
noncomputable def obsR {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) : ℝ :=
  (if prefixBits ℓ y = s then 1 else 0) *
    ∏ t, (if x t = 0 ∧ z t = 0 then (1 : ℝ) else (-1) ^ (suffixBits ℓ m y t).val)
lemma obsR_cast {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) :
    ((obsR s x z y : ℝ) : ℂ) =
      (if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y := by
  unfold obsR pauliOutcome sgn
  push_cast
  congr 1
  · split_ifs <;> simp
  · refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs <;> simp
lemma obsR_sq {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) :
    obsR s x z y * obsR s x z y = if prefixBits ℓ y = s then 1 else 0 := by
  unfold obsR
  have : ∀ t, (if x t = 0 ∧ z t = 0 then (1 : ℝ) else (-1) ^ (suffixBits ℓ m y t).val) *
      (if x t = 0 ∧ z t = 0 then (1 : ℝ) else (-1) ^ (suffixBits ℓ m y t).val) = 1 := by
    intro t; split_ifs
    · simp
    · rw [← pow_add, ← two_mul, pow_mul]; simp
  have h2 : (∏ t, (if x t = 0 ∧ z t = 0 then (1 : ℝ) else (-1) ^ (suffixBits ℓ m y t).val)) *
      (∏ t, (if x t = 0 ∧ z t = 0 then (1 : ℝ) else (-1) ^ (suffixBits ℓ m y t).val)) = 1 := by
    rw [← Finset.prod_mul_distrib]; simp [this]
  split_ifs
  · simpa using h2
  · simp
lemma obsR_abs {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) :
    |obsR s x z y| ≤ if prefixBits ℓ y = s then 1 else 0 := by
  unfold obsR
  rw [abs_mul, Finset.abs_prod]
  have : ∀ t, |(if x t = 0 ∧ z t = 0 then (1 : ℝ) else (-1) ^ (suffixBits ℓ m y t).val)| = 1 := by
    intro t; split_ifs <;> simp
  simp only [this, Finset.prod_const_one, mul_one]
  split_ifs <;> simp
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
open MITMSynthesis
theorem bind_val' {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem pure_val' {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
theorem op_val' {α : Type} (a : α) : (op a).val = a := rfl
theorem tab_val' {ι α : Type} [Fintype ι] (f : ι → Timed α) :
    (tab f).val = fun i => (f i).val := rfl
theorem sumC_val' {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).val = ∑ i, (f i).val := rfl
theorem foldC_val {α K V : Type} [DecidableEq K] [AddCommMonoid V] (key : α → K) (g : α → V)
    (f : (K → V) → α → Timed (K → V))
    (hf : ∀ b a, (f b a).val = Function.update b (key a) (b (key a) + g a))
    (l : List α) (b : K → V) (s' : K) :
    (foldC f l b).val s' = b s' + (l.map fun a => if key a = s' then g a else 0).sum := by
  induction l generalizing b with
  | nil => simp [foldC, pure_val']
  | cons a as ih =>
    simp only [foldC, bind_val', op_val']
    rw [ih, hf]
    simp only [List.map_cons, List.sum_cons]
    by_cases h : key a = s'
    · subst h; simp [add_assoc]
    · rw [Function.update_of_ne (Ne.symm h)]; simp [h]
lemma smulMatC_val {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    (smulMatC c A).val = c • A := by
  ext i j; simp [smulMatC, tab_val', op_val']
lemma matAddC_val {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    (matAddC A B).val = A + B := by
  ext i j; simp [matAddC, tab_val', op_val']
theorem rounds_val (n ℓ m k₀ R : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (rnd : Fin R → SymF2 m × Bits m) (out : Fin R → Bits m → Bits ℓ → Bits n)
    (r : Fin R) (s : Bits ℓ) :
    (alg3Rounds n ℓ m k₀ R U rnd out).val r s =
      ∑ q : Bits m × Bits ℓ, if prefixBits ℓ (out r q.1 q.2) = s then
        (sgn (∑ t : Fin m, if q.1 t = 0 ∧ (fun i => ∑ j, (rnd r).1.1 i j * q.1 j + (rnd r).2 i) t = 0
            then (0 : ZMod 2) else suffixBits ℓ m (out r q.1 q.2) t) * ((2 : ℂ) ^ ℓ)⁻¹) •
          (alg2 ℓ m k₀ R (fun r => (rnd r).1) (fun r => (rnd r).2) U).val r s q.1
        else 0 := by
  unfold alg3Rounds
  simp only [bind_val', tab_val', op_val', sumC_val']
  refine (foldC_val (K := Bits ℓ) (V := Matrix (Fin k₀) (Fin k₀) ℂ)
    (fun xj : Bits m × Bits ℓ => prefixBits ℓ (out r xj.1 xj.2))
    (fun xj => (sgn (∑ t : Fin m, if xj.1 t = 0 ∧
        (fun i => ∑ j, (rnd r).1.1 i j * xj.1 j + (rnd r).2 i) t = 0
            then (0 : ZMod 2) else suffixBits ℓ m (out r xj.1 xj.2) t) * ((2 : ℂ) ^ ℓ)⁻¹) •
          (alg2 ℓ m k₀ R (fun r => (rnd r).1) (fun r => (rnd r).2) U).val r
            (prefixBits ℓ (out r xj.1 xj.2)) xj.1) _ ?_ _ _ _).trans ?_
  · intro b a
    simp only [bind_val', tab_val', op_val', sumC_val', smulMatC_val, matAddC_val]
    rfl
  · rw [Finset.sum_map_toList]
    refine (zero_add _).trans ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [h]
    · rfl
lemma sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, zval1, zoneone]
lemma sgn_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) : sgn (∑ i ∈ S, f i) = ∏ i ∈ S, sgn (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add', ih]
theorem rounds_val2 {ℓ m k₀ R : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (rnd : Fin R → SymF2 m × Bits m) (out : Fin R → Bits m → Bits ℓ → Bits (ℓ + m))
    (r : Fin R) (s : Bits ℓ) :
    (alg3Rounds (ℓ + m) ℓ m k₀ R U rnd out).val r s =
      ∑ q : Bits m × Bits ℓ, (((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ (out r q.1 q.2) = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) (out r q.1 q.2))) •
        ((U s)ᴴ * pauli q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) * U s) := by
  rw [rounds_val]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hz : (fun i => ∑ j, (rnd r).1.1 i j * q.1 j + (rnd r).2 i) = (rnd r).1.1.mulVec q.1 + (rnd r).2 := by
    funext i; simp [Matrix.mulVec, dotProduct]
  rw [hz, projected_pauli_correct]
  have hO : sgn (∑ t : Fin m, if q.1 t = 0 ∧ ((rnd r).1.1.mulVec q.1 + (rnd r).2) t = 0
      then (0 : ZMod 2) else suffixBits ℓ m (out r q.1 q.2) t) =
      pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) (out r q.1 q.2) := by
    rw [sgn_sum]; unfold pauliOutcome
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs <;> simp [sgn]
  rw [hO]
  split_ifs <;> simp [mul_comm]
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
theorem two_point {C B : Type*} [Fintype C] [DecidableEq C] [Fintype B]
    (w : C → B → ℂ) (hw : ∀ c, ∑ b, w c b = 1) (c₁ c₂ : C) (g h : B → ℂ) :
    ∑ y : C → B, (∏ c, w c (y c)) * (g (y c₁) * h (y c₂)) =
      if c₁ = c₂ then ∑ b, w c₁ b * (g b * h b)
      else (∑ b, w c₁ b * g b) * (∑ b, w c₂ b * h b) := by
  split_ifs with hc
  · subst hc
    exact marg_scalar w hw c₁ (fun b => g b * h b)
  · have h1 : ∀ y : C → B, (∏ c, w c (y c)) * (g (y c₁) * h (y c₂)) =
        ∏ c, (w c (y c) * (if c = c₁ then g (y c) else if c = c₂ then h (y c) else 1)) := by
      intro y
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_mul_prod_compl {c₁}]
      rw [Finset.prod_singleton, if_pos rfl]
      congr 1
      rw [Finset.prod_eq_single c₂]
      · rw [if_neg (Ne.symm hc), if_pos rfl]
      · intro c _ hc2
        have : c ≠ c₁ := by
          intro h'; subst h'
          simp_all
        rw [if_neg this, if_neg hc2]
      · intro hn; simp [Finset.mem_compl] at hn; exact absurd hn.symm hc
    simp only [h1]
    rw [← Fintype.prod_sum (fun c b => w c b * (if c = c₁ then g b else if c = c₂ then h b else 1))]
    rw [← Finset.prod_mul_prod_compl {c₁}, Finset.prod_singleton]
    simp only [if_pos rfl]
    congr 1
    rw [Finset.prod_eq_single c₂]
    · simp only [if_neg (Ne.symm hc), if_pos rfl, if_true]
    · intro c hcm hc2
      have : c ≠ c₁ := by simpa using hcm
      simp only [if_neg this, if_neg hc2, mul_one, hw]
    · intro hn; simp [Finset.mem_compl] at hn; exact absurd hn.symm hc
theorem prod_second_moment {C B Q k : Type*} [Fintype C] [DecidableEq C] [Fintype B]
    [Fintype Q] [DecidableEq Q] [Fintype k] [DecidableEq k]
    (w : C → B → ℂ) (hw : ∀ c, ∑ b, w c b = 1) (ι : Q → C) (hι : Function.Injective ι)
    (g : Q → B → ℂ) (M : Q → Matrix k k ℂ) :
    ∑ y : C → B, (∏ c, w c (y c)) •
        ((∑ q, g q (y (ι q)) • M q) * (∑ q, g q (y (ι q)) • M q)) =
      (∑ q, (∑ b, w (ι q) b * g q b) • M q) * (∑ q, (∑ b, w (ι q) b * g q b) • M q) +
        ∑ q, ((∑ b, w (ι q) b * (g q b * g q b)) -
          (∑ b, w (ι q) b * g q b) * (∑ b, w (ι q) b * g q b)) • (M q * M q) := by
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  have hT : ∀ q q' : Q, ∑ y : C → B, ((∏ c, w c (y c)) * (g q (y (ι q)) * g q' (y (ι q')))) •
      (M q * M q') =
      ((∑ b, w (ι q) b * g q b) * (∑ b, w (ι q') b * g q' b)) • (M q * M q') +
        if q = q' then ((∑ b, w (ι q) b * (g q b * g q b)) -
          (∑ b, w (ι q) b * g q b) * (∑ b, w (ι q) b * g q b)) • (M q * M q) else 0 := by
    intro q q'
    rw [← Finset.sum_smul, two_point w hw]
    by_cases hq : q = q'
    · subst hq; simp only [if_pos rfl, if_true]; rw [← add_smul]; congr 1; ring
    · have : ι q ≠ ι q' := fun h => hq (hι h)
      simp [this, hq]
  calc _ = ∑ q, ∑ q', ∑ y : C → B, ((∏ c, w c (y c)) * (g q (y (ι q)) * g q' (y (ι q')))) •
      (M q * M q') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp only [hT, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_mul_sum]
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide
lemma bits_add_self {m : ℕ} (v : Bits m) : v + v = 0 := by
  funext i; exact z2_add_self (v i)
theorem sym_surj {m : ℕ} (u : Bits m) (hu : u ≠ 0) (w : Bits m) :
    ∃ A : SymF2 m, A.1.mulVec u = w := by
  have : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i, hi⟩ := this
  have hui : u i = 1 := by rcases zmod2_cases (u i) with h | h; exact absurd h hi; exact h
  set lam : ZMod 2 := ∑ b, w b * u b
  refine ⟨⟨Matrix.of fun a b => (if a = i then w b else 0) + (if b = i then w a else 0) +
      (if a = i ∧ b = i then lam else 0), ?_⟩, ?_⟩
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb] <;> ring
  · funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ b, (if a = i then w b else 0) * u b = if a = i then lam else 0 := by
      split_ifs <;> simp [lam]
    have e2 : ∑ b, (if b = i then w a else 0) * u b = w a := by
      simp [ite_mul, Finset.sum_ite_eq', hui]
    have e3 : ∑ b, (if a = i ∧ b = i then lam else 0) * u b = if a = i then lam else 0 := by
      by_cases ha : a = i <;> simp [ha, ite_mul, Finset.sum_ite_eq', hui]
    rw [e1, e2, e3]
    split_ifs
    · rw [add_comm lam (w a), add_assoc, z2_add_self, add_zero]
    · simp
def symShift {m : ℕ} (A₀ : SymF2 m) : SymF2 m ≃ SymF2 m where
  toFun A := ⟨A.1 + A₀.1, A.2.add A₀.2⟩
  invFun A := ⟨A.1 + A₀.1, A.2.add A₀.2⟩
  left_inv A := by
    apply Subtype.ext; simp only; rw [add_assoc]
    have : A₀.1 + A₀.1 = 0 := by ext a b; exact z2_add_self _
    rw [this, add_zero]
  right_inv A := by
    apply Subtype.ext; simp only; rw [add_assoc]
    have : A₀.1 + A₀.1 = 0 := by ext a b; exact z2_add_self _
    rw [this, add_zero]
theorem sym_avg {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (u : Bits m) (hu : u ≠ 0)
    (H : Bits m → V) (c : Bits m) :
    ∑ A : SymF2 m, H (A.1.mulVec u + c) =
      ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ∑ z, H z := by
  have hconst : ∀ c', ∑ A : SymF2 m, H (A.1.mulVec u + c') = ∑ A : SymF2 m, H (A.1.mulVec u + c) := by
    intro c'
    obtain ⟨A₀, hA₀⟩ := sym_surj u hu (c' + c)
    rw [← (symShift A₀).sum_comp]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    simp only [symShift, Equiv.coe_fn_mk, Matrix.add_mulVec, hA₀]
    funext i; simp only [Pi.add_apply]
    rw [add_assoc]
    congr 1
    rw [add_comm (c' i) (c i), add_assoc, z2_add_self, add_zero]
  have htot : ∑ c' : Bits m, ∑ A : SymF2 m, H (A.1.mulVec u + c') =
      (Fintype.card (SymF2 m)) • ∑ z, H z := by
    rw [Finset.sum_comm]
    simp only [sum_shift, Finset.sum_const, Finset.card_univ]
  simp only [hconst, Finset.sum_const, Finset.card_univ] at htot
  have hcard : Fintype.card (Bits m) = 2 ^ m := by simp [Bits]
  rw [hcard] at htot
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at htot
  rw [div_eq_inv_mul, mul_smul, ← htot, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ h2, one_smul]
theorem pair_ne {m : ℕ} {k : Type*} [Fintype k] [DecidableEq k] (x x' : Bits m) (hx : x ≠ x')
    (G H : Bits m → Matrix k k ℂ) :
    ∑ A : SymF2 m, ∑ c : Bits m, G (A.1.mulVec x + c) * H (A.1.mulVec x' + c) =
      ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ((∑ z, G z) * (∑ z, H z)) := by
  have hu : x' + x ≠ 0 := by
    intro h; apply hx
    have : x' + x + x = x := by rw [h, zero_add]
    rw [add_assoc, bits_add_self, add_zero] at this; exact this.symm
  have step : ∀ A : SymF2 m, ∑ c : Bits m, G (A.1.mulVec x + c) * H (A.1.mulVec x' + c) =
      ∑ z, G z * H (A.1.mulVec (x' + x) + z) := by
    intro A
    rw [← sum_shift (A.1.mulVec x) (fun z => G z * H (A.1.mulVec (x' + x) + z))]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    rw [Matrix.mulVec_add, add_assoc, ← add_assoc (A.1.mulVec x) (A.1.mulVec x), bits_add_self,
      zero_add]
  simp only [step]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [sym_avg (x' + x) hu H, Matrix.mul_smul, ← Finset.smul_sum, Finset.sum_mul]
theorem pair_eq {m : ℕ} {k : Type*} [Fintype k] [DecidableEq k] (x : Bits m)
    (G H : Bits m → Matrix k k ℂ) :
    ∑ A : SymF2 m, ∑ c : Bits m, G (A.1.mulVec x + c) * H (A.1.mulVec x + c) =
      (Fintype.card (SymF2 m) : ℂ) • ∑ z, G z * H z := by
  simp only [sum_shift (fun A => _) (fun z => G z * H z)]
  simp only [sum_shift, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
theorem avg_sq {m : ℕ} {k : Type*} [Fintype k] [DecidableEq k] (G : Bits m → Bits m → Matrix k k ℂ) :
    ∑ p : SymF2 m × Bits m, (∑ x, G x (p.1.1.mulVec x + p.2)) * (∑ x, G x (p.1.1.mulVec x + p.2)) =
      ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ((∑ x, ∑ z, G x z) * (∑ x, ∑ z, G x z)) +
        ∑ x, ((Fintype.card (SymF2 m) : ℂ) • ∑ z, G x z * G x z -
          ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ((∑ z, G x z) * (∑ z, G x z))) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  have hT : ∀ x x' : Bits m, ∑ A : SymF2 m, ∑ c : Bits m,
      G x (A.1.mulVec x + c) * G x' (A.1.mulVec x' + c) =
      ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ((∑ z, G x z) * (∑ z, G x' z)) +
        if x = x' then ((Fintype.card (SymF2 m) : ℂ) • ∑ z, G x z * G x z -
          ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ((∑ z, G x z) * (∑ z, G x z))) else 0 := by
    intro x x'
    by_cases h : x = x'
    · subst h; rw [pair_eq, if_pos rfl]; abel
    · rw [pair_ne x x' h, if_neg h, add_zero]
  calc _ = ∑ x, ∑ x', ∑ A : SymF2 m, ∑ c : Bits m,
        G x (A.1.mulVec x + c) * G x' (A.1.mulVec x' + c) := by
        conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext A; arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp only [hT, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_mul_sum, Finset.smul_sum]
end EST
end QuantumOnePCA369.PauliPCA
end
section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
lemma norm_one_le' {k : Type*} [Fintype k] [DecidableEq k] : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty k with h | h
  · have : (1 : Matrix k k ℂ) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; norm_num
  · rw [CStarRing.norm_one]
theorem norm_psd_le_trace {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℂ)
    (hA : A.PosSemidef) : ‖A‖ ≤ (A.trace).re := by
  have hH := hA.isHermitian
  have htr : (A.trace).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [mul_assoc, CStarRing.norm_coe_unitary_mul, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    Matrix.l2_opNorm_diagonal]
  rw [htr]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr ?_
  intro i
  simp only [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
theorem norm_isometry_le {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (U : Matrix k l ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 := norm_one_le' (k := l)
  rw [h] at h1
  nlinarith [norm_nonneg U]
theorem norm_conj_le {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (U : Matrix k l ℂ) (hU : Uᴴ * U = 1) (A : Matrix k k ℂ) : ‖Uᴴ * A * U‖ ≤ ‖A‖ := by
  have h1 := norm_isometry_le U hU
  have h2 : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  calc ‖Uᴴ * A * U‖ ≤ ‖Uᴴ * A‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Uᴴ‖ * ‖A‖) * ‖U‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = ‖A‖ := by ring
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
noncomputable def Gm {ℓ m k₀ : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (s : Bits ℓ) (x z : Bits m) :
    Matrix (Fin k₀) (Fin k₀) ℂ :=
  (prefixBlock ℓ m ρ s * pauli x z).trace • ((U s)ᴴ * pauli x z * U s)
noncomputable def Dm {ℓ m k₀ : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (s : Bits ℓ) (x z : Bits m) :
    Matrix (Fin k₀) (Fin k₀) ℂ :=
  (((2 : ℂ) ^ ℓ)⁻¹ * ((prefixBlock ℓ m ρ s).trace -
      (prefixBlock ℓ m ρ s * pauli x z).trace * (prefixBlock ℓ m ρ s * pauli x z).trace)) •
    (((U s)ᴴ * pauli x z * U s) * ((U s)ᴴ * pauli x z * U s))
noncomputable def Phi {ℓ m k₀ : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (s : Bits ℓ) (p : SymF2 m × Bits m) :
    Matrix (Fin k₀) (Fin k₀) ℂ :=
  (∑ x, Gm U ρ s x (p.1.1.mulVec x + p.2)) * (∑ x, Gm U ρ s x (p.1.1.mulVec x + p.2)) +
    ∑ x, Dm U ρ s x (p.1.1.mulVec x + p.2)
lemma ind_obs_sq {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) :
    ((if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y) *
      ((if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y) =
      if prefixBits ℓ y = s then (1 : ℂ) else 0 := by
  rw [← obsR_cast]
  have := congrArg (fun r : ℝ => (r : ℂ)) (obsR_sq s x z y)
  simp only [Complex.ofReal_mul] at this
  rw [this]; split_ifs <;> simp
theorem cond_moment {ℓ m k₀ R : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (hρ : IsDensity ρ) (r : Fin R) (s : Bits ℓ)
    (rnd : Fin R → SymF2 m × Bits m) :
    ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
      (∏ c, ((bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
          ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ)) •
        ((alg3Rounds (ℓ + m) ℓ m k₀ R U rnd (fun r' x j => out (r', x, j))).val r s *
          (alg3Rounds (ℓ + m) ℓ m k₀ R U rnd (fun r' x j => out (r', x, j))).val r s) =
      Phi U ρ s (rnd r) := by
  simp only [rounds_val2]
  have hinj : Function.Injective (fun q : Bits m × Bits ℓ => (r, q.1, q.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
  have h := prod_second_moment (C := Fin R × Bits m × Bits ℓ) (B := Bits (ℓ + m))
      (Q := Bits m × Bits ℓ) (k := Fin k₀) (fun c b => ((bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
          ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) b : ℝ) : ℂ))
      (fun c => born_sum_one hρ _) (fun q : Bits m × Bits ℓ => (r, q.1, q.2)) hinj
      (fun q y => ((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ y = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) y))
      (fun q => (U s)ᴴ * pauli q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) * U s)
  refine h.trans ?_
  clear h
  have hcardl : ((Fintype.card (Bits ℓ) : ℕ) : ℂ) = (2 : ℂ) ^ ℓ := by simp [Bits]
  have h2 : ((2 : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have he : ∀ q : Bits m × Bits ℓ,
      ∑ b, ((bornProb ρ (alg3Setting (ℓ + m) ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2)) b : ℝ) : ℂ) *
        (((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ b = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) b)) =
      ((2 : ℂ) ^ ℓ)⁻¹ * (prefixBlock ℓ m ρ s * pauli q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2)).trace := by
    intro q
    simp only [mul_left_comm _ (((2 : ℂ) ^ ℓ)⁻¹)]
    rw [← Finset.mul_sum, born_alg3 hρ.1.isHermitian]
  have hv : ∀ q : Bits m × Bits ℓ,
      ∑ b, ((bornProb ρ (alg3Setting (ℓ + m) ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2)) b : ℝ) : ℂ) *
        ((((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ b = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) b)) *
         (((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ b = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) b))) =
      (((2 : ℂ) ^ ℓ)⁻¹ * ((2 : ℂ) ^ ℓ)⁻¹) * (prefixBlock ℓ m ρ s).trace := by
    intro q
    have : ∀ b : Bits (ℓ + m), ((((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ b = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) b)) *
         (((2 : ℂ) ^ ℓ)⁻¹ * ((if prefixBits ℓ b = s then (1 : ℂ) else 0) *
          pauliOutcome ℓ m q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) b))) =
        (((2 : ℂ) ^ ℓ)⁻¹ * ((2 : ℂ) ^ ℓ)⁻¹) * (if prefixBits ℓ b = s then (1 : ℂ) else 0) := by
      intro b
      rw [mul_mul_mul_comm, ind_obs_sq]
    simp only [this, mul_left_comm _ (((2 : ℂ) ^ ℓ)⁻¹ * ((2 : ℂ) ^ ℓ)⁻¹)]
    rw [← Finset.mul_sum, born_prefix hρ.1.isHermitian s q.1]
  simp only [he, hv]
  unfold Phi Gm Dm
  congr 1
  · have hs : ∑ q : Bits m × Bits ℓ, (((2 : ℂ) ^ ℓ)⁻¹ *
        (prefixBlock ℓ m ρ s * pauli q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2)).trace) •
          ((U s)ᴴ * pauli q.1 ((rnd r).1.1.mulVec q.1 + (rnd r).2) * U s) =
        ∑ x : Bits m, (prefixBlock ℓ m ρ s * pauli x ((rnd r).1.1.mulVec x + (rnd r).2)).trace •
          ((U s)ᴴ * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcardl,
        ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    rw [hs]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcardl]
    congr 1
    field_simp
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
theorem moment_eq {ℓ m k₀ R : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (hρ : IsDensity ρ) (r : Fin R) (s : Bits ℓ) :
    ∑ rnd : Fin R → SymF2 m × Bits m, ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
      ((((Fintype.card (Fin R → SymF2 m × Bits m) : ℝ)⁻¹ *
          ∏ c, bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ) •
        ((alg3Rounds (ℓ + m) ℓ m k₀ R U rnd (fun r' x j => out (r', x, j))).val r s *
          (alg3Rounds (ℓ + m) ℓ m k₀ R U rnd (fun r' x j => out (r', x, j))).val r s)) =
      ((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ • ∑ p : SymF2 m × Bits m, Phi U ρ s p := by
  classical
  set S := SymF2 m × Bits m
  have step1 : ∀ rnd : Fin R → S,
      ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
      ((((Fintype.card (Fin R → S) : ℝ)⁻¹ *
          ∏ c, bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ) •
        ((alg3Rounds (ℓ + m) ℓ m k₀ R U rnd (fun r' x j => out (r', x, j))).val r s *
          (alg3Rounds (ℓ + m) ℓ m k₀ R U rnd (fun r' x j => out (r', x, j))).val r s)) =
      ((Fintype.card (Fin R → S) : ℂ)⁻¹) • Phi U ρ s (rnd r) := by
    intro rnd
    rw [← cond_moment U ρ hρ r s rnd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun out _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun rnd _ => step1 rnd]
  have hS : (Fintype.card S : ℂ) ≠ 0 := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨(⟨0, by simp [Matrix.IsSymm]⟩, 0)⟩
    exact_mod_cast this.ne'
  have hcard : ∀ rnd : Fin R → S, ((Fintype.card (Fin R → S) : ℂ)⁻¹) • Phi U ρ s (rnd r) =
      (∏ c : Fin R, (fun (_ : Fin R) (_ : S) => (Fintype.card S : ℂ)⁻¹) c (rnd c)) •
        Phi U ρ s (rnd r) := by
    intro rnd
    congr 1
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Nat.cast_pow, inv_pow]
  rw [Finset.sum_congr rfl fun rnd _ => hcard rnd]
  rw [marg (fun (_ : Fin R) (_ : S) => (Fintype.card S : ℂ)⁻¹) (fun _ => by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) r (Phi U ρ s)]
  rw [← Finset.smul_sum]
theorem sum_Phi {ℓ m k₀ : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (s : Bits ℓ) :
    ∑ p : SymF2 m × Bits m, Phi U ρ s p =
      ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) •
          ((∑ x, ∑ z, Gm U ρ s x z) * (∑ x, ∑ z, Gm U ρ s x z)) +
        ∑ x, ((Fintype.card (SymF2 m) : ℂ) • ∑ z, Gm U ρ s x z * Gm U ρ s x z -
          ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ((∑ z, Gm U ρ s x z) * (∑ z, Gm U ρ s x z))) +
        (Fintype.card (SymF2 m) : ℂ) • ∑ x, ∑ z, Dm U ρ s x z := by
  unfold Phi
  rw [Finset.sum_add_distrib, avg_sq]
  congr 1
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ A : SymF2 m, ∑ c, Dm U ρ s x (A.1.mulVec x + c) = ∑ z, Dm U ρ s x z :=
    fun A => sum_shift _ _
  simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
variable {ℓ m : ℕ}
lemma born_prefix_real {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) (x z : Bits m) :
    ((∑ y, bornProb ρ (alg3Setting (ℓ + m) ℓ m x z) y *
        (if prefixBits ℓ y = s then (1 : ℝ) else 0) : ℝ) : ℂ) = (prefixBlock ℓ m ρ s).trace := by
  rw [← born_prefix hρ.1.isHermitian s x z]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp
lemma prefixMass_eq {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) (x z : Bits m) :
    prefixMass ℓ m ρ s = ∑ y, bornProb ρ (alg3Setting (ℓ + m) ℓ m x z) y *
        (if prefixBits ℓ y = s then (1 : ℝ) else 0) := by
  unfold prefixMass
  rw [← born_prefix_real hρ s x z, Complex.ofReal_re]
lemma prefixMass_cast {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) : ((prefixMass ℓ m ρ s : ℝ) : ℂ) = (prefixBlock ℓ m ρ s).trace := by
  rw [prefixMass_eq hρ s 0 0, born_prefix_real hρ s 0 0]
lemma prefixMass_nonneg {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) : 0 ≤ prefixMass ℓ m ρ s := by
  rw [prefixMass_eq hρ s 0 0]
  refine Finset.sum_nonneg fun y _ => mul_nonneg (bornProb_nonneg hρ.1 _ _) ?_
  split_ifs <;> norm_num
lemma bornProb_sum_one {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, bornProb ρ θ y = 1 := by
  have := born_sum_one hρ θ
  exact_mod_cast this
lemma prefixMass_le_one {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) : prefixMass ℓ m ρ s ≤ 1 := by
  rw [prefixMass_eq hρ s 0 0]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (bornProb_sum_one hρ (alg3Setting (ℓ + m) ℓ m 0 0)).le
  have := bornProb_nonneg hρ.1 (alg3Setting (ℓ + m) ℓ m 0 0) y
  split_ifs <;> nlinarith
noncomputable def tau (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (s : Bits ℓ) (x z : Bits m) : ℝ :=
  ∑ y, bornProb ρ (alg3Setting (ℓ + m) ℓ m x z) y * obsR s x z y
lemma tau_cast {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) (x z : Bits m) :
    ((tau ρ s x z : ℝ) : ℂ) = (prefixBlock ℓ m ρ s * pauli x z).trace := by
  rw [← born_alg3 hρ.1.isHermitian s x z, tau]
  push_cast
  simp only [obsR_cast]
lemma tau_abs {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) (x z : Bits m) : |tau ρ s x z| ≤ prefixMass ℓ m ρ s := by
  rw [prefixMass_eq hρ s x z, tau]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (bornProb_nonneg hρ.1 _ _)]
  exact mul_le_mul_of_nonneg_left (obsR_abs s x z y) (bornProb_nonneg hρ.1 _ _)
variable {k₀ : ℕ}
lemma Pi_herm (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (s : Bits ℓ) (x z : Bits m) :
    ((U s).conjTranspose * pauli x z * U s)ᴴ = (U s).conjTranspose * pauli x z * U s := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pauli_herm, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
lemma Gm_eq (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ}
    (hρ : IsDensity ρ) (s : Bits ℓ) (x z : Bits m) :
    Gm U ρ s x z = ((tau ρ s x z : ℝ) : ℂ) • ((U s).conjTranspose * pauli x z * U s) := by
  rw [Gm, tau_cast hρ]
lemma Dm_eq (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ}
    (hρ : IsDensity ρ) (s : Bits ℓ) (x z : Bits m) :
    Dm U ρ s x z = ((((2 : ℝ) ^ ℓ)⁻¹ * (prefixMass ℓ m ρ s - tau ρ s x z * tau ρ s x z) : ℝ) : ℂ) •
      (((U s).conjTranspose * pauli x z * U s) * ((U s).conjTranspose * pauli x z * U s)) := by
  rw [Dm, ← tau_cast hρ, ← prefixMass_cast hρ]
  push_cast; rfl
lemma GD_eq (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ}
    (hρ : IsDensity ρ) (s : Bits ℓ) (x z : Bits m) :
    Gm U ρ s x z * Gm U ρ s x z + Dm U ρ s x z =
      ((tau ρ s x z * tau ρ s x z + ((2 : ℝ) ^ ℓ)⁻¹ *
        (prefixMass ℓ m ρ s - tau ρ s x z * tau ρ s x z) : ℝ) : ℂ) •
      (((U s).conjTranspose * pauli x z * U s) * ((U s).conjTranspose * pauli x z * U s)) := by
  rw [Gm_eq U hρ, Dm_eq U hρ, smul_mul_smul_comm, ← add_smul]
  push_cast; rfl
lemma SG_eq (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ)
    (s : Bits ℓ) :
    ∑ x, ∑ z, Gm U ρ s x z = ((2 : ℂ) ^ m) • ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) := by
  have : ∀ x z, Gm U ρ s x z = (U s).conjTranspose * ((prefixBlock ℓ m ρ s * pauli x z).trace • pauli x z) * U s := by
    intro x z; rw [Gm, Matrix.mul_smul, Matrix.smul_mul]
  simp only [this, ← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [pauli_complete, Matrix.mul_smul, Matrix.smul_mul]
lemma Pisq_sum (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (s : Bits ℓ) (hU : (U s).conjTranspose * U s = 1) :
    ∑ x : Bits m, ∑ z : Bits m, (((U s).conjTranspose * pauli x z * U s : Matrix (Fin k₀) (Fin k₀) ℂ) *
        ((U s).conjTranspose * pauli x z * U s : Matrix (Fin k₀) (Fin k₀) ℂ)) =
      ((2 : ℂ) ^ m * k₀) • (1 : Matrix (Fin k₀) (Fin k₀) ℂ) := by
  have : ∀ x z : Bits m, (((U s).conjTranspose * pauli x z * U s : Matrix (Fin k₀) (Fin k₀) ℂ) *
      ((U s).conjTranspose * pauli x z * U s : Matrix (Fin k₀) (Fin k₀) ℂ)) =
      ((U s).conjTranspose * ((pauli x z * (U s * (U s).conjTranspose : Matrix (Bits m) (Bits m) ℂ) *
        pauli x z : Matrix (Bits m) (Bits m) ℂ)) * U s : Matrix (Fin k₀) (Fin k₀) ℂ) := by
    intro x z; simp only [Matrix.mul_assoc]
  simp only [this, ← Matrix.mul_sum, ← Matrix.sum_mul]
  rw [twirl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, Matrix.trace_mul_comm, hU,
    Matrix.trace_one]
  simp
lemma psd_sq_herm {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℂ) (hA : Aᴴ = A) :
    (A * A).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self A
  rwa [hA] at this
lemma psd_real_smul {k : Type*} [Fintype k] [DecidableEq k] {X : Matrix k k ℂ} (hX : X.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (((r : ℝ) : ℂ) • X).PosSemidef :=
  hX.smul (Complex.zero_le_real.mpr hr)
lemma herm_real_sum {k ι : Type*} [Fintype k] [DecidableEq k] (S : Finset ι) (c : ι → ℝ)
    (A : ι → Matrix k k ℂ) (hA : ∀ i, (A i)ᴴ = A i) :
    (∑ i ∈ S, ((c i : ℝ) : ℂ) • A i)ᴴ = ∑ i ∈ S, ((c i : ℝ) : ℂ) • A i := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, hA]
  simp
lemma tau_sq_le {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ)
    (s : Bits ℓ) (x z : Bits m) :
    tau ρ s x z * tau ρ s x z ≤ prefixMass ℓ m ρ s * prefixMass ℓ m ρ s := by
  have h := tau_abs hρ s x z
  have := abs_nonneg (tau ρ s x z)
  nlinarith [abs_mul_abs_self (tau ρ s x z)]
theorem Phi_psd (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ}
    (hρ : IsDensity ρ) (s : Bits ℓ) (p : SymF2 m × Bits m) : (Phi U ρ s p).PosSemidef := by
  unfold Phi
  refine Matrix.PosSemidef.add ?_ ?_
  · apply psd_sq_herm
    simp only [Gm_eq U hρ]
    exact herm_real_sum _ _ _ fun x => Pi_herm U s x _
  · refine Matrix.posSemidef_sum _ fun x _ => ?_
    rw [Dm_eq U hρ]
    refine psd_real_smul (psd_sq_herm _ (Pi_herm U s x _)) ?_
    have h1 := tau_sq_le hρ s x (p.1.1.mulVec x + p.2)
    have h2 := prefixMass_nonneg hρ s
    have h3 := prefixMass_le_one hρ s
    have : prefixMass ℓ m ρ s * prefixMass ℓ m ρ s ≤ prefixMass ℓ m ρ s := by nlinarith
    exact mul_nonneg (by positivity) (by linarith)
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
theorem alg_id {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] (c0 M : ℂ) (hc0 : c0 ≠ 0) (hM : M ≠ 0)
    (Y0 : A) (Gs A2 : ι → A) (Dsum : A) :
    (c0 * M)⁻¹ • ((c0 / M) • ((M • Y0) * (M • Y0)) + ∑ x, (c0 • A2 x - (c0 / M) • (Gs x * Gs x)) +
      c0 • Dsum) =
      Y0 * Y0 - ∑ x, (M⁻¹ • Gs x) * (M⁻¹ • Gs x) + M⁻¹ • (∑ x, A2 x + Dsum) := by
  simp only [smul_mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  match_scalars <;> field_simp
theorem E_psd {ℓ m k₀ : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ) (s : Bits ℓ) :
    (((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ • ∑ p : SymF2 m × Bits m, Phi U ρ s p).PosSemidef := by
  have : ((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ =
      (((Fintype.card (SymF2 m × Bits m) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact psd_real_smul (Matrix.posSemidef_sum _ fun p _ => Phi_psd U hρ s p) (by positivity)
theorem E_upper {ℓ m k₀ : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ) (s : Bits ℓ)
    (hU : (U s).conjTranspose * U s = 1) :
    ((((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) * ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) +
      (((prefixMass ℓ m ρ s ^ 2 + prefixMass ℓ m ρ s / 2 ^ ℓ) * k₀ : ℝ) : ℂ) • 1) -
      ((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ • ∑ p : SymF2 m × Bits m, Phi U ρ s p).PosSemidef := by
  set P := prefixMass ℓ m ρ s with hP
  set K : ℝ := P ^ 2 + P / 2 ^ ℓ with hK
  have hc0 : (Fintype.card (SymF2 m) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (SymF2 m) := Fintype.card_pos_iff.mpr ⟨⟨0, by simp [Matrix.IsSymm]⟩⟩
    exact_mod_cast this.ne'
  have hM : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcardS : (Fintype.card (SymF2 m × Bits m) : ℂ) = (Fintype.card (SymF2 m) : ℂ) * (2 : ℂ) ^ m := by
    simp [Fintype.card_prod, Bits]
  rw [sum_Phi, SG_eq, hcardS, alg_id _ _ hc0 hM]
  set Pi : Bits m → Bits m → Matrix (Fin k₀) (Fin k₀) ℂ :=
    fun x z => (U s).conjTranspose * pauli x z * U s with hPi
  set cc : Bits m → Bits m → ℝ := fun x z => tau ρ s x z * tau ρ s x z + ((2 : ℝ) ^ ℓ)⁻¹ *
        (P - tau ρ s x z * tau ρ s x z) with hcc
  have hGD : ∑ x, ∑ z, Gm U ρ s x z * Gm U ρ s x z + ∑ x, ∑ z, Dm U ρ s x z =
      ∑ x, ∑ z, ((cc x z : ℝ) : ℂ) • (Pi x z * Pi x z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact GD_eq U hρ s x z
  have hKk : (((P ^ 2 + P / 2 ^ ℓ) * k₀ : ℝ) : ℂ) • (1 : Matrix (Fin k₀) (Fin k₀) ℂ) =
      ((2 : ℂ) ^ m)⁻¹ • ∑ x, ∑ z, ((K : ℝ) : ℂ) • (Pi x z * Pi x z) := by
    simp only [← Finset.smul_sum]
    rw [Pisq_sum U s hU, smul_smul, smul_smul]
    congr 1
    rw [hK]; push_cast
    field_simp
  rw [hGD, hKk]
  have hfin : ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s * ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) +
      ((2 : ℂ) ^ m)⁻¹ • ∑ x, ∑ z, ((K : ℝ) : ℂ) • (Pi x z * Pi x z)) -
      ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s * ((U s).conjTranspose * prefixBlock ℓ m ρ s * U s) -
        ∑ x, (((2 : ℂ) ^ m)⁻¹ • ∑ z, Gm U ρ s x z) * (((2 : ℂ) ^ m)⁻¹ • ∑ z, Gm U ρ s x z) +
        ((2 : ℂ) ^ m)⁻¹ • ∑ x, ∑ z, ((cc x z : ℝ) : ℂ) • (Pi x z * Pi x z)) =
      ∑ x, (((2 : ℂ) ^ m)⁻¹ • ∑ z, Gm U ρ s x z) * (((2 : ℂ) ^ m)⁻¹ • ∑ z, Gm U ρ s x z) +
        ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) • ∑ x, ∑ z, (((K - cc x z : ℝ)) : ℂ) • (Pi x z * Pi x z) := by
    have : ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ m)⁻¹ := by push_cast; rfl
    rw [this]
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hfin]
  refine Matrix.PosSemidef.add (Matrix.posSemidef_sum _ fun x _ => ?_) ?_
  · apply psd_sq_herm
    simp only [Gm_eq U hρ, Finset.smul_sum, smul_smul]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : ((2 : ℂ) ^ m)⁻¹ * ((tau ρ s x z : ℝ) : ℂ) = ((((2 : ℝ) ^ m)⁻¹ * tau ρ s x z : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Matrix.conjTranspose_smul, Pi_herm]
    simp
  · refine psd_real_smul (Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun z _ => ?_)
      (by positivity)
    refine psd_real_smul (psd_sq_herm _ (Pi_herm U s x z)) ?_
    have h1 := tau_sq_le hρ s x z
    have h2 := prefixMass_nonneg hρ s
    have h3 : (0 : ℝ) < ((2 : ℝ) ^ ℓ)⁻¹ := by positivity
    have h4 : ((2 : ℝ) ^ ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    simp only [hcc, hK]
    rw [div_eq_mul_inv]
    have h5 : 0 ≤ tau ρ s x z * tau ρ s x z := mul_self_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_nonneg h3.le h5]
end EST
end QuantumOnePCA369.PauliPCA
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator MatrixOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
theorem E_norm {ℓ m k₀ k : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : IsDensity ρ) (s : Bits ℓ)
    (hk : 1 ≤ k) (hk₀ : k₀ ≤ 2 * k) (hU : (U s).conjTranspose * U s = 1) :
    ‖((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ • ∑ p : SymF2 m × Bits m, Phi U ρ s p‖ ≤
      3 * k * (prefixMass ℓ m ρ s ^ 2 + prefixMass ℓ m ρ s / 2 ^ ℓ) := by
  set E := ((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ • ∑ p : SymF2 m × Bits m, Phi U ρ s p with hE
  set P := prefixMass ℓ m ρ s with hP
  set Y0 := (U s).conjTranspose * prefixBlock ℓ m ρ s * U s with hY0
  have hPs : (prefixBlock ℓ m ρ s).PosSemidef := hρ.1.submatrix (joinBits (ℓ + m) s)
  have hY0h : Y0ᴴ = Y0 := by
    rw [hY0, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPs.isHermitian.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hYsa : IsSelfAdjoint (Y0 * Y0) := by
    have := IsSelfAdjoint.star_mul_self Y0
    rwa [show star Y0 = Y0ᴴ from rfl, hY0h] at this
  have hE0 : 0 ≤ E := Matrix.nonneg_iff_posSemidef.mpr (E_psd U hρ s)
  have hle1 : E ≤ Y0 * Y0 + (((P ^ 2 + P / 2 ^ ℓ) * k₀ : ℝ) : ℂ) • (1 : Matrix (Fin k₀) (Fin k₀) ℂ) :=
    Matrix.le_iff.mpr (E_upper U hρ s hU)
  have hle2 : Y0 * Y0 ≤ algebraMap ℝ _ ‖Y0 * Y0‖ := IsSelfAdjoint.le_algebraMap_norm_self hYsa
  have hle : E ≤ algebraMap ℝ (Matrix (Fin k₀) (Fin k₀) ℂ) (‖Y0 * Y0‖ + (P ^ 2 + P / 2 ^ ℓ) * k₀) := by
    refine hle1.trans ?_
    rw [map_add]
    refine add_le_add hle2 (le_of_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hP0 := prefixMass_nonneg hρ s
  have hKnn : 0 ≤ ‖Y0 * Y0‖ + (P ^ 2 + P / 2 ^ ℓ) * k₀ := by positivity
  have hnorm := (CStarAlgebra.norm_le_iff_le_algebraMap E hKnn hE0).mpr hle
  have hY0n : ‖Y0‖ ≤ P := by
    rw [hY0]
    refine (norm_conj_le (U s) hU _).trans ?_
    exact norm_psd_le_trace _ hPs
  have hYn : ‖Y0 * Y0‖ ≤ P * P :=
    (norm_mul_le _ _).trans (mul_le_mul hY0n hY0n (norm_nonneg _) hP0)
  have hk0 : (k₀ : ℝ) ≤ 2 * k := by exact_mod_cast hk₀
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : 0 ≤ P ^ 2 + P / 2 ^ ℓ := by positivity
  have hPP : P * P ≤ P ^ 2 + P / 2 ^ ℓ := by
    have : 0 ≤ P / 2 ^ ℓ := by positivity
    nlinarith
  calc ‖E‖ ≤ ‖Y0 * Y0‖ + (P ^ 2 + P / 2 ^ ℓ) * k₀ := hnorm
    _ ≤ (P ^ 2 + P / 2 ^ ℓ) * k + (P ^ 2 + P / 2 ^ ℓ) * (2 * k) := by
        gcongr
        nlinarith
    _ = 3 * k * (P ^ 2 + P / 2 ^ ℓ) := by ring
end EST
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA in
theorem solution (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hn : ℓ + m = n) (hρ : IsDensity ρ) (hk : 1 ≤ k) (hk₀ : k₀ ≤ 2 * k)
    (hU : ∀ s, IsIsometry (U s)) (r : Fin (alg3R ℓ k M p)) (s : Bits ℓ) :
    opNorm ((alg3Protocol ch n ℓ m k₀ k M p δ U).expect ρ
        (fun (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
            (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) =>
          (alg3Rounds n ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r s *
            (alg3Rounds n ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r s)) ≤
      3 * k * (prefixMass ℓ m ρ s ^ 2 + prefixMass ℓ m ρ s / 2 ^ ℓ) := by
  subst hn
  have h := EST.moment_eq (k₀ := k₀) U ρ hρ r s
  unfold opNorm
  have h2 : (alg3Protocol ch (ℓ + m) ℓ m k₀ k M p δ U).expect ρ
        (fun (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
            (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits (ℓ + m)) =>
          (alg3Rounds (ℓ + m) ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r s *
            (alg3Rounds (ℓ + m) ℓ m k₀ (alg3R ℓ k M p) U rnd (fun r' x j => out (r', x, j))).val r s) =
      ((Fintype.card (SymF2 m × Bits m) : ℂ))⁻¹ • ∑ p : SymF2 m × Bits m, EST.Phi U ρ s p := by
    simp only [PauliProtocol.expect, PauliProtocol.weight]
    exact h
  rw [h2]
  exact EST.E_norm U hρ s hk hk₀ (hU s)
end
