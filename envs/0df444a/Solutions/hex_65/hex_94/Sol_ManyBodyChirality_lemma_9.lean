-- Prove2me | solution 1 for ManyBodyChirality.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:37:59.482483+00:00
-- url     : https://prove2.me/submissions/27c7889b-86b8-43a8-9164-96f35102481e

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit
import Theorems.hex_b6.hex_0d.Thm_ManyBodyChirality_lemma_2

open Matrix

open ManyBodyChirality

namespace L9

variable {d : ℕ} [NeZero d]

/-- the character `x ↦ ω^{x.val}` of `ZMod d` -/
noncomputable def chi (d : ℕ) (x : ZMod d) : ℂ := omega d ^ x.val

theorem omega_pow_d : omega d ^ d = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [show (d : ℂ) * (2 * Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem omega_pow_mod (n : ℕ) : omega d ^ (n % d) = omega d ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, omega_pow_d, one_pow, mul_one]

theorem chi_add (x y : ZMod d) : chi d (x + y) = chi d x * chi d y := by
  unfold chi
  rw [ZMod.val_add, omega_pow_mod, pow_add]

theorem chi_zero : chi d 0 = 1 := by simp [chi]

theorem norm_omega : ‖omega d‖ = 1 := by
  unfold omega
  rw [Complex.norm_exp]
  simp

theorem chi_neg (x : ZMod d) : chi d (-x) = star (chi d x) := by
  have h1 : chi d (-x) * chi d x = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h2 : chi d x * star (chi d x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold chi
    rw [norm_pow, norm_omega]
    simp
  calc chi d (-x) = chi d (-x) * (chi d x * star (chi d x)) := by rw [h2, mul_one]
    _ = (chi d (-x) * chi d x) * star (chi d x) := by ring
    _ = star (chi d x) := by rw [h1, one_mul]

theorem pauliXZ_apply (a b i j : ZMod d) :
    pauliXZ d a b i j = if i = j + a then chi d (b * j) else 0 := rfl

theorem pauli_mul (a1 b1 a2 b2 : ZMod d) :
    pauliXZ d a1 b1 * pauliXZ d a2 b2 = chi d (b1 * a2) • pauliXZ d (a1 + a2) (b1 + b2) := by
  ext i j
  simp only [Matrix.mul_apply, pauliXZ_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single (j + a2)]
  · simp only [if_true]
    by_cases h : i = j + a2 + a1
    · have h' : i = j + (a1 + a2) := by rw [h]; ring
      rw [if_pos h, if_pos h', ← chi_add, ← chi_add]
      congr 1
      ring
    · have h' : ¬ i = j + (a1 + a2) := fun h2 => h (by rw [h2]; ring)
      rw [if_neg h, if_neg h']
  · intro l _ hl
    simp [hl]
  · simp

theorem pauli_zero : pauliXZ d 0 0 = 1 := by
  ext i j
  simp [pauliXZ_apply, Matrix.one_apply, chi_zero]

theorem pauli_pow (a b : ZMod d) (n : ℕ) :
    pauliXZ d a b ^ n = chi d (a * b * ((n.choose 2 : ℕ) : ZMod d)) •
      pauliXZ d ((n : ZMod d) * a) ((n : ZMod d) * b) := by
  induction n with
  | zero => simp [chi_zero, pauli_zero]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.smul_mul, pauli_mul, smul_smul, ← chi_add]
    congr 2
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    · push_cast; ring
    · push_cast; ring

section prodOp

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]

theorem prodOp_mul (w w' : ι → Matrix Q Q ℂ) :
    prodOp w * prodOp w' = prodOp (fun i => w i * w' i) := by
  ext x y
  simp only [Matrix.mul_apply, prodOp, Matrix.of_apply]
  rw [Fintype.prod_sum (fun i c => w i (x i) c * w' i c (y i))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem prodOp_conjTranspose (w : ι → Matrix Q Q ℂ) :
    (prodOp w)ᴴ = prodOp (fun i => (w i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp, Matrix.of_apply, star_prod]

theorem prodOp_one : prodOp (fun _ : ι => (1 : Matrix Q Q ℂ)) = 1 := by
  ext x y
  simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

theorem prodOp_smul (c : ι → ℂ) (w : ι → Matrix Q Q ℂ) :
    prodOp (fun i => c i • w i) = (∏ i, c i) • prodOp w := by
  ext x y
  simp only [prodOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem conjM_prodOp (w : ι → Matrix Q Q ℂ) :
    conjM (prodOp w) = prodOp (fun i => conjM (w i)) := by
  ext x y
  simp only [conjM, prodOp, Matrix.map_apply, Matrix.of_apply, star_prod]

theorem prodOp_pow (w : ι → Matrix Q Q ℂ) (n : ℕ) :
    prodOp w ^ n = prodOp (fun i => w i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact prodOp_one.symm
  | succ n ih => rw [pow_succ, ih, prodOp_mul]; simp only [pow_succ]

end prodOp

theorem conjM_mul {n : Type} [Fintype n] (A B : Matrix n n ℂ) : conjM (A * B) = conjM A * conjM B := by
  ext i j
  simp [conjM, Matrix.mul_apply, map_sum]

theorem conjM_conjM {n : Type} (A : Matrix n n ℂ) : conjM (conjM A) = A := by
  ext i j; simp [conjM]

theorem conjM_pauli (a b : ZMod d) : conjM (pauliXZ d a b) = pauliXZ d a (-b) := by
  ext i j
  simp only [conjM, Matrix.map_apply, pauliXZ_apply]
  split_ifs
  · rw [neg_mul, chi_neg]
  · simp

/-- multiplication by a unit `u` as a permutation matrix -/
def mulMat (u : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ := Matrix.of fun i j => if i = u * j then 1 else 0

theorem mulMat_conjTranspose (u : ZMod d) :
    (mulMat u)ᴴ = Matrix.of fun i j => if j = u * i then 1 else 0 := by
  ext i j
  simp only [Matrix.conjTranspose_apply, mulMat, Matrix.of_apply]
  split_ifs <;> simp

theorem mulMat_conj_pauli (u v : ZMod d) (huv : u * v = 1) (a b : ZMod d) :
    mulMat u * pauliXZ d a b * (mulMat u)ᴴ = pauliXZ d (u * a) (v * b) := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  have key : ∀ i l : ZMod d, (i = u * l) ↔ (l = v * i) := fun i l =>
    ⟨fun h => by rw [h, ← mul_assoc, hvu, one_mul], fun h => by rw [h, ← mul_assoc, huv, one_mul]⟩
  rw [mulMat_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, mulMat, Matrix.of_apply, key]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [pauliXZ_apply, pauliXZ_apply]
  have hiff : (v * i = v * j + a) ↔ (i = j + u * a) := by
    constructor
    · intro h
      calc i = u * (v * i) := by rw [← mul_assoc, huv, one_mul]
        _ = u * (v * j + a) := by rw [h]
        _ = j + u * a := by rw [mul_add, ← mul_assoc, huv, one_mul]
    · intro h
      rw [h, mul_add, ← mul_assoc, hvu, one_mul]
  by_cases h : i = j + u * a
  · rw [if_pos (hiff.mpr h), if_pos h]
    congr 1
    ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem mulMat_conjTranspose_eq (u v : ZMod d) (huv : u * v = 1) : (mulMat u)ᴴ = mulMat v := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  rw [mulMat_conjTranspose]
  ext i j
  simp only [mulMat, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [h, ← mul_assoc, hvu, one_mul]
  · intro h; rw [h, ← mul_assoc, huv, one_mul]

theorem mulMat_mul_conjTranspose (u v : ZMod d) (huv : u * v = 1) :
    mulMat u * (mulMat u)ᴴ = 1 := by
  have h := mulMat_conj_pauli u v huv 0 0
  rw [pauli_zero, Matrix.mul_one, mul_zero, mul_zero, pauli_zero] at h
  exact h

theorem mulMat_conjTranspose_mul (u v : ZMod d) (huv : u * v = 1) :
    (mulMat u)ᴴ * mulMat u = 1 := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  rw [mulMat_conjTranspose_eq u v huv]
  have h := mulMat_mul_conjTranspose v u hvu
  rw [mulMat_conjTranspose_eq v u hvu] at h
  exact h

theorem mulMat_clifford (u v : ZMod d) (huv : u * v = 1) : IsClifford d (mulMat u) := by
  refine ⟨?_, ⟨u * 1, v * 0, 1, ?_⟩, ⟨u * 0, v * 1, 1, ?_⟩⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact mulMat_mul_conjTranspose u v huv
  · rw [one_smul]; exact mulMat_conj_pauli u v huv 1 0
  · rw [one_smul]; exact mulMat_conj_pauli u v huv 0 1

/-- the Pauli exponents of `sitePauli` -/
def sp (k : ℤ) (c : Fin 3) (w : Bool) : ZMod d × ZMod d :=
  if c = 0 then (1, 0)
  else if c = 1 then (0, if w then -(k : ZMod d) else (k : ZMod d))
  else (-1, if w then (k : ZMod d) else -(k : ZMod d))

theorem sitePauli_eq (k : ℤ) (c : Fin 3) (w : Bool) :
    sitePauli d k c w = pauliXZ d (sp (d := d) k c w).1 (sp (d := d) k c w).2 := by
  unfold sitePauli sp
  split_ifs <;> rfl

theorem sp_prod_true (k : ℤ) (c : Fin 3) :
    (sp (d := d) k c true).1 * (sp (d := d) k c true).2 =
      -((sp (d := d) k c false).1 * (sp (d := d) k c false).2) := by
  unfold sp
  by_cases h0 : c = 0
  · simp [h0]
  · by_cases h1 : c = 1
    · simp [h0, h1]
    · simp [h0, h1]

theorem phase_face {m : ℕ} (f : Face m) (β : ZMod d) :
    ∏ v ∈ faceVerts f, chi d (if v.1 then -β else β) = 1 := by
  classical
  let S : Finset (Face m) := {0, (1, 0), (0, 1)}
  have hdec : faceVerts f = S.image (fun s => (false, f - s)) ∪
      S.image (fun s => (true, (f - (1, 1)) + s)) := by
    have e1 : f - (1, 1) + (1, 0) = f - (0, 1) := by
      ext <;> simp <;> ring
    have e2 : f - (1, 1) + (0, 1) = f - (1, 0) := by
      ext <;> simp <;> ring
    ext ⟨b, x⟩
    simp only [faceVerts, S, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h
      · exact Or.inl ⟨0, Or.inl rfl, rfl, by simp⟩
      · exact Or.inl ⟨(1, 0), Or.inr (Or.inl rfl), rfl, rfl⟩
      · exact Or.inl ⟨(0, 1), Or.inr (Or.inr rfl), rfl, rfl⟩
      · exact Or.inr ⟨(0, 1), Or.inr (Or.inr rfl), rfl, e2⟩
      · exact Or.inr ⟨(1, 0), Or.inr (Or.inl rfl), rfl, e1⟩
      · exact Or.inr ⟨0, Or.inl rfl, rfl, by simp⟩
    · rintro (⟨s, hs, hb, hx⟩ | ⟨s, hs, hb, hx⟩) <;> subst hb <;> subst hx <;>
        rcases hs with rfl | rfl | rfl <;> simp [e1, e2]
  have hdisj : Disjoint (S.image (fun s => (false, f - s)))
      (S.image (fun s => (true, (f - (1, 1)) + s))) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_image] at hv hv'
    obtain ⟨s, _, rfl⟩ := hv
    obtain ⟨s', _, h⟩ := hv'
    simp at h
  have hinj1 : Set.InjOn (fun s : Face m => (false, f - s)) S := by
    intro a _ b _ h
    simp only [Prod.mk.injEq, true_and, sub_right_inj] at h
    exact h
  have hinj2 : Set.InjOn (fun s : Face m => (true, (f - (1, 1)) + s)) S := by
    intro a _ b _ h
    simp only [Prod.mk.injEq, true_and, add_right_inj] at h
    exact h
  rw [hdec, Finset.prod_union hdisj, Finset.prod_image hinj1, Finset.prod_image hinj2]
  simp only [Bool.false_eq_true, if_false, if_true, Finset.prod_const]
  rw [← mul_pow, ← chi_add, add_neg_cancel, chi_zero, one_pow]

/-- the face operator with all Pauli exponents scaled by `t` -/
noncomputable def scaledFace (k : ℤ) {m : ℕ} (t : ZMod d) (f : Face m) :
    Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
  prodOp fun v => if v ∈ faceVerts f then
    pauliXZ d (t * (sp (d := d) k (color f) v.1).1) (t * (sp (d := d) k (color f) v.1).2) else 1

theorem faceStab_eq (k : ℤ) {m : ℕ} (f : Face m) : faceStab d k m f = scaledFace k 1 f := by
  unfold faceStab scaledFace
  congr 1
  funext v
  simp only [one_mul, sitePauli_eq]

theorem faceStab_pow (k : ℤ) {m : ℕ} (f : Face m) (n : ℕ) :
    faceStab d k m f ^ n = scaledFace k (n : ZMod d) f := by
  rw [faceStab_eq, scaledFace, prodOp_pow]
  have hfun : (fun v : Vert m => (if v ∈ faceVerts f then
      pauliXZ d (1 * (sp (d := d) k (color f) v.1).1) (1 * (sp (d := d) k (color f) v.1).2)
      else 1) ^ n) = fun v => (if v ∈ faceVerts f then
        chi d (if v.1 then -((sp (d := d) k (color f) false).1 * (sp (d := d) k (color f) false).2 *
          ((n.choose 2 : ℕ) : ZMod d)) else
          (sp (d := d) k (color f) false).1 * (sp (d := d) k (color f) false).2 *
            ((n.choose 2 : ℕ) : ZMod d)) else 1) •
        (if v ∈ faceVerts f then pauliXZ d ((n : ZMod d) * (sp (d := d) k (color f) v.1).1)
          ((n : ZMod d) * (sp (d := d) k (color f) v.1).2) else 1) := by
    have hph : ∀ b : Bool, (sp (d := d) k (color f) b).1 * (sp (d := d) k (color f) b).2 *
        ((n.choose 2 : ℕ) : ZMod d) = if b then -((sp (d := d) k (color f) false).1 *
          (sp (d := d) k (color f) false).2 * ((n.choose 2 : ℕ) : ZMod d)) else
          (sp (d := d) k (color f) false).1 * (sp (d := d) k (color f) false).2 *
            ((n.choose 2 : ℕ) : ZMod d) := by
      intro b
      cases b
      · simp
      · simp only [if_true]
        rw [sp_prod_true, neg_mul]
    funext v
    by_cases hv : v ∈ faceVerts f
    · rw [if_pos hv, if_pos hv, if_pos hv, pauli_pow]
      simp only [one_mul]
      rw [hph v.1]
    · rw [if_neg hv, if_neg hv, if_neg hv, one_pow, one_smul]
  rw [hfun, prodOp_smul, Fintype.prod_ite_mem, phase_face, one_smul, scaledFace]

theorem conjM_one {n : Type} [DecidableEq n] : conjM (1 : Matrix n n ℂ) = 1 := by
  ext i j; simp [conjM, Matrix.one_apply]

theorem conjM_add {n : Type} (A B : Matrix n n ℂ) : conjM (A + B) = conjM A + conjM B := by
  ext i j; simp [conjM]

theorem conjM_smul {n : Type} (c : ℂ) (A : Matrix n n ℂ) : conjM (c • A) = star c • conjM A := by
  ext i j; simp [conjM]

theorem conj_face (u : ZMod d) (hu : u * (-u) = 1) (k : ℤ) {m : ℕ} (f : Face m) :
    conjM (prodOp (fun _ : Vert m => mulMat u) * faceStab d k m f *
      (prodOp (fun _ : Vert m => mulMat u))ᴴ) = scaledFace k u f := by
  rw [faceStab_eq, scaledFace, prodOp_conjTranspose, prodOp_mul, prodOp_mul, conjM_prodOp,
    scaledFace]
  congr 1
  funext x
  by_cases hx : x ∈ faceVerts f
  · simp only [if_pos hx, one_mul]
    rw [mulMat_conj_pauli u (-u) hu, conjM_pauli]
    congr 1
    ring
  · simp only [if_neg hx, Matrix.mul_one, mulMat_mul_conjTranspose u (-u) hu, conjM_one]

theorem conj_face' (u : ZMod d) (hu : u * (-u) = 1) (k : ℤ) {m : ℕ} (f : Face m) :
    (prodOp (fun _ : Vert m => mulMat u))ᴴ * conjM (faceStab d k m f) *
      prodOp (fun _ : Vert m => mulMat u) = scaledFace k (-u) f := by
  have hu' : (-u) * u = 1 := by rw [mul_comm]; exact hu
  have hU : mulMat u = (mulMat (-u))ᴴ := (mulMat_conjTranspose_eq (-u) u hu').symm
  rw [faceStab_eq, scaledFace, prodOp_conjTranspose, conjM_prodOp, prodOp_mul, hU,
    prodOp_mul, scaledFace]
  rw [← hU, mulMat_conjTranspose_eq u (-u) hu, ← mulMat_conjTranspose_eq (-u) u hu']
  congr 1
  funext x
  by_cases hx : x ∈ faceVerts f
  · simp only [if_pos hx, one_mul]
    rw [conjM_pauli, mulMat_conj_pauli (-u) u hu']
    congr 1
    ring
  · simp only [if_neg hx, conjM_one, Matrix.mul_one, mulMat_mul_conjTranspose (-u) u hu']

end L9

theorem solution (d : ℕ) [NeZero d] (k : ℤ) (hk : Int.gcd k d = 1)
    (hiso : (Zkd d k).Iso (Zkd d (-k))) :
    ∃ V : Matrix (ZMod d) (ZMod d) ℂ, IsClifford d V ∧
      ∀ m : ℕ, prodOp (fun _ : Vert m => V) * rho d k m * (prodOp fun _ : Vert m => V)ᴴ =
        conjM (rho d k m) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hgcd : Nat.gcd d k.natAbs = 1 := by
    rw [Nat.gcd_comm]
    simpa [Int.gcd] using hk
  have h2 := (lemma_2 d hd k).mp hiso
  rw [hgcd, Nat.div_one] at h2
  obtain ⟨u, hu⟩ := h2
  have huv : u * (-u) = 1 := by rw [mul_neg, ← sq, hu, neg_neg]
  have huv' : (-u) * u = 1 := by rw [mul_comm]; exact huv
  refine ⟨L9.mulMat u, L9.mulMat_clifford u (-u) huv, fun m => ?_⟩
  set W := prodOp (fun _ : Vert m => L9.mulMat u) with hW
  have hWW : W * Wᴴ = 1 := by
    rw [hW, L9.prodOp_conjTranspose, L9.prodOp_mul]
    simp only [L9.mulMat_mul_conjTranspose u (-u) huv]
    exact L9.prodOp_one
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, L9.prodOp_conjTranspose, L9.prodOp_mul]
    simp only [L9.mulMat_conjTranspose_mul u (-u) huv]
    exact L9.prodOp_one
  -- the antiunitary symmetry `Ψ X = (W X W†)*` and its inverse
  let psi : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ → Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
    fun X => conjM (W * X * Wᴴ)
  let psi' : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ → Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
    fun X => Wᴴ * conjM X * W
  have hpp' : ∀ X, psi (psi' X) = X := by
    intro X
    simp only [psi, psi']
    rw [show W * (Wᴴ * conjM X * W) * Wᴴ = (W * Wᴴ) * conjM X * (W * Wᴴ) by
      simp only [mul_assoc], hWW, one_mul, mul_one, L9.conjM_conjM]
  have hp'p : ∀ X, psi' (psi X) = X := by
    intro X
    simp only [psi, psi']
    rw [L9.conjM_conjM, show Wᴴ * (W * X * Wᴴ) * W = (Wᴴ * W) * X * (Wᴴ * W) by
      simp only [mul_assoc], hWW', one_mul, mul_one]
  have hinj : Function.Injective psi := fun X Y h => by
    rw [← hp'p X, ← hp'p Y, h]
  let Ψ : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ →* Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
    { toFun := psi
      map_one' := by
        show conjM (W * 1 * Wᴴ) = 1
        rw [mul_one, hWW, L9.conjM_one]
      map_mul' := fun X Y => by
        have key : W * (X * Y) * Wᴴ = W * X * Wᴴ * (W * Y * Wᴴ) := by
          calc W * (X * Y) * Wᴴ = W * X * (Wᴴ * W) * Y * Wᴴ := by
                rw [hWW', mul_one]; simp only [mul_assoc]
            _ = W * X * Wᴴ * (W * Y * Wᴴ) := by simp only [mul_assoc]
        show conjM (W * (X * Y) * Wᴴ) = conjM (W * X * Wᴴ) * conjM (W * Y * Wᴴ)
        rw [key, L9.conjM_mul] }
  let Ψ' : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ →* Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
    { toFun := psi'
      map_one' := by
        show Wᴴ * conjM 1 * W = 1
        rw [L9.conjM_one, mul_one, hWW']
      map_mul' := fun X Y => by
        show Wᴴ * conjM (X * Y) * W = Wᴴ * conjM X * W * (Wᴴ * conjM Y * W)
        rw [L9.conjM_mul]
        calc Wᴴ * (conjM X * conjM Y) * W = Wᴴ * conjM X * (W * Wᴴ) * conjM Y * W := by
              rw [hWW, mul_one]; simp only [mul_assoc]
          _ = Wᴴ * conjM X * W * (Wᴴ * conjM Y * W) := by simp only [mul_assoc] }
  let S := Submonoid.closure (Set.range (faceStab d k m))
  have hΨS : ∀ X ∈ S, psi X ∈ S := by
    intro X hX
    have hle : S ≤ S.comap Ψ := by
      rw [Submonoid.closure_le]
      rintro _ ⟨f, rfl⟩
      show psi (faceStab d k m f) ∈ S
      have : psi (faceStab d k m f) = faceStab d k m f ^ u.val := by
        rw [L9.faceStab_pow, ZMod.natCast_zmod_val]
        exact L9.conj_face u huv k f
      rw [this]
      exact Submonoid.pow_mem _
        (Submonoid.subset_closure (s := Set.range (faceStab d k m)) (Set.mem_range_self f)) _
    exact hle hX
  have hΨ'S : ∀ X ∈ S, psi' X ∈ S := by
    intro X hX
    have hle : S ≤ S.comap Ψ' := by
      rw [Submonoid.closure_le]
      rintro _ ⟨f, rfl⟩
      show psi' (faceStab d k m f) ∈ S
      have : psi' (faceStab d k m f) = faceStab d k m f ^ (-u).val := by
        rw [L9.faceStab_pow, ZMod.natCast_zmod_val]
        exact L9.conj_face' u huv k f
      rw [this]
      exact Submonoid.pow_mem _
        (Submonoid.subset_closure (s := Set.range (faceStab d k m)) (Set.mem_range_self f)) _
    exact hle hX
  have himage : psi '' (S : Set _) = (S : Set _) := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hΨS Y hY
    · intro hX
      exact ⟨psi' X, hΨ'S X hX, hpp' X⟩
  -- additivity of `psi`
  let ΨA : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ →+ Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
    { toFun := psi
      map_zero' := by
        show conjM (W * 0 * Wᴴ) = 0
        rw [mul_zero, zero_mul]
        ext i j; simp [conjM]
      map_add' := fun X Y => by
        show conjM (W * (X + Y) * Wᴴ) = conjM (W * X * Wᴴ) + conjM (W * Y * Wᴴ)
        rw [mul_add, add_mul, L9.conjM_add] }
  have hsum : psi (∑ᶠ (O : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (_ : O ∈ (S : Set _)), O) =
      ∑ᶠ (O : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (_ : O ∈ (S : Set _)), O := by
    have e1 : psi (∑ᶠ (O : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (_ : O ∈ (S : Set _)), O) =
        ∑ᶠ (O : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (_ : O ∈ (S : Set _)), psi O := by
      show ΨA _ = _
      rw [ΨA.map_finsum_of_injective hinj]
      congr 1
      funext O
      exact ΨA.map_finsum_of_injective hinj _
    rw [e1, ← finsum_mem_image (f := fun O => O) (fun a _ b _ h => hinj h), himage]
  have hpsi_rho : psi (rho d k m) = rho d k m := by
    unfold rho stabState
    simp only [psi]
    rw [Matrix.mul_smul, Matrix.smul_mul, L9.conjM_smul]
    have hstar : star (((d : ℂ) ^ Fintype.card (Vert m))⁻¹) = ((d : ℂ) ^ Fintype.card (Vert m))⁻¹ := by
      simp
    rw [hstar]
    have hsum' := hsum
    simp only [psi] at hsum'
    show ((d : ℂ) ^ Fintype.card (Vert m))⁻¹ •
        conjM (W * (∑ᶠ (O : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (_ : O ∈ (S : Set _)), O) * Wᴴ) =
      ((d : ℂ) ^ Fintype.card (Vert m))⁻¹ •
        ∑ᶠ (O : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (_ : O ∈ (S : Set _)), O
    rw [hsum']
  calc W * rho d k m * Wᴴ = conjM (psi (rho d k m)) := by simp only [psi, L9.conjM_conjM]
    _ = conjM (rho d k m) := by rw [hpsi_rho]
