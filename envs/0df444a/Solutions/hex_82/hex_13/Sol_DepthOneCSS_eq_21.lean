-- Prove2me | solution 1 for DepthOneCSS.eq_21
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:57:20.363621+00:00
-- url     : https://prove2.me/submissions/28ea6f33-f91a-4988-9618-d9e8373f2bb3

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_82132ebb

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma bvec_add_self (v : BVec ι) : v + v = 0 := by
  funext i; simp [CharTwo.add_self_eq_zero]

lemma bvec_add_add_cancel (x v : BVec ι) : x + v + v = x := by
  rw [add_assoc, bvec_add_self, add_zero]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma pauliX_mulVec (a : BVec ι) (ψ : Vec ι) : pauliX a *ᵥ ψ = fun x => ψ (x + a) := by
  funext x
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ y : BVec ι, (x = y + a) ↔ (y = x + a) := by
    intro y; constructor <;> intro h <;> subst h <;> simp [bvec_add_add_cancel]
  simp only [this]
  simp

lemma pauliZ_mulVec (b : BVec ι) (ψ : Vec ι) :
    pauliZ b *ᵥ ψ = fun x => (-1 : ℂ) ^ (b ⬝ᵥ x).val * ψ x := by
  funext x
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp only [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]

lemma code_inv {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {g : BVec ι} (hg : g ∈ C.SX)
    (x : BVec ι) : ψ (x + g) = ψ x := by
  have := congrFun (((mem_codeSpace C ψ).mp hψ).1 g hg) x
  rw [pauliX_mulVec] at this
  exact this

lemma neg_one_pow_val (z : ZMod 2) : (-1 : ℂ) ^ z.val = if z = 0 then 1 else -1 := by
  rcases zmod2_cases z with h | h <;> subst h <;> simp [ZMod.val_one]

lemma code_sign {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {h : BVec ι} (hh : h ∈ C.SZ)
    (x : BVec ι) : (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x = ψ x := by
  have := congrFun (((mem_codeSpace C ψ).mp hψ).2 h hh) x
  rw [pauliZ_mulVec] at this
  exact this

lemma code_zero {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : x ∉ perp C.SZ) : ψ x = 0 := by
  rw [mem_perp] at hx
  push_neg at hx
  obtain ⟨h, hh, hne⟩ := hx
  have := code_sign hψ hh x
  rw [neg_one_pow_val, if_neg hne] at this
  have h2 : (2 : ℂ) * ψ x = 0 := by linear_combination -this
  simpa using h2

lemma val_add_eq (a b : ZMod 2) : (a + b).val = (a.val + b.val) % 2 := by
  fin_cases a <;> fin_cases b <;> rfl

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [val_add_eq, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma pauliZ_pauliX_comm_iff (a b : BVec ι) :
    pauliZ b * pauliX a = pauliX a * pauliZ b ↔ b ⬝ᵥ a = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h a) 0
    simp only [pauliZ, pauliX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      zero_add, if_true, mul_one, dotProduct_zero, ZMod.val_zero, pow_zero] at this
    by_contra hne
    rw [neg_one_pow_val, if_neg hne] at this
    norm_num at this
  · intro h
    ext x y
    simp only [pauliZ, pauliX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hxy : x = y + a
    · subst hxy
      simp [dotProduct_add, h]
    · simp [hxy]

/-- The scalar `1/√2`. -/
noncomputable abbrev rr : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma sqrtX_mulVec (L : Finset ι) (g : Vec ι) (x : BVec ι) :
    (sqrtXParity L *ᵥ g) x = rr * (g x - I * g (x + ind L)) := by
  unfold sqrtXParity
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    pauliX_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- Multiplication by a function invariant under all the shifts `ind (L j)` commutes with the
layer of `√X` rotations. -/
lemma prod_sqrtX_mul_fun {n : ℕ} (L : Fin n → Finset ι) (g : BVec ι → ℂ)
    (hg : ∀ j x, g (x + ind (L j)) = g x) (φ : Vec ι) :
    (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (fun x => g x * φ x) =
      fun x => g x * ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ φ) x := by
  induction n generalizing φ with
  | zero => funext x; simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ih (fun j => L j.succ) (fun j x => hg j.succ x)]
    funext x
    rw [sqrtX_mulVec, sqrtX_mulVec, hg 0 x]
    ring

lemma permOp_equiv_mulVec (e : BVec ι ≃ BVec ι) (φ : Vec ι) (x : BVec ι) :
    (permOp e *ᵥ φ) x = φ (e.symm x) := by
  simp only [permOp, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ y, (x = e y) ↔ (y = e.symm x) := fun y => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  simp

lemma permOp_mul' (f g : BVec ι → BVec ι) : permOp f * permOp g = permOp (f ∘ g) := by
  ext x y
  simp [Matrix.mul_apply, permOp]

lemma permOp_mul_apply (e : BVec ι ≃ BVec ι) (A : Op ι) (x z : BVec ι) :
    (permOp e * A) x z = A (e.symm x) z := by
  rw [Matrix.mul_apply]
  simp only [permOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ w, (x = e w) ↔ (w = e.symm x) := fun w => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  simp

lemma mul_permOp_conj_apply (e : BVec ι ≃ BVec ι) (A : Op ι) (x y : BVec ι) :
    (A * (permOp e)ᴴ) x y = A x (e.symm y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  have : ∀ z, (y = e z) ↔ (z = e.symm y) := fun z => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [this]
  simp

lemma conj_perm (e : BVec ι ≃ BVec ι) (A : Op ι) :
    permOp e * A * (permOp e)ᴴ = Matrix.of fun x y => A (e.symm x) (e.symm y) := by
  ext x y
  rw [mul_permOp_conj_apply, permOp_mul_apply, Matrix.of_apply]

end General

section Coupled

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma matE_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (a : BVec σ)
    (u : BVec κ) :
    matE M N *ᵥ joinVec a u = joinVec (a + M *ᵥ (N *ᵥ a + u)) (N *ᵥ a + u) := by
  unfold matE joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
  · rw [Matrix.one_mulVec]

lemma matEinvT_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (z : BVec σ)
    (y : BVec κ) :
    matEinvT M N *ᵥ joinVec z y = joinVec (z + Nᵀ *ᵥ y) (Mᵀ *ᵥ (z + Nᵀ *ᵥ y) + y) := by
  unfold matEinvT joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.one_mulVec]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma mat_add_self {m n : Type*} (A : Matrix m n (ZMod 2)) : A + A = 0 := by
  ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact CharTwo.add_self_eq_zero _

lemma FT_mul_E (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matEinvT M N)ᵀ * matE M N = 1 := by
  unfold matEinvT matE
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_mul]
  rw [← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, add_assoc, mat_add_self, add_zero]
  · rw [Matrix.one_mul, Matrix.mul_one, mat_add_self]
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      mat_add_self]
  · rw [Matrix.mul_one, add_comm (1 : Matrix κ κ (ZMod 2)), ← add_assoc, mat_add_self, zero_add]

lemma E_mul_FT (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matE M N * (matEinvT M N)ᵀ = 1 := mul_eq_one_comm.mp (FT_mul_E M N)

def eW (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : BVec (σ ⊕ κ) ≃ BVec (σ ⊕ κ) where
  toFun x := matE M N *ᵥ x
  invFun y := (matEinvT M N)ᵀ *ᵥ y
  left_inv x := by simp only [Matrix.mulVec_mulVec, FT_mul_E, Matrix.one_mulVec]
  right_inv y := by simp only [Matrix.mulVec_mulVec, E_mul_FT, Matrix.one_mulVec]

lemma opW_eq (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    opW M N = permOp (eW M N) := by
  unfold opW opU opV
  rw [permOp_mul']
  congr 1
  funext x
  show uMap M (vMap N x) = matE M N *ᵥ x
  have hx : x = joinVec (seedPart x) (kernelPart x) := (joinVec_parts x).symm
  calc uMap M (vMap N x) = joinVec (seedPart x + M *ᵥ (kernelPart x + N *ᵥ seedPart x))
        (kernelPart x + N *ᵥ seedPart x) := rfl
    _ = matE M N *ᵥ joinVec (seedPart x) (kernelPart x) := by
        rw [matE_mulVec_join, add_comm (kernelPart x)]
    _ = matE M N *ᵥ x := by rw [← hx]

lemma conj_pauliZ (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    opW M N * pauliZ v * (opW M N)ᴴ = pauliZ (matEinvT M N *ᵥ v) := by
  rw [opW_eq, conj_perm]
  ext x y
  simp only [Matrix.of_apply, pauliZ, Matrix.diagonal_apply]
  have h1 : (eW M N).symm x = (eW M N).symm y ↔ x = y := (eW M N).symm.injective.eq_iff
  have h2 : v ⬝ᵥ (eW M N).symm x = (matEinvT M N *ᵥ v) ⬝ᵥ x := by
    show v ⬝ᵥ ((matEinvT M N)ᵀ *ᵥ x) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  by_cases h : x = y
  · rw [if_pos (h1.mpr h), if_pos h, h2]
  · rw [if_neg (fun h' => h (h1.mp h')), if_neg h]

lemma opW_mulVec (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (φ : Vec (σ ⊕ κ))
    (x : BVec (σ ⊕ κ)) : (opW M N *ᵥ φ) x = φ ((matEinvT M N)ᵀ *ᵥ x) := by
  rw [opW_eq, permOp_equiv_mulVec]; rfl

lemma inrVec_dot (y : BVec κ) (w : BVec (σ ⊕ κ)) :
    (inrVec y : BVec (σ ⊕ κ)) ⬝ᵥ w = y ⬝ᵥ kernelPart w := by
  simp [inrVec, joinVec, dotProduct, Fintype.sum_sum_type, kernelPart]

/-- The decomposition of a code vector of `S ⊗ K` for a stabilizer state `K`. -/
lemma decomp (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState) {φ : Vec (σ ⊕ κ)}
    (hφ : φ ∈ codeSpace (S.prod K)) :
    φ = tensorVec (fun s => φ (joinVec s 0)) (open Classical in fun u => if u ∈ K.SX then 1 else 0) := by
  classical
  funext z
  simp only [tensorVec]
  by_cases hz : (fun q => z (Sum.inr q)) ∈ K.SX
  · rw [if_pos hz, mul_one]
    have hmem : joinVec 0 (fun q => z (Sum.inr q)) ∈ (S.prod K).SX :=
      (mem_prodSub_join _ _ _ _).mpr ⟨S.SX.zero_mem, hz⟩
    have := code_inv hφ hmem (joinVec (fun i => z (Sum.inl i)) 0)
    rw [← this]
    congr 1
    funext j; cases j <;> simp [joinVec]
  · rw [if_neg hz, mul_zero]
    apply code_zero hφ
    intro hperp
    apply hz
    rw [hK0, mem_perp]
    intro y hy
    have := (mem_perp _ _).mp hperp (joinVec 0 y)
      ((mem_prodSub_join _ _ _ _).mpr ⟨S.SZ.zero_mem, hy⟩)
    rw [← joinVec_parts z, joinVec_dot, zero_dotProduct, zero_add] at this
    exact this

lemma seed_mem (S : CSSCode σ) (K : CSSCode κ) {φ : Vec (σ ⊕ κ)}
    (hφ : φ ∈ codeSpace (S.prod K)) : (fun s => φ (joinVec s 0)) ∈ codeSpace S := by
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext s
    have hmem : joinVec g 0 ∈ (S.prod K).SX :=
      (mem_prodSub_join _ _ _ _).mpr ⟨hg, K.SX.zero_mem⟩
    have := code_inv hφ hmem (joinVec s 0)
    rw [← this]
    congr 1
    funext j; cases j <;> simp [joinVec]
  · rw [pauliZ_mulVec]
    funext s
    have hmem : joinVec h 0 ∈ (S.prod K).SZ :=
      (mem_prodSub_join _ _ _ _).mpr ⟨hh, K.SZ.zero_mem⟩
    have := code_sign hφ hmem (joinVec s 0)
    rw [joinVec_dot, dotProduct_zero, add_zero] at this
    exact this

lemma indK_mem (K : CSSCode κ) (hK0 : K.IsStabilizerState) :
    (open Classical in fun u => if u ∈ K.SX then (1 : ℂ) else 0) ∈ codeSpace K := by
  classical
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext u
    simp only [Submodule.add_mem_iff_left _ hg]
  · rw [pauliZ_mulVec]
    funext u
    by_cases hu : u ∈ K.SX
    · have h0 : h ⬝ᵥ u = 0 := by
        have := hu
        rw [hK0, mem_perp] at this
        exact this h hh
      simp [hu, h0]
    · simp [hu]

lemma tensor_mem (S : CSSCode σ) (K : CSSCode κ) {ψ : Vec σ} {χ : Vec κ}
    (hψ : ψ ∈ codeSpace S) (hχ : χ ∈ codeSpace K) : tensorVec ψ χ ∈ codeSpace (S.prod K) := by
  rw [mem_codeSpace]
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [pauliX_mulVec]
    funext z
    have hg' := (mem_prodSub _ _ g).mp hg
    simp only [tensorVec, Pi.add_apply]
    rw [show (fun i => z (Sum.inl i) + g (Sum.inl i)) =
        (fun i => z (Sum.inl i)) + (fun i => g (Sum.inl i)) from rfl,
      show (fun q => z (Sum.inr q) + g (Sum.inr q)) =
        (fun q => z (Sum.inr q)) + (fun q => g (Sum.inr q)) from rfl,
      code_inv hψ hg'.1, code_inv hχ hg'.2]
  · rw [pauliZ_mulVec]
    funext z
    have hh' := (mem_prodSub _ _ h).mp hh
    simp only [tensorVec]
    rw [← joinVec_parts h, ← joinVec_parts z, joinVec_dot, neg_one_pow_val_add]
    simp only [joinVec, Sum.elim_inl, Sum.elim_inr]
    have e1 := code_sign hψ hh'.1 (fun i => z (Sum.inl i))
    have e2 := code_sign hχ hh'.2 (fun q => z (Sum.inr q))
    calc (-1 : ℂ) ^ ((fun i => h (Sum.inl i)) ⬝ᵥ fun i => z (Sum.inl i)).val *
          (-1 : ℂ) ^ ((fun q => h (Sum.inr q)) ⬝ᵥ fun q => z (Sum.inr q)).val *
          (ψ (fun i => z (Sum.inl i)) * χ (fun q => z (Sum.inr q)))
        = ((-1 : ℂ) ^ ((fun i => h (Sum.inl i)) ⬝ᵥ fun i => z (Sum.inl i)).val *
            ψ (fun i => z (Sum.inl i))) *
          ((-1 : ℂ) ^ ((fun q => h (Sum.inr q)) ⬝ᵥ fun q => z (Sum.inr q)).val *
            χ (fun q => z (Sum.inr q))) := by ring
      _ = _ := by rw [e1, e2]

lemma of_mulVec_apply {m l : Type*} [Fintype l] (f : m → l → ZMod 2) (v : l → ZMod 2) (j : m) :
    ((Matrix.of f) *ᵥ v) j = f j ⬝ᵥ v := rfl

end Coupled

end P2M_82132ebb

open P2M_82132ebb in
theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ} (L : Fin n → Finset (σ ⊕ κ))
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState) :
    ((∀ y ∈ K.SZ, ∀ j,
        (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
          pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) →
      (∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) ∧
      ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (U *ᵥ ψ) χ) ∧
    ((∀ y ∈ K.SZ, ∀ j,
        (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
          pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
      ∀ y ∈ K.SZ,
        ((Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) +
          ((Matrix.of fun j i => ind (L j) (Sum.inl i) : Matrix (Fin n) σ (ZMod 2)) +
            (Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) * Mᵀ) * Nᵀ)
          *ᵥ y = 0) ∧
    (N = 0 →
      ((∀ y ∈ K.SZ, ∀ j,
          (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
            pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
        ∀ y ∈ K.SZ, (Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) *ᵥ y = 0)) := by
  have hcomm_iff : ∀ y : BVec κ, ∀ j : Fin n,
      ((opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
        pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
      (matEinvT M N *ᵥ (inrVec y : BVec (σ ⊕ κ))) ⬝ᵥ ind (L j) = 0 := by
    intro y j
    rw [conj_pauliZ]
    exact pauliZ_pauliX_comm_iff _ _
  have hmat : ∀ y : BVec κ, ∀ j : Fin n,
      (matEinvT M N *ᵥ (inrVec y : BVec (σ ⊕ κ))) ⬝ᵥ ind (L j) =
      (((Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) +
          ((Matrix.of fun j i => ind (L j) (Sum.inl i) : Matrix (Fin n) σ (ZMod 2)) +
            (Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) * Mᵀ) * Nᵀ)
          *ᵥ y) j := by
    intro y j
    rw [inrVec, matEinvT_mulVec_join, ← joinVec_parts (ind (L j)), joinVec_dot]
    simp only [zero_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
      of_mulVec_apply, add_dotProduct]
    rw [dotProduct_comm (Nᵀ *ᵥ y), dotProduct_comm (Mᵀ *ᵥ (Nᵀ *ᵥ y)), dotProduct_comm y]
    ring
  have key_iff : (∀ y ∈ K.SZ, ∀ j,
        (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
          pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
      ∀ y ∈ K.SZ, ∀ j, (matEinvT M N *ᵥ (inrVec y : BVec (σ ⊕ κ))) ⬝ᵥ ind (L j) = 0 := by
    simp only [hcomm_iff]
  have hB : (∀ y ∈ K.SZ, ∀ j,
        (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ) * pauliX (ind (L j)) =
          pauliX (ind (L j)) * (opW M N * pauliZ (inrVec y : BVec (σ ⊕ κ)) * (opW M N)ᴴ)) ↔
      ∀ y ∈ K.SZ,
        ((Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) +
          ((Matrix.of fun j i => ind (L j) (Sum.inl i) : Matrix (Fin n) σ (ZMod 2)) +
            (Matrix.of fun j q => ind (L j) (Sum.inr q) : Matrix (Fin n) κ (ZMod 2)) * Mᵀ) * Nᵀ)
          *ᵥ y = 0 := by
    rw [key_iff]
    constructor
    · intro h y hy
      funext j
      rw [← hmat]
      exact h y hy j
    · intro h y hy j
      rw [hmat, h y hy]
      rfl
  refine ⟨?_, hB, ?_⟩
  · intro hc
    have hdot := key_iff.mp hc
    have hker : ∀ j, kernelPart ((matEinvT M N)ᵀ *ᵥ ind (L j)) ∈ K.SX := by
      intro j
      rw [hK0, mem_perp]
      intro y hy
      rw [← inrVec_dot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact hdot y hy j
    have hlog : ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (U *ᵥ ψ) χ := by
      intro ψ hψ χ hχ
      have hginv : ∀ j x, (fun x => χ (kernelPart ((matEinvT M N)ᵀ *ᵥ x))) (x + ind (L j)) =
          (fun x => χ (kernelPart ((matEinvT M N)ᵀ *ᵥ x))) x := by
        intro j x
        simp only [Matrix.mulVec_add]
        exact code_inv hχ (hker j) _
      have hfac : ∀ ψ' : Vec σ, opW M N *ᵥ tensorVec ψ' χ =
          fun x => (fun x => χ (kernelPart ((matEinvT M N)ᵀ *ᵥ x))) x *
            (opW M N *ᵥ tensorVec ψ' plusState) x := by
        intro ψ'
        funext x
        rw [opW_mulVec, opW_mulVec]
        simp only [tensorVec, plusState, mul_one]
        rw [mul_comm]
        rfl
      rw [hfac ψ, hfac (U *ᵥ ψ), prod_sqrtX_mul_fun L _ hginv (opW M N *ᵥ tensorVec ψ plusState),
        hplus ψ hψ]
    refine ⟨?_, hlog⟩
    intro Φ hΦ
    obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hΦ
    rw [Matrix.mulVecLin_apply]
    have hdec := decomp S K hK0 hφ
    rw [hdec, hlog _ (seed_mem S K hφ) _ (indK_mem K hK0)]
    exact Submodule.mem_map_of_mem (tensor_mem S K (hU _ (seed_mem S K hφ)) (indK_mem K hK0))
  · intro hN
    subst hN
    rw [hB]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, add_zero]
