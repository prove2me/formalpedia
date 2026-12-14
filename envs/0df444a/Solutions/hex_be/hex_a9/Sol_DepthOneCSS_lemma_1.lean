-- Prove2me | solution 1 for DepthOneCSS.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:47:35.727968+00:00
-- url     : https://prove2.me/submissions/1bda2db6-68e9-4131-8705-9aa37074efdf

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_bea928ca

/-- The normalization `2^{-n/2}` of `H^{⊗n}`. -/
noncomputable abbrev hnorm (α : Type*) [Fintype α] : ℂ :=
  (((Real.sqrt 2)⁻¹ ^ Fintype.card α : ℝ) : ℂ)

lemma hnorm_sq_two (α : Type*) [Fintype α] : hnorm α * hnorm α * 2 ^ Fintype.card α = 1 := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = (1 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h : ((Real.sqrt 2)⁻¹ ^ Fintype.card α) * ((Real.sqrt 2)⁻¹ ^ Fintype.card α) *
      2 ^ Fintype.card α = (1 : ℝ) := by
    rw [← mul_pow, ← mul_pow, hr, one_pow]
  show (((Real.sqrt 2)⁻¹ ^ Fintype.card α : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ ^ Fintype.card α : ℝ) : ℂ) *
      2 ^ Fintype.card α = 1
  exact_mod_cast h

lemma hnorm_sum (σ κ : Type*) [Fintype σ] [Fintype κ] :
    hnorm (σ ⊕ κ) = hnorm σ * hnorm κ := by
  simp only [hnorm, Fintype.card_sum, pow_add, Complex.ofReal_mul]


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

/-- The scalar `1/√2`. -/
noncomputable abbrev rr : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma sqrtX_mulVec (L : Finset ι) (g : Vec ι) (x : BVec ι) :
    (sqrtXParity L *ᵥ g) x = rr * (g x - I * g (x + ind L)) := by
  unfold sqrtXParity
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    pauliX_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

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


/-- The unnormalized Walsh-Hadamard transform. -/
noncomputable def hsum (f : Vec ι) (z : BVec ι) : ℂ := ∑ y, (-1 : ℂ) ^ (z ⬝ᵥ y).val * f y

lemma had_apply (f : Vec ι) (z : BVec ι) :
    (hadamardAll *ᵥ f) z = hnorm ι * hsum f z := by
  simp only [hnorm, hadamardAll, mulVec, dotProduct, Matrix.of_apply, hsum, Finset.mul_sum,
    mul_assoc]

lemma diag_apply (φ : BVec ι → ℝ) (v : Vec ι) (z : BVec ι) :
    (diagPhase φ *ᵥ v) z = Complex.exp ((φ z : ℂ) * I) * v z := by
  simp only [diagPhase, Matrix.mulVec_diagonal]

lemma xDiag_apply (φ : BVec ι → ℝ) (v : Vec ι) (x : BVec ι) :
    (xDiagPhase φ *ᵥ v) x =
      hnorm ι * hsum (fun z => Complex.exp ((φ z : ℂ) * I) * (hnorm ι * hsum v z)) x := by
  unfold xDiagPhase
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, had_apply]
  have : diagPhase φ *ᵥ (hadamardAll *ᵥ v) =
      fun z => Complex.exp ((φ z : ℂ) * I) * (hnorm ι * hsum v z) := by
    funext z; rw [diag_apply, had_apply]
  rw [this]

lemma hsum_smul (a : ℂ) (F : Vec ι) (y : BVec ι) :
    hsum (fun s => a * F s) y = a * hsum F y := by
  simp only [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma char_sum (w : BVec ι) :
    ∑ u : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ u).val = if w = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [ZMod.card]
  · rw [if_neg hw]
    obtain ⟨q, hq⟩ : ∃ q, w q ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (funext h)
    have hq1 : w q = 1 := by
      rcases zmod2_cases (w q) with h | h
      · exact absurd h hq
      · exact h
    have h1 : ∑ u : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ u).val =
        ∑ u : BVec ι, -((-1 : ℂ) ^ (w ⬝ᵥ u).val) := by
      apply Fintype.sum_equiv (Equiv.addRight (Pi.single q (1 : ZMod 2)))
      intro u
      simp only [Equiv.coe_addRight]
      rw [dotProduct_add, neg_one_pow_val_add, dotProduct_single, mul_one, hq1]
      simp [ZMod.val_one]
    rw [Finset.sum_neg_distrib] at h1
    have h2 : (2 : ℂ) * ∑ u : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ u).val = 0 := by
      linear_combination h1
    simpa using h2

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

lemma opW_mulVec (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (φ : Vec (σ ⊕ κ))
    (x : BVec (σ ⊕ κ)) : (opW M N *ᵥ φ) x = φ ((matEinvT M N)ᵀ *ᵥ x) := by
  rw [opW_eq, permOp_equiv_mulVec]; rfl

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

lemma allPlus_stab : (allPlus κ).IsStabilizerState := by
  show (⊤ : Submodule (ZMod 2) (BVec κ)) = perp ⊥
  ext v
  simp only [Submodule.mem_top, true_iff]
  rw [mem_perp]
  intro y hy
  rw [Submodule.mem_bot] at hy
  rw [hy, zero_dotProduct]

lemma plus_ind_eq :
    (open Classical in fun u => if u ∈ (allPlus κ).SX then (1 : ℂ) else 0) = plusState := by
  funext u
  simp [allPlus, plusState]

lemma plus_mem : (plusState : Vec κ) ∈ codeSpace (allPlus κ) := by
  rw [← plus_ind_eq]
  exact indK_mem (allPlus κ) allPlus_stab


lemma mem_setF (M : Matrix σ κ (ZMod 2)) (i : σ) (z : σ ⊕ κ) :
    z ∈ setF M i ↔ z = Sum.inl i ∨ ∃ q, M i q = 1 ∧ z = Sum.inr q := by
  simp only [setF, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.inr_apply]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

lemma parities_apply (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) (i : σ) :
    parities M x i = ∑ y ∈ setF M i, x y := by
  have hnotmem : Sum.inl i ∉
      (univ.filter (fun q => M i q = 1)).map Function.Embedding.inr := by
    simp
  rw [setF, Finset.sum_insert hnotmem, Finset.sum_map]
  simp only [parities, seedPart, kernelPart, Pi.add_apply, Matrix.mulVec, dotProduct,
    Function.Embedding.inr_apply]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  rcases zmod2_cases (M i q) with h | h <;> simp [h]

lemma parities_add (M : Matrix σ κ (ZMod 2)) (x y : BVec (σ ⊕ κ)) :
    parities M (x + y) = parities M x + parities M y := by
  have h1 : seedPart (x + y) = seedPart x + seedPart y := rfl
  have h2 : kernelPart (x + y) = kernelPart x + kernelPart y := rfl
  unfold parities
  rw [h1, h2, Matrix.mulVec_add]
  abel

lemma parities_ind_image (M : Matrix σ κ (ZMod 2)) (L : Finset σ) (c : σ → σ ⊕ κ)
    (hc : ∀ i ∈ L, c i ∈ privateQubits M i) : parities M (ind (L.image c)) = ind L := by
  funext i
  rw [parities_apply]
  have key : ∀ y ∈ setF M i, ind (L.image c) y = if y = c i then ind L i else 0 := by
    intro y hy
    by_cases hyL : y ∈ L.image c
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyL
      have hpj := hc j hj
      simp only [privateQubits, Finset.mem_filter] at hpj
      have hij : i = j := by
        by_contra hne
        exact hpj.2 i hne hy
      subst hij
      simp [ind, hyL, hj]
    · have h1 : ind (L.image c) y = 0 := by simp [ind, hyL]
      rw [h1]
      by_cases hyc : y = c i
      · by_cases hi : i ∈ L
        · exact absurd (Finset.mem_image.mpr ⟨i, hi, hyc.symm⟩) hyL
        · simp [ind, hi]
      · simp [hyc]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  by_cases hi : i ∈ L
  · have hmem : c i ∈ setF M i := by
      have := hc i hi
      simp only [privateQubits, Finset.mem_filter] at this
      exact this.1
    simp [hmem]
  · simp [ind, hi]

lemma seedPart_FT (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (x : BVec (σ ⊕ κ)) :
    (fun i => ((matEinvT M N)ᵀ *ᵥ x) (Sum.inl i)) = parities M x := by
  unfold matEinvT
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  funext i
  simp only [Sum.elim_inl, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.one_mulVec,
    Pi.add_apply, parities, seedPart, Function.comp_def]
  rfl

lemma W_plus (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (ψ : Vec σ) :
    opW M N *ᵥ tensorVec ψ plusState = fun x => ψ (parities M x) := by
  funext x
  rw [opW_mulVec]
  simp only [tensorVec, plusState, mul_one]
  exact congrArg ψ (seedPart_FT M N x)

lemma preserves_gen (S : CSSCode σ) (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    (P : Op (σ ⊕ κ)) (U : Op σ) (hU : PreservesCode S U)
    (hb : ∀ ψ ∈ codeSpace S, P *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
      opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState) :
    ∀ ψ ∈ coupledSpace S (allPlus κ) M N, P *ᵥ ψ ∈ coupledSpace S (allPlus κ) M N := by
  intro Φ hΦ
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.mp hΦ
  rw [Matrix.mulVecLin_apply]
  have hdec := decomp S (allPlus κ) allPlus_stab hφ
  rw [plus_ind_eq] at hdec
  rw [hdec, hb _ (seed_mem S (allPlus κ) hφ)]
  exact Submodule.mem_map_of_mem (tensor_mem S (allPlus κ) (hU _ (seed_mem S _ hφ)) plus_mem)

lemma sqrtX_inter (M : Matrix σ κ (ZMod 2)) (L : Finset σ) (c : σ → σ ⊕ κ)
    (hc : ∀ i ∈ L, c i ∈ privateQubits M i) (g : Vec σ) :
    sqrtXParity (L.image c) *ᵥ (fun x => g (parities M x)) =
      fun x => (sqrtXParity L *ᵥ g) (parities M x) := by
  funext x
  simp only [sqrtX_mulVec, parities_add, parities_ind_image M L c hc]

lemma prod_inter (M : Matrix σ κ (ZMod 2)) {n : ℕ} (A' : Fin n → Op (σ ⊕ κ))
    (A : Fin n → Op σ)
    (h : ∀ j (g : Vec σ), A' j *ᵥ (fun x => g (parities M x)) =
      fun x => (A j *ᵥ g) (parities M x))
    (g : Vec σ) :
    (List.ofFn A').prod *ᵥ (fun x => g (parities M x)) =
      fun x => ((List.ofFn A).prod *ᵥ g) (parities M x) := by
  induction n generalizing g with
  | zero => funext x; simp
  | succ n ih =>
    rw [List.ofFn_succ (f := A'), List.ofFn_succ (f := A), List.prod_cons, List.prod_cons,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ih (fun j => A' j.succ) (fun j => A j.succ) (fun j g => h j.succ g), h 0]

lemma sum_join (G : BVec (σ ⊕ κ) → ℂ) :
    ∑ x, G x = ∑ s : BVec σ, ∑ u : BVec κ, G (joinVec s u) := by
  rw [← (Equiv.sumArrowEquivProdArrow σ κ (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma dot_join (z : BVec (σ ⊕ κ)) (s : BVec σ) (u : BVec κ) :
    z ⬝ᵥ joinVec s u = seedPart z ⬝ᵥ s + kernelPart z ⬝ᵥ u := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type, seedPart, kernelPart]

lemma hsum_par (M : Matrix σ κ (ZMod 2)) (f : Vec σ) (z : BVec (σ ⊕ κ)) :
    hsum (fun x => f (parities M x)) z =
      (if kernelPart z = Mᵀ *ᵥ seedPart z then (2 : ℂ) ^ Fintype.card κ else 0) *
        hsum f (seedPart z) := by
  have step : ∀ u : BVec κ,
      ∑ s : BVec σ, (-1 : ℂ) ^ (z ⬝ᵥ joinVec s u).val * f (parities M (joinVec s u)) =
        ∑ s : BVec σ, (-1 : ℂ) ^ ((kernelPart z - Mᵀ *ᵥ seedPart z) ⬝ᵥ u).val *
          ((-1 : ℂ) ^ (seedPart z ⬝ᵥ s).val * f s) := by
    intro u
    apply Fintype.sum_equiv (Equiv.addRight (M *ᵥ u))
    intro s
    simp only [Equiv.coe_addRight]
    have hp : parities M (joinVec s u) = s + M *ᵥ u := rfl
    have he : z ⬝ᵥ joinVec s u =
        (kernelPart z - Mᵀ *ᵥ seedPart z) ⬝ᵥ u + seedPart z ⬝ᵥ (s + M *ᵥ u) := by
      rw [dot_join, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        sub_dotProduct]
      ring
    rw [hp, he, neg_one_pow_val_add, mul_assoc]
  simp only [hsum]
  rw [sum_join, Finset.sum_comm]
  simp only [step]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, char_sum]
  simp only [sub_eq_zero]

lemma hsum_graph (M : Matrix σ κ (ZMod 2)) (g : Vec σ) (x : BVec (σ ⊕ κ)) :
    hsum (fun z => if kernelPart z = Mᵀ *ᵥ seedPart z then g (seedPart z) else 0) x =
      hsum g (parities M x) := by
  simp only [hsum]
  rw [sum_join]
  apply Finset.sum_congr rfl
  intro s _
  have hk : ∀ u : BVec κ, kernelPart (joinVec s u : BVec (σ ⊕ κ)) = u := fun u => rfl
  have hs : ∀ u : BVec κ, seedPart (joinVec s u : BVec (σ ⊕ κ)) = s := fun u => rfl
  simp only [hk, hs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hA : seedPart x ⬝ᵥ s + kernelPart x ⬝ᵥ (Mᵀ *ᵥ s) = parities M x ⬝ᵥ s := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [parities, add_dotProduct]
  rw [dot_join, hA]

lemma graph_c (M : Matrix σ κ (ZMod 2)) (c : σ → σ ⊕ κ) (hc : ∀ i, c i ∈ privateQubits M i)
    (z : BVec (σ ⊕ κ)) (hz : kernelPart z = Mᵀ *ᵥ seedPart z) :
    (fun i => z (c i)) = seedPart z := by
  funext i
  have hpi := hc i
  simp only [privateQubits, Finset.mem_filter] at hpi
  obtain ⟨hF, hpriv⟩ := hpi
  rcases (mem_setF M i (c i)).mp hF with h | ⟨q, hq, h⟩
  · rw [h]; rfl
  · rw [h]
    have hzq : z (Sum.inr q) = (Mᵀ *ᵥ seedPart z) q := congrFun hz q
    rw [hzq]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single i]
    · rw [hq, one_mul]
    · intro j _ hji
      have hnot := hpriv j hji
      rw [h] at hnot
      have hMj : M j q ≠ 1 := fun h1 => hnot ((mem_setF M j _).mpr (Or.inr ⟨q, h1, rfl⟩))
      have h0 : M j q = 0 := by
        rcases zmod2_cases (M j q) with h0 | h0
        · exact h0
        · exact absurd h0 hMj
      rw [h0, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

lemma xDiag_inter (M : Matrix σ κ (ZMod 2)) (φ : BVec σ → ℝ) (c : σ → σ ⊕ κ)
    (hc' : ∀ i, c i ∈ privateQubits M i) (f : Vec σ) :
    xDiagPhase (fun x => φ (fun i => x (c i))) *ᵥ (fun x => f (parities M x)) =
      fun x => (xDiagPhase φ *ᵥ f) (parities M x) := by
  funext x
  rw [xDiag_apply, xDiag_apply]
  have hfun : (fun z : BVec (σ ⊕ κ) => Complex.exp ((φ (fun i => z (c i)) : ℂ) * I) *
      (hnorm (σ ⊕ κ) * hsum (fun x => f (parities M x)) z)) =
      fun z => if kernelPart z = Mᵀ *ᵥ seedPart z then
        hnorm (σ ⊕ κ) * 2 ^ Fintype.card κ *
          (Complex.exp ((φ (seedPart z) : ℂ) * I) * hsum f (seedPart z)) else 0 := by
    funext z
    rw [hsum_par]
    split_ifs with hz
    · rw [graph_c M c hc' z hz]
      ring
    · ring
  have hR : (fun z : BVec σ => Complex.exp ((φ z : ℂ) * I) * (hnorm σ * hsum f z)) =
      fun z => hnorm σ * (Complex.exp ((φ z : ℂ) * I) * hsum f z) := by
    funext z; ring
  rw [hfun, hsum_graph M (fun s => hnorm (σ ⊕ κ) * 2 ^ Fintype.card κ *
      (Complex.exp ((φ s : ℂ) * I) * hsum f s)) x, hsum_smul, hR, hsum_smul]
  have hconst : hnorm (σ ⊕ κ) * (hnorm (σ ⊕ κ) * 2 ^ Fintype.card κ) =
      hnorm σ * hnorm σ := by
    rw [hnorm_sum]
    linear_combination (hnorm σ * hnorm σ) * hnorm_sq_two κ
  linear_combination
    (hsum (fun s => Complex.exp ((φ s : ℂ) * I) * hsum f s) (parities M x)) * hconst

end Coupled

end P2M_bea928ca

open P2M_bea928ca in
theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (hS : S.IsValid) (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ (φ : BVec σ → ℝ) (c : σ → σ ⊕ κ), PreservesCode S (xDiagPhase φ) →
      (∀ i, c i ∈ privateQubits M i) →
      (∀ ψ ∈ coupledSpace S (allPlus κ) M N,
        xDiagPhase (fun x => φ (fun i => x (c i))) *ᵥ ψ ∈ coupledSpace S (allPlus κ) M N) ∧
      ∀ ψ ∈ codeSpace S,
        xDiagPhase (fun x => φ (fun i => x (c i))) *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
          opW M N *ᵥ tensorVec (xDiagPhase φ *ᵥ ψ) plusState) ∧
    (∀ (n : ℕ) (L : Fin n → Finset σ) (c : Fin n → σ → σ ⊕ κ),
      PreservesCode S (List.ofFn fun j => sqrtXParity (L j)).prod →
      (∀ j, ∀ i ∈ L j, c j i ∈ privateQubits M i) →
      (∀ ψ ∈ coupledSpace S (allPlus κ) M N,
        (List.ofFn fun j => sqrtXParity ((L j).image (c j))).prod *ᵥ ψ ∈
          coupledSpace S (allPlus κ) M N) ∧
      ∀ ψ ∈ codeSpace S,
        (List.ofFn fun j => sqrtXParity ((L j).image (c j))).prod *ᵥ
            (opW M N *ᵥ tensorVec ψ plusState) =
          opW M N *ᵥ tensorVec ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ) plusState) := by
  refine ⟨fun φ c hU hc => ?_, fun n L c hU hc => ?_⟩
  · have hb : ∀ ψ ∈ codeSpace S,
        xDiagPhase (fun x => φ (fun i => x (c i))) *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
          opW M N *ᵥ tensorVec (xDiagPhase φ *ᵥ ψ) plusState := by
      intro ψ _
      rw [W_plus, W_plus]
      exact xDiag_inter M φ c hc ψ
    exact ⟨preserves_gen S M N _ _ hU hb, hb⟩
  · have hb : ∀ ψ ∈ codeSpace S,
        (List.ofFn fun j => sqrtXParity ((L j).image (c j))).prod *ᵥ
            (opW M N *ᵥ tensorVec ψ plusState) =
          opW M N *ᵥ tensorVec ((List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ) plusState := by
      intro ψ _
      rw [W_plus, W_plus]
      exact prod_inter M _ _ (fun j g => sqrtX_inter M (L j) (c j) (hc j) g) ψ
    exact ⟨preserves_gen S M N _ _ hU hb, hb⟩
