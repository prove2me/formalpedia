-- Prove2me | solution 1 for DepthOneCSS.eq_11_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:19:24.035259+00:00
-- url     : https://prove2.me/submissions/64950bbf-b208-43a2-a26e-f76290bb8689

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_45ef887e

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma bvec_neg (v : BVec ι) : -v = v := by
  funext i; simp [ZMod.neg_eq_self_mod_two]

lemma bvec_sub (u v : BVec ι) : u - v = u + v := by
  rw [sub_eq_add_neg, bvec_neg]

lemma bvec_add_self (v : BVec ι) : v + v = 0 := by
  funext i; simp [CharTwo.add_self_eq_zero]

lemma bvec_add_add_cancel (x v : BVec ι) : x + v + v = x := by
  rw [add_assoc, bvec_add_self, add_zero]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma perp_perp (Y : Submodule (ZMod 2) (BVec ι)) : perp (perp Y) = Y := by
  unfold perp
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · constructor
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
  · intro m n h
    simp only [dotProductBilin_apply_apply] at h ⊢
    rw [dotProduct_comm]; exact h

lemma exists_of_not_mem (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) (hv : v ∉ Y) :
    ∃ w ∈ perp Y, w ⬝ᵥ v = 1 := by
  rw [← perp_perp Y, mem_perp] at hv
  push_neg at hv
  obtain ⟨w, hw, hne⟩ := hv
  refine ⟨w, hw, ?_⟩
  rcases zmod2_cases (w ⬝ᵥ v) with h | h
  · exact absurd h hne
  · exact h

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

lemma code_supp {C : CSSCode ι} {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : ψ x ≠ 0) : x ∈ perp C.SZ := by
  intro h hh
  have := congrFun (((mem_codeSpace C ψ).mp hψ).2 h hh) x
  rw [pauliZ_mulVec] at this
  simp only at this
  show h ⬝ᵥ x = 0
  by_contra hne
  rw [neg_one_pow_val, if_neg hne] at this
  apply hx
  have h2 : (2 : ℂ) * ψ x = 0 := by linear_combination -this
  simpa using h2


section Coupled

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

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

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma mem_coupledSX (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = matE M N *ᵥ joinVec g b := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma mem_coupledSZ (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = matEinvT M N *ᵥ joinVec z y := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma memQX0 (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M 0).SX ↔ ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = joinVec (g + M *ᵥ b) b := by
  rw [mem_coupledSX]
  simp only [matE_mulVec_join, Matrix.zero_mulVec, zero_add]

lemma memQZ0 (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M 0).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = joinVec z (Mᵀ *ᵥ z + y) := by
  rw [mem_coupledSZ]
  simp only [matEinvT_mulVec_join, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]

lemma transpose_dot (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (u : BVec κ) :
    (Mᵀ *ᵥ z) ⬝ᵥ u = z ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]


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

lemma F_mul_ET (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matEinvT M N * (matE M N)ᵀ = 1 := by
  have := congrArg Matrix.transpose (E_mul_FT M N)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

lemma ET_mul_F (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matE M N)ᵀ * matEinvT M N = 1 := mul_eq_one_comm.mp (F_mul_ET M N)

lemma mem_map_iff (Y : Submodule (ZMod 2) (BVec ι)) (A Ainv : Matrix ι ι (ZMod 2))
    (h1 : Ainv * A = 1) (h2 : A * Ainv = 1) (v : BVec ι) :
    v ∈ Y.map A.mulVecLin ↔ Ainv *ᵥ v ∈ Y := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; exact hx
  · intro h
    exact ⟨_, h, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩

lemma mulVec_dot (A : Matrix ι ι (ZMod 2)) (u v : BVec ι) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma mem_perp_map_iff (Y : Submodule (ZMod 2) (BVec ι)) (A : Matrix ι ι (ZMod 2)) (v : BVec ι) :
    v ∈ perp (Y.map A.mulVecLin) ↔ Aᵀ *ᵥ v ∈ perp Y := by
  rw [mem_perp, mem_perp]
  constructor
  · intro h y hy
    rw [← mulVec_dot]
    exact h _ (Submodule.mem_map_of_mem hy)
  · intro h w hw
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    rw [Matrix.mulVecLin_apply, mulVec_dot]
    exact h y hy

lemma memQSX_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ (matEinvT M N)ᵀ *ᵥ v ∈ (S.prod K).SX :=
  mem_map_iff _ _ _ (FT_mul_E M N) (E_mul_FT M N) v

lemma memQSZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SZ ↔ (matE M N)ᵀ *ᵥ v ∈ (S.prod K).SZ :=
  mem_map_iff _ _ _ (ET_mul_F M N) (F_mul_ET M N) v

lemma perpQSZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (coupledCode S K M N).SZ ↔ (matEinvT M N)ᵀ *ᵥ v ∈ perp (S.prod K).SZ :=
  mem_perp_map_iff _ _ v

lemma perpQSX_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (coupledCode S K M N).SX ↔ (matE M N)ᵀ *ᵥ v ∈ perp (S.prod K).SX :=
  mem_perp_map_iff _ _ v

lemma prod_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid) :
    (S.prod K).IsValid := by
  intro x hx
  rw [mem_perp]
  intro y hy
  have hx' := (mem_prodSub _ _ x).mp hx
  have hy' := (mem_prodSub _ _ y).mp hy
  have e1 : (fun i => y (Sum.inl i)) ⬝ᵥ (fun i => x (Sum.inl i)) = 0 := hS hx'.1 _ hy'.1
  have e2 : (fun q => y (Sum.inr q)) ⬝ᵥ (fun q => x (Sum.inr q)) = 0 := hK hx'.2 _ hy'.2
  rw [← joinVec_parts x, ← joinVec_parts y, joinVec_dot, e1, e2, add_zero]

lemma Q_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : (coupledCode S K M N).IsValid := by
  intro v hv
  rw [perpQSZ_iff]
  exact prod_valid S K hS hK ((memQSX_iff S K M N v).mp hv)

lemma LX_coupled (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K M N).LX = (fun v => matE M N *ᵥ v) '' (S.prod K).LX := by
  ext v
  simp only [CSSCode.LX, Set.mem_setOf_eq, Set.mem_image]
  rw [perpQSZ_iff, memQSX_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, h2⟩, by rw [Matrix.mulVec_mulVec, E_mul_FT, Matrix.one_mulVec]⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    rw [Matrix.mulVec_mulVec, FT_mul_E, Matrix.one_mulVec]
    exact ⟨h1, h2⟩

lemma LZ_coupled (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K M N).LZ = (fun v => matEinvT M N *ᵥ v) '' (S.prod K).LZ := by
  ext v
  simp only [CSSCode.LZ, Set.mem_setOf_eq, Set.mem_image]
  rw [perpQSX_iff, memQSZ_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, h2⟩, by rw [Matrix.mulVec_mulVec, F_mul_ET, Matrix.one_mulVec]⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    rw [Matrix.mulVec_mulVec, ET_mul_F, Matrix.one_mulVec]
    exact ⟨h1, h2⟩

lemma finrank_bvec : Module.finrank (ZMod 2) (BVec ι) = Fintype.card ι :=
  Module.finrank_fintype_fun_eq_card (ZMod 2)

lemma dot_nondeg :
    (dotProductBilin (ZMod 2) (ZMod 2) : LinearMap.BilinForm (ZMod 2) (BVec ι)).Nondegenerate := by
  constructor
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this

lemma finrank_perp (Y : Submodule (ZMod 2) (BVec ι)) :
    Module.finrank (ZMod 2) (perp Y) = Fintype.card ι - Module.finrank (ZMod 2) Y := by
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondeg, finrank_bvec]

lemma finrank_map_inj (Y : Submodule (ZMod 2) (BVec ι)) (A Ainv : Matrix ι ι (ZMod 2))
    (h : Ainv * A = 1) :
    Module.finrank (ZMod 2) (Y.map A.mulVecLin) = Module.finrank (ZMod 2) Y := by
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have := congrArg (fun w => Ainv *ᵥ w) hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at this
    exact this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj Y)).symm

def prodSubEquiv (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ)) :
    prodSub A B ≃ₗ[ZMod 2] (A × B) where
  toFun x := (⟨fun i => x.1 (Sum.inl i), ((mem_prodSub A B x.1).mp x.2).1⟩,
              ⟨fun q => x.1 (Sum.inr q), ((mem_prodSub A B x.1).mp x.2).2⟩)
  invFun p := ⟨joinVec p.1.1 p.2.1, (mem_prodSub_join A B _ _).mpr ⟨p.1.2, p.2.2⟩⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    apply Subtype.ext
    funext j
    cases j <;> rfl
  right_inv p := rfl

lemma finrank_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ)) :
    Module.finrank (ZMod 2) (prodSub A B) =
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B := by
  rw [LinearEquiv.finrank_eq (prodSubEquiv A B), Module.finrank_prod]

lemma numLogical_coupled (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K M N).numLogical = S.numLogical + K.numLogical := by
  unfold CSSCode.numLogical
  rw [finrank_perp, finrank_perp, finrank_perp]
  have e1 : Module.finrank (ZMod 2) (coupledCode S K M N).SX =
      Module.finrank (ZMod 2) S.SX + Module.finrank (ZMod 2) K.SX := by
    rw [show (coupledCode S K M N).SX = (prodSub S.SX K.SX).map (matE M N).mulVecLin from rfl,
      finrank_map_inj _ _ _ (FT_mul_E M N), finrank_prodSub]
  have e2 : Module.finrank (ZMod 2) (coupledCode S K M N).SZ =
      Module.finrank (ZMod 2) S.SZ + Module.finrank (ZMod 2) K.SZ := by
    rw [show (coupledCode S K M N).SZ = (prodSub S.SZ K.SZ).map (matEinvT M N).mulVecLin from rfl,
      finrank_map_inj _ _ _ (ET_mul_F M N), finrank_prodSub]
  rw [e1, e2, Fintype.card_sum]
  have hS1 : Module.finrank (ZMod 2) S.SZ ≤ Fintype.card σ := by
    rw [← finrank_bvec]; exact Submodule.finrank_le _
  have hS2 : Module.finrank (ZMod 2) S.SX ≤ Fintype.card σ - Module.finrank (ZMod 2) S.SZ := by
    rw [← finrank_perp]; exact Submodule.finrank_mono hS
  have hK1 : Module.finrank (ZMod 2) K.SZ ≤ Fintype.card κ := by
    rw [← finrank_bvec]; exact Submodule.finrank_le _
  have hK2 : Module.finrank (ZMod 2) K.SX ≤ Fintype.card κ - Module.finrank (ZMod 2) K.SZ := by
    rw [← finrank_perp]; exact Submodule.finrank_mono hK
  omega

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

lemma permOp_conjTranspose (e : BVec ι ≃ BVec ι) : (permOp e)ᴴ = permOp e.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  have : (y = e x) ↔ (x = e.symm y) := by rw [Equiv.eq_symm_apply]; exact eq_comm
  by_cases h : x = e.symm y
  · rw [if_pos (this.mpr h), if_pos h, star_one]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h, star_zero]

lemma permOp_id : (permOp (id : BVec ι → BVec ι)) = 1 := by
  ext x y; simp [permOp, Matrix.one_apply]

lemma permOp_unitary (e : BVec ι ≃ BVec ι) :
    (permOp e)ᴴ * permOp e = 1 ∧ permOp e * (permOp e)ᴴ = 1 := by
  rw [permOp_conjTranspose, permOp_mul', permOp_mul', Equiv.symm_comp_self, Equiv.self_comp_symm,
    permOp_id]
  exact ⟨rfl, rfl⟩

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

lemma conj_pauliX (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    opW M N * pauliX v * (opW M N)ᴴ = pauliX (matE M N *ᵥ v) := by
  rw [opW_eq, conj_perm]
  ext x y
  simp only [Matrix.of_apply, pauliX]
  have : (eW M N).symm x = (eW M N).symm y + v ↔ x = y + matE M N *ᵥ v := by
    show (matEinvT M N)ᵀ *ᵥ x = (matEinvT M N)ᵀ *ᵥ y + v ↔ _
    constructor
    · intro h
      have := congrArg (fun w => matE M N *ᵥ w) h
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, E_mul_FT, Matrix.one_mulVec] at this
      exact this
    · intro h
      rw [h, Matrix.mulVec_add, Matrix.mulVec_mulVec, FT_mul_E, Matrix.one_mulVec]
  by_cases h : x = y + matE M N *ᵥ v
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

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

lemma codeSpace_coupled (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) : codeSpace (coupledCode S K M N) = coupledSpace S K M N := by
  have hU := permOp_unitary (eW M N)
  rw [← opW_eq] at hU
  obtain ⟨hWW, hWW'⟩ := hU
  ext ψ
  rw [coupledSpace, Submodule.mem_map]
  constructor
  · intro hψ
    refine ⟨(opW M N)ᴴ *ᵥ ψ, ?_, ?_⟩
    · rw [mem_codeSpace] at hψ ⊢
      constructor
      · intro g hg
        have hmem : matE M N *ᵥ g ∈ (coupledCode S K M N).SX :=
          Submodule.mem_map_of_mem (f := (matE M N).mulVecLin) hg
        have h1 := hψ.1 _ hmem
        rw [← conj_pauliX] at h1
        calc pauliX g *ᵥ ((opW M N)ᴴ *ᵥ ψ)
            = ((opW M N)ᴴ * opW M N) *ᵥ (pauliX g *ᵥ ((opW M N)ᴴ *ᵥ ψ)) := by
              rw [hWW, Matrix.one_mulVec]
          _ = (opW M N)ᴴ *ᵥ ((opW M N * pauliX g * (opW M N)ᴴ) *ᵥ ψ) := by
              simp only [← Matrix.mulVec_mulVec]
          _ = (opW M N)ᴴ *ᵥ ψ := by rw [h1]
      · intro h hh
        have hmem : matEinvT M N *ᵥ h ∈ (coupledCode S K M N).SZ :=
          Submodule.mem_map_of_mem (f := (matEinvT M N).mulVecLin) hh
        have h1 := hψ.2 _ hmem
        rw [← conj_pauliZ] at h1
        calc pauliZ h *ᵥ ((opW M N)ᴴ *ᵥ ψ)
            = ((opW M N)ᴴ * opW M N) *ᵥ (pauliZ h *ᵥ ((opW M N)ᴴ *ᵥ ψ)) := by
              rw [hWW, Matrix.one_mulVec]
          _ = (opW M N)ᴴ *ᵥ ((opW M N * pauliZ h * (opW M N)ᴴ) *ᵥ ψ) := by
              simp only [← Matrix.mulVec_mulVec]
          _ = (opW M N)ᴴ *ᵥ ψ := by rw [h1]
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hWW', Matrix.one_mulVec]
  · rintro ⟨φ, hφ, rfl⟩
    rw [Matrix.mulVecLin_apply]
    rw [mem_codeSpace] at hφ ⊢
    constructor
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hg'
      rw [Matrix.mulVecLin_apply, ← conj_pauliX, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (opW M N * pauliX g), hWW, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hφ.1 g hg]
    · intro h' hh'
      obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hh'
      rw [Matrix.mulVecLin_apply, ← conj_pauliZ, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (opW M N * pauliZ h), hWW, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hφ.2 h hh]

end Coupled

lemma pauliSupp_zero_right (a : BVec ι) : pauliSupp a 0 = supp a := by
  ext i; simp [pauliSupp, supp]

lemma pauliSupp_zero_left (b : BVec ι) : pauliSupp 0 b = supp b := by
  ext i; simp [pauliSupp, supp]

lemma partsMet_mono {β : Type*} [DecidableEq β] (B : ι → β) {s t : Finset ι} (h : s ⊆ t) :
    CSSCode.partsMet B s ≤ CSSCode.partsMet B t :=
  Finset.card_le_card (Finset.image_subset_image h)

lemma supp_sub_left (a b : BVec ι) : supp a ⊆ pauliSupp a b := by
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inl hi

lemma supp_sub_right (a b : BVec ι) : supp b ⊆ pauliSupp a b := by
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inr hi

lemma partDist_eq (C : CSSCode ι) {β : Type*} [DecidableEq β] (B : ι → β) :
    C.partDist B = min (⨅ v ∈ C.LX, (CSSCode.partsMet B (supp v) : ℕ∞))
      (⨅ v ∈ C.LZ, (CSSCode.partsMet B (supp v) : ℕ∞)) := by
  apply le_antisymm
  · apply le_min
    · apply le_iInf₂
      intro v hv
      have hnt : C.IsNontrivialLogical v 0 := ⟨hv.1, (perp C.SX).zero_mem, fun h => hv.2 h.1⟩
      calc C.partDist B ≤ (CSSCode.partsMet B (pauliSupp v 0) : ℕ∞) :=
            iInf₂_le (v, (0 : BVec ι)) hnt
        _ = _ := by rw [pauliSupp_zero_right]
    · apply le_iInf₂
      intro v hv
      have hnt : C.IsNontrivialLogical 0 v := ⟨(perp C.SZ).zero_mem, hv.1, fun h => hv.2 h.2⟩
      calc C.partDist B ≤ (CSSCode.partsMet B (pauliSupp 0 v) : ℕ∞) :=
            iInf₂_le ((0 : BVec ι), v) hnt
        _ = _ := by rw [pauliSupp_zero_left]
  · unfold CSSCode.partDist
    apply le_iInf₂
    rintro ⟨a, b⟩ ⟨ha, hb, hnt⟩
    by_cases haX : a ∈ C.SX
    · have hbL : b ∈ C.LZ := ⟨hb, fun h => hnt ⟨haX, h⟩⟩
      calc _ ≤ ⨅ v ∈ C.LZ, (CSSCode.partsMet B (supp v) : ℕ∞) := min_le_right _ _
        _ ≤ (CSSCode.partsMet B (supp b) : ℕ∞) := iInf₂_le b hbL
        _ ≤ _ := by exact_mod_cast partsMet_mono B (supp_sub_right a b)
    · have haL : a ∈ C.LX := ⟨ha, haX⟩
      calc _ ≤ ⨅ v ∈ C.LX, (CSSCode.partsMet B (supp v) : ℕ∞) := min_le_left _ _
        _ ≤ (CSSCode.partsMet B (supp a) : ℕ∞) := iInf₂_le a haL
        _ ≤ _ := by exact_mod_cast partsMet_mono B (supp_sub_left a b)

lemma mixedDist_eq (C : CSSCode ι) : C.mixedDist = C.dist := by
  unfold CSSCode.mixedDist CSSCode.dist CSSCode.dX CSSCode.dZ
  rw [partDist_eq]
  simp only [CSSCode.partsMet, Finset.image_id]
  rfl

end P2M_45ef887e

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K M N).IsValid ∧
    codeSpace (coupledCode S K M N) = coupledSpace S K M N ∧
    (coupledCode S K M N).numLogical = S.numLogical + K.numLogical ∧
    (coupledCode S K M N).LX = (fun v => matE M N *ᵥ v) '' (S.prod K).LX ∧
    (coupledCode S K M N).LZ = (fun v => matEinvT M N *ᵥ v) '' (S.prod K).LZ ∧
    (coupledCode S K M N).dX = ⨅ v ∈ (S.prod K).LX, (wt (matE M N *ᵥ v) : ℕ∞) ∧
    (coupledCode S K M N).dZ = ⨅ v ∈ (S.prod K).LZ, (wt (matEinvT M N *ᵥ v) : ℕ∞) ∧
    (coupledCode S K M N).mixedDist = (coupledCode S K M N).dist ∧
    (∀ (β : Type) [DecidableEq β] (B : σ ⊕ κ → β),
      (coupledCode S K M N).partDist B =
        min (⨅ v ∈ (S.prod K).LX, (CSSCode.partsMet B (supp (matE M N *ᵥ v)) : ℕ∞))
          (⨅ v ∈ (S.prod K).LZ, (CSSCode.partsMet B (supp (matEinvT M N *ᵥ v)) : ℕ∞))) ∧
    (∀ v : BVec (σ ⊕ κ), opW M N * pauliX v * (opW M N)ᴴ = pauliX (matE M N *ᵥ v)) ∧
    (∀ v : BVec (σ ⊕ κ), opW M N * pauliZ v * (opW M N)ᴴ = pauliZ (matEinvT M N *ᵥ v)) ∧
    (matEinvT M N)ᵀ * matE M N = 1 ∧
    (∀ (a : BVec σ) (u : BVec κ),
      matE M N *ᵥ joinVec a u = joinVec (a + M *ᵥ (N *ᵥ a + u)) (N *ᵥ a + u)) ∧
    (∀ (z : BVec σ) (y : BVec κ),
      matEinvT M N *ᵥ joinVec z y = joinVec (z + Nᵀ *ᵥ y) (Mᵀ *ᵥ (z + Nᵀ *ᵥ y) + y)) ∧
    (∀ v : BVec (σ ⊕ κ), v ∈ (coupledCode S K M 0).SX ↔
      ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = joinVec (g + M *ᵥ b) b) ∧
    (∀ v : BVec (σ ⊕ κ), v ∈ (coupledCode S K M 0).SZ ↔
      ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = joinVec z (Mᵀ *ᵥ z + y)) := by
  refine ⟨P2M_45ef887e.Q_valid S K hS hK M N, P2M_45ef887e.codeSpace_coupled S K M N,
    P2M_45ef887e.numLogical_coupled S K hS hK M N, P2M_45ef887e.LX_coupled S K M N,
    P2M_45ef887e.LZ_coupled S K M N, ?_, ?_, P2M_45ef887e.mixedDist_eq _, ?_,
    P2M_45ef887e.conj_pauliX M N, P2M_45ef887e.conj_pauliZ M N, P2M_45ef887e.FT_mul_E M N,
    P2M_45ef887e.matE_mulVec_join M N, P2M_45ef887e.matEinvT_mulVec_join M N,
    P2M_45ef887e.memQX0 S K M, P2M_45ef887e.memQZ0 S K M⟩
  · rw [CSSCode.dX, P2M_45ef887e.LX_coupled, iInf_image]
  · rw [CSSCode.dZ, P2M_45ef887e.LZ_coupled, iInf_image]
  · intro β _ B
    rw [P2M_45ef887e.partDist_eq, P2M_45ef887e.LX_coupled, P2M_45ef887e.LZ_coupled, iInf_image,
      iInf_image]
