-- Prove2me | solution 1 for DepthOneCSS.converse
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:28:06.020979+00:00
-- url     : https://prove2.me/submissions/1f705343-fbde-45a1-ac45-ae954a758e9f

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Theorems.hex_c5.hex_2b.Thm_DepthOneCSS_lemma_2
import Theorems.hex_45.hex_ef.Thm_DepthOneCSS_eq_11_12

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Matrix Complex

open DepthOneCSS


namespace GR

lemma ne_zero_val (x : ZMod 2) : (if x ≠ 0 then 1 else 0) = x.val := by
  revert x; decide

lemma eq_one_val (x : ZMod 2) : (if x = 1 then 1 else 0) = x.val := by
  revert x; decide

lemma wt_eq_sum_val {ι : Type*} [Fintype ι] [DecidableEq ι] (v : BVec ι) :
    wt v = ∑ i, (v i).val := by
  unfold wt supp
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => ne_zero_val (v i)


section Coupled

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

lemma dot_mulVec_left (C : Matrix ι ι (ZMod 2)) (x v : BVec ι) :
    (C *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Cᵀ *ᵥ v) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

lemma mem_perp_map (C : Matrix ι ι (ZMod 2)) (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp (Y.map C.mulVecLin) ↔ Cᵀ *ᵥ v ∈ perp Y := by
  rw [mem_perp, mem_perp]
  constructor
  · intro h x hx
    have := h (C *ᵥ x) ⟨x, hx, rfl⟩
    rwa [dot_mulVec_left] at this
  · rintro h y ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, dot_mulVec_left]
    exact h x hx

lemma mem_map_iff (C D : Matrix ι ι (ZMod 2)) (hDC : D * C = 1) (hCD : C * D = 1)
    (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ Y.map C.mulVecLin ↔ D *ᵥ v ∈ Y := by
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Matrix.mulVec_mulVec, hDC, Matrix.one_mulVec]
  · intro h
    exact ⟨D *ᵥ v, h, by rw [Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec]⟩

lemma add_self_mat {m n : Type*} (X : Matrix m n (ZMod 2)) : X + X = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

/-- Relabelling preserves `L_X`, `L_Z` and weights. -/
lemma mem_reindex_map {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (Y : Submodule (ZMod 2) (BVec ι))
    (v : BVec ι') : v ∈ Y.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm) ↔ (fun j => v (e j)) ∈ Y := by
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    convert hu using 1
    funext j
    simp [LinearMap.funLeft_apply]
  · intro h
    refine ⟨_, h, ?_⟩
    funext k
    simp [LinearMap.funLeft_apply]

lemma mem_perp_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (Y : Submodule (ZMod 2) (BVec ι))
    (v : BVec ι') :
    v ∈ perp (Y.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm)) ↔ (fun j => v (e j)) ∈ perp Y := by
  rw [mem_perp, mem_perp]
  have key : ∀ u : BVec ι, (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm u) ⬝ᵥ v =
      u ⬝ᵥ (fun j => v (e j)) := by
    intro u
    simp only [dotProduct, LinearMap.funLeft_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
  constructor
  · intro h u hu
    rw [← key]
    exact h _ ⟨u, hu, rfl⟩
  · rintro h y ⟨u, hu, rfl⟩
    rw [key]
    exact h u hu

lemma wt_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (v : BVec ι') :
    wt (fun j => v (e j)) = wt v := by
  rw [wt_eq_sum_val, wt_eq_sum_val]
  exact e.sum_comp (fun k => (v k).val)

lemma LX_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι)
    (v : BVec ι') : v ∈ (C.reindex e).LX ↔ (fun j => v (e j)) ∈ C.LX := by
  show v ∈ perp (C.SZ.map _) ∧ v ∉ C.SX.map _ ↔ _
  rw [mem_perp_reindex, mem_reindex_map]
  rfl

lemma LZ_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι)
    (v : BVec ι') : v ∈ (C.reindex e).LZ ↔ (fun j => v (e j)) ∈ C.LZ := by
  show v ∈ perp (C.SX.map _) ∧ v ∉ C.SZ.map _ ↔ _
  rw [mem_perp_reindex, mem_reindex_map]
  rfl

lemma dX_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι) :
    (C.reindex e).dX = C.dX := by
  unfold CSSCode.dX
  apply le_antisymm
  · apply le_iInf₂
    intro u hu
    have hv : (fun k => u (e.symm k)) ∈ (C.reindex e).LX := by
      rw [LX_reindex]; simpa using hu
    calc _ ≤ (wt (fun k => u (e.symm k)) : ℕ∞) := iInf₂_le _ hv
      _ = wt u := by rw [← wt_comp_equiv e]; simp
  · apply le_iInf₂
    intro v hv
    calc _ ≤ (wt (fun j => v (e j)) : ℕ∞) := iInf₂_le _ ((LX_reindex e C v).mp hv)
      _ = wt v := by rw [wt_comp_equiv]

lemma dZ_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (C : CSSCode ι) :
    (C.reindex e).dZ = C.dZ := by
  unfold CSSCode.dZ
  apply le_antisymm
  · apply le_iInf₂
    intro u hu
    have hv : (fun k => u (e.symm k)) ∈ (C.reindex e).LZ := by
      rw [LZ_reindex]; simpa using hu
    calc _ ≤ (wt (fun k => u (e.symm k)) : ℕ∞) := iInf₂_le _ hv
      _ = wt u := by rw [← wt_comp_equiv e]; simp
  · apply le_iInf₂
    intro v hv
    calc _ ≤ (wt (fun j => v (e j)) : ℕ∞) := iInf₂_le _ ((LZ_reindex e C v).mp hv)
      _ = wt v := by rw [wt_comp_equiv]

end Coupled

section Untwisted

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma perp_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ perp (prodSub A B) ↔ a ∈ perp A ∧ u ∈ perp B := by
  constructor
  · intro h
    rw [mem_perp] at h
    constructor
    · rw [mem_perp]
      intro y hy
      have := h (joinVec y 0) ((mem_prodSub_join _ _ _ _).mpr ⟨hy, Submodule.zero_mem _⟩)
      rw [joinVec_dot] at this
      simpa using this
    · rw [mem_perp]
      intro y hy
      have := h (joinVec 0 y) ((mem_prodSub_join _ _ _ _).mpr ⟨Submodule.zero_mem _, hy⟩)
      rw [joinVec_dot] at this
      simpa using this
  · rintro ⟨ha, hu⟩
    rw [mem_perp]
    intro y hy
    rw [mem_prodSub] at hy
    rw [← joinVec_parts y, joinVec_dot, (mem_perp _ _).mp ha _ hy.1, (mem_perp _ _).mp hu _ hy.2,
      add_zero]

lemma matE0 (M : Matrix σ κ (ZMod 2)) : matE M 0 = Matrix.fromBlocks 1 M 0 1 := by
  unfold matE; simp

lemma matEinvT0 (M : Matrix σ κ (ZMod 2)) : matEinvT M 0 = Matrix.fromBlocks 1 0 Mᵀ 1 := by
  unfold matEinvT; simp

lemma matE0_T (M : Matrix σ κ (ZMod 2)) : (matE M 0)ᵀ = matEinvT M 0 := by
  rw [matE0, matEinvT0, Matrix.fromBlocks_transpose]; simp

lemma matEinvT0_T (M : Matrix σ κ (ZMod 2)) : (matEinvT M 0)ᵀ = matE M 0 := by
  rw [← matE0_T, Matrix.transpose_transpose]

lemma matE0_sq (M : Matrix σ κ (ZMod 2)) : matE M 0 * matE M 0 = 1 := by
  rw [matE0, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [add_self_mat]

lemma matEinvT0_sq (M : Matrix σ κ (ZMod 2)) : matEinvT M 0 * matEinvT M 0 = 1 := by
  rw [matEinvT0, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [add_self_mat]

lemma matE0_mulVec (M : Matrix σ κ (ZMod 2)) (a : BVec σ) (u : BVec κ) :
    matE M 0 *ᵥ joinVec a u = joinVec (a + M *ᵥ u) u := by
  rw [matE0]; unfold joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp

lemma matEinvT0_mulVec (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (y : BVec κ) :
    matEinvT M 0 *ᵥ joinVec z y = joinVec z (Mᵀ *ᵥ z + y) := by
  rw [matEinvT0]; unfold joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp

lemma LX_seed (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (a : BVec σ) :
    joinVec a (0 : BVec κ) ∈ (coupledCode S K M 0).LX ↔ a ∈ S.LX := by
  show joinVec a 0 ∈ perp ((prodSub S.SZ K.SZ).map (matEinvT M 0).mulVecLin) ∧
    joinVec a 0 ∉ (prodSub S.SX K.SX).map (matE M 0).mulVecLin ↔ _
  rw [mem_perp_map, matEinvT0_T, mem_map_iff (matE M 0) (matE M 0) (matE0_sq M) (matE0_sq M),
    matE0_mulVec, Matrix.mulVec_zero, add_zero, perp_prodSub_join, mem_prodSub_join]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, fun h => h2 ⟨h, Submodule.zero_mem _⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, Submodule.zero_mem _⟩, fun h => h2 h.1⟩

lemma LZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (w : BVec (σ ⊕ κ)) :
    w ∈ (coupledCode S K M 0).LZ ↔ matEinvT M 0 *ᵥ w ∈ perp (prodSub S.SX K.SX) ∧
      matEinvT M 0 *ᵥ w ∉ prodSub S.SZ K.SZ := by
  show w ∈ perp ((prodSub S.SX K.SX).map (matE M 0).mulVecLin) ∧
    w ∉ (prodSub S.SZ K.SZ).map (matEinvT M 0).mulVecLin ↔ _
  rw [mem_perp_map, matE0_T,
    mem_map_iff (matEinvT M 0) (matEinvT M 0) (matEinvT0_sq M) (matEinvT0_sq M)]

lemma inr_add_zImage (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (y : BVec κ) :
    (inrVec y + zImage M z : BVec (σ ⊕ κ)) = matEinvT M 0 *ᵥ joinVec z y := by
  rw [matEinvT0_mulVec]
  funext j
  cases j with
  | inl i => simp [inrVec, zImage, joinVec]
  | inr q => simp [inrVec, zImage, joinVec, add_comm]

lemma mem_LZ_of (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (hz : z ∈ S.LZ) (y : BVec κ) (hy : y ∈ K.SZ) :
    (inrVec y + zImage M z : BVec (σ ⊕ κ)) ∈ (coupledCode S K M 0).LZ := by
  have hperpK : perp K.SX = K.SZ := by
    have h : K.SX = perp K.SZ := hK0
    rw [h, perp_perp]
  rw [LZ_iff, inr_add_zImage, Matrix.mulVec_mulVec, matEinvT0_sq, Matrix.one_mulVec,
    perp_prodSub_join, mem_prodSub_join, hperpK]
  exact ⟨⟨hz.1, hy⟩, fun h => hz.2 h.1⟩

lemma dZ_coupled (S : CSSCode σ) (K : CSSCode κ) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) :
    (coupledCode S K M 0).dZ = ⨅ z ∈ S.LZ, ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M z) : ℕ∞) := by
  have hperpK : perp K.SX = K.SZ := by
    have h : K.SX = perp K.SZ := hK0
    rw [h, perp_perp]
  unfold CSSCode.dZ
  apply le_antisymm
  · apply le_iInf₂
    intro z hz
    apply le_iInf₂
    intro y hy
    have hw : (inrVec y + zImage M z : BVec (σ ⊕ κ)) ∈ (coupledCode S K M 0).LZ := by
      rw [LZ_iff, inr_add_zImage, Matrix.mulVec_mulVec, matEinvT0_sq, Matrix.one_mulVec,
        perp_prodSub_join, mem_prodSub_join, hperpK]
      exact ⟨⟨hz.1, hy⟩, fun h => hz.2 h.1⟩
    exact iInf₂_le _ hw
  · apply le_iInf₂
    intro w hw
    rw [LZ_iff] at hw
    set x := matEinvT M 0 *ᵥ w with hx
    have hw' : w = matEinvT M 0 *ᵥ joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) := by
      rw [joinVec_parts, hx, Matrix.mulVec_mulVec, matEinvT0_sq, Matrix.one_mulVec]
    rw [← joinVec_parts x, perp_prodSub_join, mem_prodSub_join, hperpK] at hw
    obtain ⟨⟨hz, hy⟩, hn⟩ := hw
    have hzL : (fun i => x (Sum.inl i)) ∈ S.LZ := ⟨hz, fun h => hn ⟨h, hy⟩⟩
    calc (⨅ z ∈ S.LZ, ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M z) : ℕ∞))
        ≤ ⨅ y ∈ K.SZ, (wt (inrVec y + zImage M (fun i => x (Sum.inl i))) : ℕ∞) :=
          iInf₂_le _ hzL
      _ ≤ (wt (inrVec (fun q => x (Sum.inr q)) + zImage M (fun i => x (Sum.inl i))) : ℕ∞) :=
          iInf₂_le _ hy
      _ = wt w := by rw [inr_add_zImage, ← hw']

end Untwisted

end GR

namespace ConvAux

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zcases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma add_self_z (a : ZMod 2) : a + a = 0 := by rcases zcases a with h | h <;> rw [h] <;> rfl

lemma addself (x : BVec ι) : x + x = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; exact add_self_z _

lemma neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zcases a with rfl | rfl <;> rcases zcases b with rfl | rfl <;>
    simp only [show (0 + 0 : ZMod 2) = 0 from rfl, show (0 + 1 : ZMod 2) = 1 from rfl,
      show (1 + 0 : ZMod 2) = 1 from rfl, show (1 + 1 : ZMod 2) = 0 from rfl,
      show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl] <;> norm_num

lemma permOp_mul (f g : BVec ι → BVec ι) : permOp f * permOp g = permOp (f ∘ g) := by
  ext x z
  simp only [permOp, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g z)]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permOp_id : permOp (id : BVec ι → BVec ι) = 1 := by
  ext x y; simp [permOp, Matrix.one_apply]

lemma permOp_invol (f : BVec ι → BVec ι) (hf : ∀ x, f (f x) = x) : permOp f * permOp f = 1 := by
  rw [permOp_mul]
  have : f ∘ f = id := funext hf
  rw [this, permOp_id]

lemma mulVec_permOp_invol (f : BVec ι → BVec ι) (hf : ∀ x, f (f x) = x) (ψ : Vec ι) :
    permOp f *ᵥ ψ = fun x => ψ (f x) := by
  funext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (f x)]
  · simp [permOp, hf]
  · intro y _ hy; simp only [permOp, Matrix.of_apply]
    rw [if_neg (fun h => hy (by rw [h, hf]))]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mem_codeSpace_gen (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, ∀ x, ψ (x + g) = ψ x) ∧
      (∀ h ∈ C.SZ, ∀ x, (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x = ψ x) := by
  have hX : ∀ (g : BVec ι) (φ : Vec ι), pauliX g *ᵥ φ = fun x => φ (x + g) := by
    intro g φ
    have hf : ∀ x : BVec ι, x + g + g = x := by
      intro x; rw [add_assoc, addself, add_zero]
    have : pauliX g = permOp (fun y => y + g) := rfl
    rw [this, mulVec_permOp_invol _ hf]
  have hZ : ∀ (h : BVec ι) (φ : Vec ι), pauliZ h *ᵥ φ = fun x => (-1 : ℂ) ^ (h ⬝ᵥ x).val * φ x := by
    intro h φ; funext x; unfold pauliZ; rw [Matrix.mulVec_diagonal]
  unfold codeSpace
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero, hX, hZ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg x => congrFun (h1 g hg) x, fun h hh x => congrFun (h2 h hh) x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => funext (h1 g hg), fun h hh => funext (h2 h hh)⟩

end Gen

/-! ## The relabelling `e` and the matrix `M` -/

section Setup

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

lemma c_inj (F : σ → Finset ι) (c : σ → ι) (hc : ∀ i, c i ∈ F i ∧ ∀ j, j ≠ i → c i ∉ F j) :
    Function.Injective c := by
  intro i j h
  by_contra hne
  exact (hc j).2 i hne (h ▸ (hc i).1)

open Classical in
noncomputable def eqv (c : σ → ι) (hinj : Function.Injective c) :
    ι ≃ σ ⊕ {j : ι // j ∉ Set.range c} :=
  (Equiv.sumCompl (fun j : ι => j ∈ Set.range c)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective c hinj).symm (Equiv.refl _))

lemma eqv_c (c : σ → ι) (hinj : Function.Injective c) (i : σ) : eqv c hinj (c i) = Sum.inl i := by
  classical
  unfold eqv
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := fun j : ι => j ∈ Set.range c) (a := c i) ⟨i, rfl⟩]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]
  exact Equiv.ofInjective_symm_apply hinj i

lemma eqv_q (c : σ → ι) (hinj : Function.Injective c) (q : {j : ι // j ∉ Set.range c}) :
    eqv c hinj q.val = Sum.inr q := by
  classical
  unfold eqv
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := fun j : ι => j ∈ Set.range c) (a := q.val) q.2]
  rfl

end Setup

section Setup2

variable {ι σ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype κ] [DecidableEq κ]

lemma parity_eq (F : σ → Finset ι) (e : ι ≃ σ ⊕ κ) (M : Matrix σ κ (ZMod 2))
    (hF : ∀ i, (F i).map e.toEmbedding = setF M i) (x : BVec (σ ⊕ κ)) :
    (fun i => parity (F i) (fun j => x (e j))) = parities M x := by
  funext i
  unfold parity parities
  have h1 : ∑ j ∈ F i, x (e j) = ∑ t ∈ (F i).map e.toEmbedding, x t := by
    rw [Finset.sum_map]; rfl
  rw [h1, hF i, setF, Finset.sum_insert]
  · rw [Finset.sum_map]
    simp only [Pi.add_apply, seedPart, kernelPart, Matrix.mulVec, dotProduct,
      Function.Embedding.inr_apply]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rcases zcases (M i q) with h | h <;> rw [h] <;> simp
  · intro hmem
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hmem
    exact Sum.inr_ne_inl hq

lemma reindex_D (F : σ → Finset ι) (e : ι ≃ σ ⊕ κ) (M : Matrix σ κ (ZMod 2))
    (hF : ∀ i, (F i).map e.toEmbedding = setF M i) (f : BVec σ → ℝ) :
    reindexOp e (diagPhase fun x => f fun i => parity (F i) x) = parityLayer M f := by
  ext x y
  unfold reindexOp parityLayer diagPhase
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  have hiff : ((fun j => x (e j)) = fun j => y (e j)) ↔ x = y := by
    constructor
    · intro h; funext t
      have := congrFun h (e.symm t); simpa using this
    · intro h; rw [h]
  by_cases hxy : x = y
  · rw [if_pos (hiff.mpr hxy), if_pos hxy, parity_eq F e M hF x]
  · rw [if_neg (fun h => hxy (hiff.mp h)), if_neg hxy]

end Setup2

section Setup3

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

def Mof (F : σ → Finset ι) (c : σ → ι) : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2) :=
  fun i q => if (q : ι) ∈ F i then 1 else 0

lemma hF_eqv (F : σ → Finset ι) (c : σ → ι) (hc : ∀ i, c i ∈ F i ∧ ∀ j, j ≠ i → c i ∉ F j)
    (i : σ) : (F i).map (eqv c (c_inj F c hc)).toEmbedding = setF (Mof F c) i := by
  set e := eqv c (c_inj F c hc) with he
  have hec : ∀ i', e (c i') = Sum.inl i' := eqv_c c _
  have heq : ∀ q : {j : ι // j ∉ Set.range c}, e q.val = Sum.inr q := eqv_q c _
  ext t
  rw [Finset.mem_map, setF, Finset.mem_insert, Finset.mem_map]
  simp only [Equiv.toEmbedding_apply]
  cases t with
  | inl i' =>
    constructor
    · rintro ⟨j, hj, hje⟩
      have : j = c i' := e.injective (by rw [hje, hec])
      subst this
      left
      by_contra hne
      have hne' : i ≠ i' := fun h => hne (by rw [h])
      exact (hc i').2 i hne' hj
    · rintro (h | ⟨q, _, hq⟩)
      · refine ⟨c i, (hc i).1, ?_⟩
        rw [hec]; exact h.symm ▸ rfl
      · exact absurd hq (Sum.inr_ne_inl)
  | inr q =>
    constructor
    · rintro ⟨j, hj, hje⟩
      right
      have hjq : j = q.val := e.injective (by rw [hje, heq])
      refine ⟨q, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold Mof; rw [if_pos (hjq ▸ hj)]
    · rintro (h | ⟨q', hq', hq⟩)
      · exact absurd h (Sum.inr_ne_inl)
      · have : q' = q := Sum.inr_injective hq
        subst this
        rw [Finset.mem_filter] at hq'
        refine ⟨q'.val, ?_, heq q'⟩
        by_contra hn
        have := hq'.2
        unfold Mof at this; rw [if_neg hn] at this
        exact absurd this (by decide)

end Setup3

/-! ## Relabelling the code and the gate -/

section Reindex

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma mem_reSX' (e : ι ≃ ι') (Q : CSSCode ι) (v : BVec ι') :
    v ∈ (Q.reindex e).SX ↔ (fun j => v (e j)) ∈ Q.SX :=
  GR.mem_reindex_map e Q.SX v

lemma mem_reSZ' (e : ι ≃ ι') (Q : CSSCode ι) (v : BVec ι') :
    v ∈ (Q.reindex e).SZ ↔ (fun j => v (e j)) ∈ Q.SZ :=
  GR.mem_reindex_map e Q.SZ v

lemma dot_re (e : ι ≃ ι') (h x : BVec ι') :
    (fun j => h (e j)) ⬝ᵥ (fun j => x (e j)) = h ⬝ᵥ x := by
  unfold dotProduct; exact Equiv.sum_comp e (fun k => h k * x k)

lemma code_re (e : ι ≃ ι') (Q : CSSCode ι) (ψ : Vec ι) (hψ : ψ ∈ codeSpace Q) :
    (fun x : BVec ι' => ψ (fun j => x (e j))) ∈ codeSpace (Q.reindex e) := by
  rw [mem_codeSpace_gen] at hψ ⊢
  obtain ⟨hX, hZ⟩ := hψ
  constructor
  · intro g hg x
    rw [mem_reSX'] at hg
    exact hX _ hg (fun j => x (e j))
  · intro h hh x
    rw [mem_reSZ'] at hh
    have := hZ _ hh (fun j => x (e j))
    rw [dot_re] at this; exact this

lemma code_re_inv (e : ι ≃ ι') (Q : CSSCode ι) (φ : Vec ι') (hφ : φ ∈ codeSpace (Q.reindex e)) :
    (fun y : BVec ι => φ (fun t => y (e.symm t))) ∈ codeSpace Q := by
  rw [mem_codeSpace_gen] at hφ ⊢
  obtain ⟨hX, hZ⟩ := hφ
  constructor
  · intro g hg y
    have hg' : (fun t => g (e.symm t)) ∈ (Q.reindex e).SX := by
      rw [mem_reSX']; simpa using hg
    exact hX _ hg' (fun t => y (e.symm t))
  · intro h hh y
    have hh' : (fun t => h (e.symm t)) ∈ (Q.reindex e).SZ := by
      rw [mem_reSZ']; simpa using hh
    have := hZ _ hh' (fun t => y (e.symm t))
    rw [dot_re e.symm] at this; exact this

lemma reindexOp_mulVec (e : ι ≃ ι') (D : Op ι) (ψ : Vec ι) :
    reindexOp e D *ᵥ (fun x => ψ (fun j => x (e j))) = fun x => (D *ᵥ ψ) (fun j => x (e j)) := by
  funext x
  unfold reindexOp
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl (ZMod 2)))
    (fun z => D (fun j => x (e j)) z * ψ z)

lemma preserves_re (e : ι ≃ ι') (Q : CSSCode ι) (D : Op ι) (h : PreservesCode Q D) :
    PreservesCode (Q.reindex e) (reindexOp e D) := by
  intro φ hφ
  set ψ : Vec ι := fun y => φ (fun t => y (e.symm t)) with hψdef
  have hψ : ψ ∈ codeSpace Q := code_re_inv e Q φ hφ
  have hφeq : φ = fun x => ψ (fun j => x (e j)) := by
    funext x; simp [hψdef]
  rw [hφeq, reindexOp_mulVec e D ψ]
  exact code_re e Q _ (h _ hψ)

end Reindex

/-! ## Conjugating a code by `U_M` -/

section Transform

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def tr (M : Matrix σ κ (ZMod 2)) (C : CSSCode (σ ⊕ κ)) : CSSCode (σ ⊕ κ) :=
  ⟨C.SX.map (matE M 0).mulVecLin, C.SZ.map (matEinvT M 0).mulVecLin⟩

lemma uMap_eq (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) : uMap M x = matE M 0 *ᵥ x := by
  conv_rhs => rw [← GR.joinVec_parts x]
  rw [GR.matE0_mulVec]; rfl

lemma uMap_invol (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) : uMap M (uMap M x) = x := by
  rw [uMap_eq, uMap_eq, Matrix.mulVec_mulVec, GR.matE0_sq, Matrix.one_mulVec]

lemma vMap_invol (N : Matrix κ σ (ZMod 2)) (x : BVec (σ ⊕ κ)) : vMap N (vMap N x) = x := by
  have hs : seedPart (vMap N x) = seedPart x := rfl
  have hk : kernelPart (vMap N x) = kernelPart x + N *ᵥ seedPart x := rfl
  funext j
  cases j with
  | inl i => rfl
  | inr q =>
    show (kernelPart (vMap N x) + N *ᵥ seedPart (vMap N x)) q = x (Sum.inr q)
    rw [hk, hs]
    simp only [Pi.add_apply, kernelPart]
    rw [add_assoc, add_self_z, add_zero]

lemma opU_sq (M : Matrix σ κ (ZMod 2)) : opU M * opU M = 1 := permOp_invol _ (uMap_invol M)
lemma opV_sq (N : Matrix κ σ (ZMod 2)) : opV N * opV N = 1 := permOp_invol _ (vMap_invol N)

lemma tr_code (M : Matrix σ κ (ZMod 2)) (C : CSSCode (σ ⊕ κ)) (ψ : Vec (σ ⊕ κ))
    (hψ : ψ ∈ codeSpace C) : opU M *ᵥ ψ ∈ codeSpace (tr M C) := by
  have hU : opU M *ᵥ ψ = fun x => ψ (uMap M x) := mulVec_permOp_invol _ (uMap_invol M) ψ
  rw [hU]
  rw [mem_codeSpace_gen] at hψ ⊢
  obtain ⟨hX, hZ⟩ := hψ
  constructor
  · rintro g ⟨g0, hg0, rfl⟩ x
    simp only [Matrix.mulVecLin_apply]
    rw [uMap_eq, uMap_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, GR.matE0_sq, Matrix.one_mulVec]
    exact hX g0 hg0 _
  · rintro h ⟨h0, hh0, rfl⟩ x
    simp only [Matrix.mulVecLin_apply]
    rw [GR.dot_mulVec_left, GR.matEinvT0_T, ← uMap_eq]
    exact hZ h0 hh0 _

lemma tr_tr (M : Matrix σ κ (ZMod 2)) (C : CSSCode (σ ⊕ κ)) : tr M (tr M C) = C := by
  unfold tr
  cases C with
  | mk SX SZ =>
    simp only
    congr 1
    · rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, GR.matE0_sq, Matrix.mulVecLin_one,
        Submodule.map_id]
    · rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, GR.matEinvT0_sq, Matrix.mulVecLin_one,
        Submodule.map_id]

lemma tr_valid (M : Matrix σ κ (ZMod 2)) (C : CSSCode (σ ⊕ κ)) (h : C.IsValid) :
    (tr M C).IsValid := by
  rintro x ⟨g, hg, rfl⟩
  show (matE M 0).mulVecLin g ∈ perp (C.SZ.map (matEinvT M 0).mulVecLin)
  rw [GR.mem_perp_map, GR.matEinvT0_T, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, GR.matE0_sq,
    Matrix.one_mulVec]
  exact h hg

lemma opU_opU (M : Matrix σ κ (ZMod 2)) (φ : Vec (σ ⊕ κ)) : opU M *ᵥ (opU M *ᵥ φ) = φ := by
  rw [Matrix.mulVec_mulVec, opU_sq, Matrix.one_mulVec]

lemma tr_code_eq (M : Matrix σ κ (ZMod 2)) (C : CSSCode (σ ⊕ κ)) :
    codeSpace (tr M C) = (codeSpace C).map (opU M).mulVecLin := by
  ext φ
  constructor
  · intro hφ
    have h1 := tr_code M (tr M C) φ hφ
    rw [tr_tr] at h1
    exact ⟨_, h1, by rw [Matrix.mulVecLin_apply, opU_opU]⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact tr_code M C ψ hψ

lemma split (M : Matrix σ κ (ZMod 2)) (Q' : CSSCode (σ ⊕ κ)) (hQ' : Q'.IsValid) :
    ∃ (N : Matrix κ σ (ZMod 2)) (S : CSSCode σ) (K : CSSCode κ),
      S.IsValid ∧ K.IsValid ∧ codeSpace Q' = coupledSpace S K M N := by
  have hv := tr_valid M Q' hQ'
  obtain ⟨hS, hK, ⟨N₀, hN₀, -⟩, -, -⟩ := lemma_2 (tr M Q') hv
  refine ⟨N₀, _, _, hS, hK, ?_⟩
  unfold coupledSpace
  rw [← hN₀, tr_code_eq, ← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
    ← Matrix.mulVecLin_mul, opW, Matrix.mul_assoc (opU M) (opV N₀) (opV N₀), opV_sq, Matrix.mul_one,
    opU_sq, Matrix.mulVecLin_one, Submodule.map_id]

end Transform

/-! ## The parity layer is `W (D ⊗ 1) W†` -/

section Layer

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma mem_prodSub_gen (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma parities_uv (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (y : BVec (σ ⊕ κ)) :
    parities M (uMap M (vMap N y)) = seedPart y := by
  have h1 : seedPart (uMap M (vMap N y)) = seedPart (vMap N y) + M *ᵥ kernelPart (vMap N y) := rfl
  have h2 : kernelPart (uMap M (vMap N y)) = kernelPart (vMap N y) := rfl
  have h3 : seedPart (vMap N y) = seedPart y := rfl
  unfold parities
  rw [h1, h2, add_assoc, addself, add_zero, h3]

lemma onLeft_diag (f : BVec σ → ℝ) :
    (onLeft (diagPhase f) : Op (σ ⊕ κ)) = diagPhase (fun z => f (seedPart z)) := by
  ext x y
  unfold onLeft diagPhase
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  have hiff : x = y ↔ ((fun q => x (Sum.inr q)) = fun q => y (Sum.inr q)) ∧
      ((fun i => x (Sum.inl i)) = fun i => y (Sum.inl i)) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext j
      cases j with
      | inl i => exact congrFun h2 i
      | inr q => exact congrFun h1 q
  by_cases h1 : ((fun q => x (Sum.inr q)) = fun q => y (Sum.inr q))
  · by_cases h2 : ((fun i => x (Sum.inl i)) = fun i => y (Sum.inl i))
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mp h).2)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1)]

lemma opW_perm (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    opW M N = permOp (uMap M ∘ vMap N) := permOp_mul _ _

lemma layer_commute (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (f : BVec σ → ℝ) :
    parityLayer M f * opW M N = opW M N * onLeft (diagPhase f) := by
  rw [onLeft_diag, opW_perm]
  unfold parityLayer diagPhase
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [permOp, Matrix.of_apply, Function.comp_apply]
  by_cases h : x = uMap M (vMap N y)
  · rw [if_pos h, h, parities_uv]; ring
  · rw [if_neg h]; ring

lemma opW_inv (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (opV N * opU M) * opW M N = 1 := by
  unfold opW
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (opU M), opU_sq, Matrix.one_mul, opV_sq]

lemma tensor_mem (S : CSSCode σ) (K : CSSCode κ) (φ : Vec σ) (χ : Vec κ)
    (hφ : φ ∈ codeSpace S) (hχ : χ ∈ codeSpace K) : tensorVec φ χ ∈ codeSpace (S.prod K) := by
  rw [mem_codeSpace_gen] at hφ hχ ⊢
  obtain ⟨hX1, hZ1⟩ := hφ
  obtain ⟨hX2, hZ2⟩ := hχ
  constructor
  · intro g hg x
    have hg' : g ∈ prodSub S.SX K.SX := hg
    rw [mem_prodSub_gen] at hg'
    unfold tensorVec
    have e1 := hX1 _ hg'.1 (fun i => x (Sum.inl i))
    have e2 := hX2 _ hg'.2 (fun q => x (Sum.inr q))
    exact congrArg₂ (· * ·) e1 e2
  · intro h hh x
    have hh' : h ∈ prodSub S.SZ K.SZ := hh
    rw [mem_prodSub_gen] at hh'
    unfold tensorVec
    have e1 := hZ1 _ hh'.1 (fun i => x (Sum.inl i))
    have e2 := hZ2 _ hh'.2 (fun q => x (Sum.inr q))
    have hd : h ⬝ᵥ x = (fun i => h (Sum.inl i)) ⬝ᵥ (fun i => x (Sum.inl i)) +
        (fun q => h (Sum.inr q)) ⬝ᵥ (fun q => x (Sum.inr q)) := by
      unfold dotProduct; rw [Fintype.sum_sum_type]
    rw [hd, neg_one_pow_add]
    calc _ = ((-1 : ℂ) ^ ((fun i => h (Sum.inl i)) ⬝ᵥ (fun i => x (Sum.inl i))).val *
          φ (fun i => x (Sum.inl i))) * ((-1 : ℂ) ^ ((fun q => h (Sum.inr q)) ⬝ᵥ
            (fun q => x (Sum.inr q))).val * χ (fun q => x (Sum.inr q))) := by ring
      _ = _ := by rw [e1, e2]

lemma onLeft_tensor (A : Op σ) (φ : Vec σ) (χ : Vec κ) :
    (onLeft A : Op (σ ⊕ κ)) *ᵥ tensorVec φ χ = tensorVec (A *ᵥ φ) χ := by
  funext x
  simp only [Matrix.mulVec, dotProduct, onLeft, tensorVec, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow σ κ (ZMod 2)).symm, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (fun q => x (Sum.inr q))]
  · simp only [if_true]
    have ha : (fun i => a i) = a := rfl
    rw [ha]; ring
  · intro b _ hb
    have : ¬ ((fun q => x (Sum.inr q)) = fun q => b q) := by
      intro h; apply hb; funext q; exact (congrFun h q).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tensor_mem_left (S : CSSCode σ) (K : CSSCode κ) (φ : Vec σ) (χ : Vec κ) (hχ0 : χ 0 = 1)
    (h : tensorVec φ χ ∈ codeSpace (S.prod K)) : φ ∈ codeSpace S := by
  rw [mem_codeSpace_gen] at h ⊢
  obtain ⟨hX, hZ⟩ := h
  have ht : ∀ s : BVec σ, tensorVec φ χ (joinVec s (0 : BVec κ)) = φ s := by
    intro s
    show φ (fun i => joinVec s (0 : BVec κ) (Sum.inl i)) * χ (fun q => joinVec s (0 : BVec κ) (Sum.inr q)) = φ s
    rw [show (fun q => joinVec s (0 : BVec κ) (Sum.inr q)) = 0 from rfl, hχ0, mul_one]
    rfl
  have hj : ∀ s g : BVec σ, joinVec s (0 : BVec κ) + joinVec g 0 = joinVec (s + g) 0 := by
    intro s g; funext j; cases j <;> simp [joinVec]
  constructor
  · intro g hg s
    have hg' : joinVec g (0 : BVec κ) ∈ (S.prod K).SX := by
      show joinVec g 0 ∈ prodSub S.SX K.SX
      rw [mem_prodSub_gen]
      exact ⟨hg, K.SX.zero_mem⟩
    have := hX _ hg' (joinVec s 0)
    rw [hj, ht, ht] at this
    exact this
  · intro hz hh s
    have hh' : joinVec hz (0 : BVec κ) ∈ (S.prod K).SZ := by
      show joinVec hz 0 ∈ prodSub S.SZ K.SZ
      rw [mem_prodSub_gen]
      exact ⟨hh, K.SZ.zero_mem⟩
    have := hZ _ hh' (joinVec s 0)
    have hd : joinVec hz (0 : BVec κ) ⬝ᵥ joinVec s 0 = hz ⬝ᵥ s := by
      unfold dotProduct; rw [Fintype.sum_sum_type]; simp [joinVec]
    rw [hd, ht] at this
    exact this

open Classical in
lemma plus_mem (K : CSSCode κ) (hK : K.IsValid) :
    (fun u : BVec κ => if u ∈ K.SX then (1 : ℂ) else 0) ∈ codeSpace K := by
  rw [mem_codeSpace_gen]
  constructor
  · intro g hg u
    simp only [Submodule.add_mem_iff_left _ hg]
  · intro h hh u
    by_cases hu : u ∈ K.SX
    · rw [if_pos hu]
      have : h ⬝ᵥ u = 0 := hK hu h hh
      rw [this]; simp
    · rw [if_neg hu, mul_zero]

open Classical in
lemma preserves_seed (C : CSSCode (σ ⊕ κ)) (S : CSSCode σ) (K : CSSCode κ) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (f : BVec σ → ℝ)
    (hC : codeSpace C = coupledSpace S K M N) (hP : PreservesCode C (parityLayer M f)) :
    PreservesCode S (diagPhase f) := by
  intro φ hφ
  set χ : Vec κ := fun u => if u ∈ K.SX then (1 : ℂ) else 0 with hχ
  have hχm : χ ∈ codeSpace K := plus_mem K hK
  have hχ0 : χ 0 = 1 := by rw [hχ]; simp
  have ht := tensor_mem S K φ χ hφ hχm
  have h1 : opW M N *ᵥ tensorVec φ χ ∈ codeSpace C := by
    rw [hC]; exact ⟨_, ht, rfl⟩
  have h2 := hP _ h1
  rw [hC] at h2
  obtain ⟨ψ', hψ', hψ'eq⟩ := h2
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, layer_commute, ← Matrix.mulVec_mulVec,
    onLeft_tensor] at hψ'eq
  have hinj : ψ' = tensorVec (diagPhase f *ᵥ φ) χ := by
    have := congrArg (fun v => (opV N * opU M) *ᵥ v) hψ'eq
    simp only [Matrix.mulVec_mulVec, opW_inv, Matrix.one_mulVec] at this
    exact this
  rw [hinj] at hψ'
  exact tensor_mem_left S K _ χ hχ0 hψ'

end Layer

/-! ## Clifford property -/

section CliffGen

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

lemma cliff_conj (W U : Op τ) (hW : W * W = 1) (hWs : star W = W)
    (hP : ∀ P ∈ (pauliGroupSet : Set (Op τ)), W * P * W ∈ (pauliGroupSet : Set (Op τ))) :
    IsCliffordOp (W * U * W) ↔ IsCliffordOp U := by
  have key : ∀ V : Op τ, IsCliffordOp V → IsCliffordOp (W * V * W) := by
    intro V hV P hPm
    have h1 : star (W * V * W) = W * star V * W := by
      simp only [star_mul, hWs, Matrix.mul_assoc]
    rw [h1]
    have : W * V * W * P * (W * star V * W) = W * (V * (W * P * W) * star V) * W := by
      simp only [Matrix.mul_assoc]
    rw [this]
    exact hP _ (hV _ (hP _ hPm))
  constructor
  · intro h
    have := key _ h
    rwa [show W * (W * U * W) * W = U by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW,
        Matrix.mul_one]] at this
  · exact key U

lemma pauliXZ_apply (a b : BVec τ) (u v : BVec τ) :
    pauliXZ a b u v = if u = v + a then (-1 : ℂ) ^ (b ⬝ᵥ v).val else 0 := by
  unfold pauliXZ pauliZ pauliX
  rw [Matrix.mul_diagonal]
  simp only [Matrix.of_apply]
  split_ifs <;> simp

end CliffGen

section CliffU

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def triv (α : Type*) [Fintype α] [DecidableEq α] : CSSCode α := ⟨⊥, ⊥⟩

lemma triv_valid (α : Type*) [Fintype α] [DecidableEq α] : (triv α).IsValid := bot_le

lemma vMap_zero : vMap (0 : Matrix κ σ (ZMod 2)) = id := by
  funext x
  unfold vMap
  rw [Matrix.zero_mulVec, add_zero]
  exact GR.joinVec_parts x

lemma opW_zero (M : Matrix σ κ (ZMod 2)) : opW M 0 = opU M := by
  unfold opW opV; rw [vMap_zero, permOp_id, Matrix.mul_one]

lemma opU_star (M : Matrix σ κ (ZMod 2)) : star (opU M) = opU M := by
  ext x y
  simp only [Matrix.star_apply, opU, permOp, Matrix.of_apply]
  by_cases h : x = uMap M y
  · rw [if_pos h, if_pos (by rw [h, uMap_invol])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', uMap_invol]))]; simp

lemma opU_X (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    opU M * pauliX v * opU M = pauliX (matE M 0 *ᵥ v) := by
  have h := (eq_11_12 (triv σ) (triv κ) (triv_valid σ) (triv_valid κ) M 0).2.2.2.2.2.2.2.2.2.1 v
  rw [opW_zero, ← Matrix.star_eq_conjTranspose, opU_star] at h
  exact h

lemma opU_Z (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    opU M * pauliZ v * opU M = pauliZ (matEinvT M 0 *ᵥ v) := by
  have h := (eq_11_12 (triv σ) (triv κ) (triv_valid σ) (triv_valid κ) M 0).2.2.2.2.2.2.2.2.2.2.1 v
  rw [opW_zero, ← Matrix.star_eq_conjTranspose, opU_star] at h
  exact h

lemma opU_pauliXZ (M : Matrix σ κ (ZMod 2)) (a b : BVec (σ ⊕ κ)) :
    opU M * pauliXZ a b * opU M = pauliXZ (matE M 0 *ᵥ a) (matEinvT M 0 *ᵥ b) := by
  unfold pauliXZ
  rw [← opU_X, ← opU_Z]
  calc opU M * (pauliX a * pauliZ b) * opU M
      = opU M * pauliX a * (opU M * opU M) * pauliZ b * opU M := by
        rw [opU_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = opU M * pauliX a * opU M * (opU M * pauliZ b * opU M) := by simp only [Matrix.mul_assoc]

lemma opU_pauli (M : Matrix σ κ (ZMod 2)) (P : Op (σ ⊕ κ))
    (hP : P ∈ (pauliGroupSet : Set (Op (σ ⊕ κ)))) :
    opU M * P * opU M ∈ (pauliGroupSet : Set (Op (σ ⊕ κ))) := by
  obtain ⟨a, b, k, hPe⟩ := hP
  refine ⟨matE M 0 *ᵥ a, matEinvT M 0 *ᵥ b, k, ?_⟩
  rw [hPe, Matrix.mul_smul, Matrix.smul_mul, opU_pauliXZ]

end CliffU

section CliffRe

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma reindexOp_mul (e : ι ≃ ι') (A B : Op ι) :
    reindexOp e (A * B) = reindexOp e A * reindexOp e B := by
  ext x y
  simp only [reindexOp, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl (ZMod 2)))
    (fun z => A (fun j => x (e j)) z * B z (fun j => y (e j)))).symm

lemma reindexOp_smul (e : ι ≃ ι') (c : ℂ) (A : Op ι) : reindexOp e (c • A) = c • reindexOp e A := by
  ext x y; simp [reindexOp]

lemma reindexOp_star (e : ι ≃ ι') (A : Op ι) : reindexOp e (star A) = star (reindexOp e A) := by
  ext x y; simp [reindexOp, Matrix.star_apply]

lemma reindexOp_symm (e : ι ≃ ι') (A : Op ι) : reindexOp e.symm (reindexOp e A) = A := by
  ext x y; simp [reindexOp]

lemma reindexOp_pauli (e : ι ≃ ι') (a b : BVec ι) :
    reindexOp e (pauliXZ a b) = pauliXZ (fun t => a (e.symm t)) (fun t => b (e.symm t)) := by
  ext x y
  simp only [reindexOp, Matrix.of_apply, pauliXZ_apply]
  have hd : b ⬝ᵥ (fun j => y (e j)) = (fun t => b (e.symm t)) ⬝ᵥ y := by
    unfold dotProduct
    rw [← Equiv.sum_comp e (fun t => b (e.symm t) * y t)]
    simp only [Equiv.symm_apply_apply]
  have hc : ((fun j => x (e j)) = (fun j => y (e j)) + a) ↔ x = y + fun t => a (e.symm t) := by
    constructor
    · intro h; funext t
      have := congrFun h (e.symm t); simpa using this
    · intro h; funext j; rw [h]; simp
  by_cases h : x = y + fun t => a (e.symm t)
  · rw [if_pos (hc.mpr h), if_pos h, hd]
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]

lemma pauli_re (e : ι ≃ ι') (P : Op ι) (hP : P ∈ (pauliGroupSet : Set (Op ι))) :
    reindexOp e P ∈ (pauliGroupSet : Set (Op ι')) := by
  obtain ⟨a, b, k, rfl⟩ := hP
  rw [reindexOp_smul, reindexOp_pauli]
  exact ⟨_, _, k, rfl⟩

lemma cliff_re_aux (e : ι ≃ ι') (U : Op ι) (hU : IsCliffordOp U) : IsCliffordOp (reindexOp e U) := by
  intro P hP
  have hP' : reindexOp e.symm P ∈ (pauliGroupSet : Set (Op ι)) := pauli_re e.symm P hP
  have h2 : reindexOp e (reindexOp e.symm P) = P := reindexOp_symm e.symm P
  have : reindexOp e U * P * star (reindexOp e U) =
      reindexOp e (U * reindexOp e.symm P * star U) := by
    rw [reindexOp_mul, reindexOp_mul, reindexOp_star, h2]
  rw [this]
  exact pauli_re e _ (hU _ hP')

end CliffRe

lemma cliff_re {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (U : Op ι) : IsCliffordOp (reindexOp e U) ↔ IsCliffordOp U := by
  constructor
  · intro h
    have := cliff_re_aux e.symm _ h
    rwa [reindexOp_symm] at this
  · exact cliff_re_aux e U

/-! ## `A ⊗ 1` is Clifford iff `A` is -/

section OnLeft

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma sum_split (F : BVec (σ ⊕ κ) → ℂ) : ∑ z, F z = ∑ s : BVec σ, ∑ u : BVec κ, F (joinVec s u) := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow σ κ (ZMod 2)).symm, Fintype.sum_prod_type]
  rfl

lemma onLeft_apply (A : Op σ) (x y : BVec (σ ⊕ κ)) :
    (onLeft A : Op (σ ⊕ κ)) x y = if kernelPart x = kernelPart y then A (seedPart x) (seedPart y) else 0 :=
  rfl

lemma seed_join (s : BVec σ) (u : BVec κ) : seedPart (joinVec s u) = s := rfl
lemma ker_join (s : BVec σ) (u : BVec κ) : kernelPart (joinVec s u) = u := rfl

lemma onLeft_mul (A B : Op σ) : (onLeft A : Op (σ ⊕ κ)) * onLeft B = onLeft (A * B) := by
  ext x y
  rw [Matrix.mul_apply, sum_split]
  simp only [onLeft_apply, seed_join, ker_join, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases h : kernelPart x = kernelPart y
  · simp [h, Matrix.mul_apply]
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro u _
    by_cases h1 : kernelPart x = u
    · subst h1; simp [h]
    · simp [h1]

lemma onLeft_star (A : Op σ) : star (onLeft A : Op (σ ⊕ κ)) = onLeft (star A) := by
  ext x y
  simp only [Matrix.star_apply, onLeft_apply]
  by_cases h : kernelPart x = kernelPart y
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma onLeft_smul (c : ℂ) (A : Op σ) : (onLeft (c • A) : Op (σ ⊕ κ)) = c • onLeft A := by
  ext x y
  simp only [Matrix.smul_apply, onLeft_apply]
  split_ifs <;> simp

lemma dot_join (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  unfold dotProduct; rw [Fintype.sum_sum_type]; rfl

lemma join_eq_iff (s t : BVec σ) (u w : BVec κ) : joinVec s u = joinVec t w ↔ s = t ∧ u = w := by
  constructor
  · intro h; exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun q => congrFun h (Sum.inr q)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma join_add (s t : BVec σ) (u w : BVec κ) : joinVec s u + joinVec t w = joinVec (s + t) (u + w) := by
  funext j; cases j <;> rfl

lemma eq_add_join (x y : BVec (σ ⊕ κ)) (a : BVec σ) (b : BVec κ) :
    x = y + joinVec a b ↔ seedPart x = seedPart y + a ∧ kernelPart x = kernelPart y + b := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext j
    cases j with
    | inl i => exact congrFun h1 i
    | inr q => exact congrFun h2 q

lemma dot_join_left (b₁ : BVec σ) (b₂ : BVec κ) (y : BVec (σ ⊕ κ)) :
    joinVec b₁ b₂ ⬝ᵥ y = b₁ ⬝ᵥ seedPart y + b₂ ⬝ᵥ kernelPart y := by
  unfold dotProduct; rw [Fintype.sum_sum_type]; rfl

lemma seed_add_join (y : BVec (σ ⊕ κ)) (a : BVec σ) (b : BVec κ) :
    seedPart (y + joinVec a b) = seedPart y + a := rfl
lemma ker_add_join (y : BVec (σ ⊕ κ)) (a : BVec σ) (b : BVec κ) :
    kernelPart (y + joinVec a b) = kernelPart y + b := rfl

lemma addself' {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; exact add_self_z _

lemma pauli_split (a₁ b₁ : BVec σ) (a₂ b₂ : BVec κ) :
    pauliXZ (joinVec a₁ a₂) (joinVec b₁ b₂) =
      (onLeft (pauliXZ a₁ b₁) : Op (σ ⊕ κ)) * pauliXZ (joinVec 0 a₂) (joinVec 0 b₂) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + joinVec 0 a₂)]
  · simp only [pauliXZ_apply, onLeft_apply, seed_add_join, ker_add_join, add_zero, eq_add_join,
      dot_join_left, zero_dotProduct, zero_add, if_true]
    by_cases h1 : seedPart x = seedPart y + a₁ <;> by_cases h2 : kernelPart x = kernelPart y + a₂ <;>
      simp [h1, h2, neg_one_pow_add]
  · intro z _ hz
    rw [pauliXZ_apply (joinVec 0 a₂) (joinVec 0 b₂) z y, if_neg hz, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

lemma onLeft_comm (B : Op σ) (a₂ b₂ : BVec κ) :
    (onLeft B : Op (σ ⊕ κ)) * pauliXZ (joinVec 0 a₂) (joinVec 0 b₂) =
      pauliXZ (joinVec 0 a₂) (joinVec 0 b₂) * onLeft B := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (y + joinVec 0 a₂),
    Finset.sum_eq_single (x + joinVec 0 a₂)]
  · have hx : x = x + joinVec 0 a₂ + joinVec 0 a₂ := by rw [add_assoc, addself', add_zero]
    simp only [pauliXZ_apply, onLeft_apply, seed_add_join, ker_add_join, add_zero,
      dot_join_left, zero_dotProduct, zero_add, if_true, if_pos hx]
    by_cases h : kernelPart x = kernelPart y + a₂
    · have h' : kernelPart x + a₂ = kernelPart y := by rw [h, add_assoc, addself', add_zero]
      have e1 : kernelPart y + a₂ + a₂ = kernelPart y := by rw [add_assoc, addself', add_zero]
      have e2 : ∀ c d : ZMod 2, c + d + d = c := fun c d => by rw [add_assoc, add_self_z, add_zero]
      simp [h, h', e1, e2, mul_comm]
    · have h' : ¬ kernelPart x + a₂ = kernelPart y := by
        intro h'; apply h; rw [← h', add_assoc, addself', add_zero]
      simp [h, h']
  · intro z _ hz
    rw [pauliXZ_apply (joinVec 0 a₂) (joinVec 0 b₂) x z, if_neg, zero_mul]
    intro h; apply hz; rw [h, add_assoc, addself', add_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro z _ hz
    rw [pauliXZ_apply (joinVec 0 a₂) (joinVec 0 b₂) z y, if_neg hz, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

end OnLeft

section OnLeftCliff

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma pauli_zero {α : Type*} [Fintype α] [DecidableEq α] : pauliXZ (0 : BVec α) 0 = 1 := by
  ext x y
  rw [pauliXZ_apply, Matrix.one_apply]
  simp [dotProduct]

lemma dot_split_gen (b y : BVec (σ ⊕ κ)) :
    b ⬝ᵥ y = seedPart b ⬝ᵥ seedPart y + kernelPart b ⬝ᵥ kernelPart y := by
  unfold dotProduct; rw [Fintype.sum_sum_type]; rfl

lemma onLeft_pauli (a b : BVec σ) :
    (onLeft (pauliXZ a b) : Op (σ ⊕ κ)) = pauliXZ (joinVec a 0) (joinVec b 0) := by
  rw [pauli_split]
  have h0 : (joinVec (0 : BVec σ) (0 : BVec κ)) = 0 := by funext j; cases j <;> rfl
  rw [h0, pauli_zero, Matrix.mul_one]

lemma onLeft_cliff_of (A : Op σ) (h : IsCliffordOp A) : IsCliffordOp (onLeft A : Op (σ ⊕ κ)) := by
  rintro P ⟨a, b, k, rfl⟩
  have hsplit : pauliXZ a b = (onLeft (pauliXZ (seedPart a) (seedPart b)) : Op (σ ⊕ κ)) *
      pauliXZ (joinVec 0 (kernelPart a)) (joinVec 0 (kernelPart b)) := by
    rw [← pauli_split]
    exact congrArg₂ pauliXZ (GR.joinVec_parts a).symm (GR.joinVec_parts b).symm
  have hP1 : pauliXZ (seedPart a) (seedPart b) ∈ (pauliGroupSet : Set (Op σ)) :=
    ⟨seedPart a, seedPart b, 0, by rw [pow_zero, one_smul]⟩
  obtain ⟨a', b', m, hm⟩ := h _ hP1
  refine ⟨joinVec a' (kernelPart a), joinVec b' (kernelPart b), k + m, ?_⟩
  rw [hsplit, pauli_split a' b' (kernelPart a) (kernelPart b), onLeft_star]
  have hc := onLeft_comm (star A) (kernelPart a) (kernelPart b)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← hc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, onLeft_mul, onLeft_mul, hm, onLeft_smul,
    Matrix.smul_mul, smul_smul, pow_add]

lemma onLeft_cliff_imp (A : Op σ) (h : IsCliffordOp (onLeft A : Op (σ ⊕ κ))) : IsCliffordOp A := by
  rintro P ⟨a, b, k, rfl⟩
  have hP' : (onLeft (I ^ k • pauliXZ a b) : Op (σ ⊕ κ)) ∈ (pauliGroupSet : Set (Op (σ ⊕ κ))) := by
    rw [onLeft_smul, onLeft_pauli]; exact ⟨_, _, k, rfl⟩
  have h2 := h _ hP'
  rw [onLeft_star, onLeft_mul, onLeft_mul] at h2
  obtain ⟨a', b', m, hm⟩ := h2
  set B := A * (I ^ k • pauliXZ a b) * star A
  have hI : (I : ℂ) ^ m ≠ 0 := pow_ne_zero _ I_ne_zero
  have entry : ∀ x y : BVec (σ ⊕ κ),
      (onLeft B : Op (σ ⊕ κ)) x y = I ^ m * pauliXZ a' b' x y := by
    intro x y; rw [hm]; rfl
  have ha' : kernelPart a' = 0 := by
    by_contra hne
    have e := entry a' 0
    have hne' : ¬ kernelPart a' = kernelPart (0 : BVec (σ ⊕ κ)) := hne
    have l1 : (onLeft B : Op (σ ⊕ κ)) a' 0 = 0 := by rw [onLeft_apply, if_neg hne']
    have r1 : pauliXZ a' b' a' 0 = 1 := by
      rw [pauliXZ_apply, if_pos (zero_add a').symm]; simp [dotProduct]
    rw [l1, r1, mul_one] at e
    exact hI e.symm
  have hb' : kernelPart b' = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ : ∃ q, kernelPart b' q ≠ 0 := by
      by_contra h'; push Not at h'; exact hne (funext h')
    have hq1 : kernelPart b' q = 1 := by
      rcases zcases (kernelPart b' q) with h | h
      · exact absurd h hq
      · exact h
    set y2 : BVec (σ ⊕ κ) := joinVec 0 (Pi.single q 1) with hy2
    have e1 := entry a' 0
    have e2 := entry (y2 + a') y2
    have hk1 : kernelPart a' = kernelPart (0 : BVec (σ ⊕ κ)) := by rw [ha']; rfl
    have hk2 : kernelPart (y2 + a') = kernelPart y2 := by
      show kernelPart y2 + kernelPart a' = kernelPart y2
      rw [ha', add_zero]
    have hs2 : seedPart (y2 + a') = seedPart a' := by
      show seedPart y2 + seedPart a' = seedPart a'
      rw [show seedPart y2 = 0 from rfl, zero_add]
    have l1 : (onLeft B : Op (σ ⊕ κ)) a' 0 = B (seedPart a') 0 := by
      rw [onLeft_apply, if_pos hk1]; rfl
    have l2 : (onLeft B : Op (σ ⊕ κ)) (y2 + a') y2 = B (seedPart a') 0 := by
      rw [onLeft_apply, if_pos hk2, hs2]; rfl
    have r1 : pauliXZ a' b' a' 0 = 1 := by
      rw [pauliXZ_apply, if_pos (zero_add a').symm]; simp [dotProduct]
    have hd : b' ⬝ᵥ y2 = 1 := by
      rw [dot_split_gen]
      have : seedPart b' ⬝ᵥ seedPart y2 = 0 := by
        rw [show seedPart y2 = 0 from rfl, dotProduct_zero]
      rw [this, zero_add, show kernelPart y2 = Pi.single q 1 from rfl, dotProduct_single, mul_one, hq1]
    have r2 : pauliXZ a' b' (y2 + a') y2 = -1 := by
      rw [pauliXZ_apply, if_pos rfl, hd, show (1 : ZMod 2).val = 1 from rfl, pow_one]
    rw [l1, r1, mul_one] at e1
    rw [l2, r2, e1] at e2
    exact hI (by linear_combination e2 / 2)
  have ha'e : a' = joinVec (seedPart a') 0 := by rw [← ha']; exact (GR.joinVec_parts a').symm
  have hb'e : b' = joinVec (seedPart b') 0 := by rw [← hb']; exact (GR.joinVec_parts b').symm
  refine ⟨seedPart a', seedPart b', m, ?_⟩
  ext s t
  have e := entry (joinVec s 0) (joinVec t 0)
  rw [onLeft_apply, ker_join, ker_join, if_pos rfl, seed_join, seed_join] at e
  rw [e, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply, pauliXZ_apply]
  conv_lhs => rw [ha'e, hb'e]
  simp only [join_add, join_eq_iff, dot_join, add_zero, dotProduct_zero, and_true]

end OnLeftCliff

/-! ## The diagonal case -/

section Main

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

lemma valid_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') (Q : CSSCode ι)
    (h : Q.IsValid) : (Q.reindex e).IsValid := by
  intro x hx
  show x ∈ perp (Q.SZ.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm))
  rw [GR.mem_perp_reindex]
  have hx' : x ∈ Q.SX.map (LinearMap.funLeft (ZMod 2) (ZMod 2) e.symm) := hx
  rw [GR.mem_reindex_map] at hx'
  exact h hx'

theorem zpart (Q : CSSCode ι) (hQ : Q.IsValid) (F : σ → Finset ι) (c : σ → ι)
    (hc : ∀ i, c i ∈ F i ∧ ∀ j, j ≠ i → c i ∉ F j) (f : BVec σ → ℝ)
    (hP : PreservesCode Q (diagPhase fun x => f fun i => parity (F i) x)) :
      ∃ e : ι ≃ σ ⊕ {j : ι // j ∉ Set.range c}, (∀ i, e (c i) = Sum.inl i) ∧
      ∃ (M : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2))
        (N : Matrix {j : ι // j ∉ Set.range c} σ (ZMod 2))
        (S : CSSCode σ) (K : CSSCode {j : ι // j ∉ Set.range c}),
        S.IsValid ∧ K.IsValid ∧ (∀ i, (F i).map e.toEmbedding = setF M i) ∧
        codeSpace (Q.reindex e) = coupledSpace S K M N ∧
        PreservesCode S (diagPhase f) ∧
        reindexOp e (diagPhase fun x => f fun i => parity (F i) x) = parityLayer M f ∧
        parityLayer M f * opW M N = opW M N * onLeft (diagPhase f) ∧
        (IsCliffordOp (diagPhase fun x => f fun i => parity (F i) x) ↔
          IsCliffordOp (diagPhase f)) := by
  have hinj := c_inj F c hc
  refine ⟨eqv c hinj, eqv_c c hinj, ?_⟩
  have hF := hF_eqv F c hc
  have hQ' := valid_reindex (eqv c hinj) Q hQ
  obtain ⟨N, S, K, hS, hK, hcode⟩ := split (Mof F c) (Q.reindex (eqv c hinj)) hQ'
  have hD := reindex_D F (eqv c hinj) (Mof F c) hF f
  have hPre : PreservesCode (Q.reindex (eqv c hinj)) (parityLayer (Mof F c) f) := by
    rw [← hD]; exact preserves_re _ Q _ hP
  refine ⟨Mof F c, N, S, K, hS, hK, hF, hcode, preserves_seed _ S K hK _ N f hcode hPre, hD,
    layer_commute _ N f, ?_⟩
  rw [← cliff_re (eqv c hinj), hD]
  have hpl : parityLayer (Mof F c) f = opU (Mof F c) * onLeft (diagPhase f) * opU (Mof F c) := by
    have hcomm := layer_commute (Mof F c) 0 f
    rw [opW_zero] at hcomm
    calc parityLayer (Mof F c) f
        = parityLayer (Mof F c) f * (opU (Mof F c) * opU (Mof F c)) := by rw [opU_sq, Matrix.mul_one]
      _ = parityLayer (Mof F c) f * opU (Mof F c) * opU (Mof F c) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hcomm]
  rw [hpl, cliff_conj _ _ (opU_sq _) (opU_star _) (fun P hP => opU_pauli _ P hP)]
  exact ⟨onLeft_cliff_imp _, onLeft_cliff_of _⟩

end Main

/-! ## Hadamard conjugation -/

section Had

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hc (ι : Type*) [Fintype ι] : ℂ := (((Real.sqrt 2)⁻¹ ^ Fintype.card ι : ℝ) : ℂ)

lemma H_apply (x y : BVec ι) : (hadamardAll : Op ι) x y = hc ι * (-1 : ℂ) ^ (x ⬝ᵥ y).val := rfl

lemma hc_sq : hc ι * hc ι * (2 : ℂ) ^ Fintype.card ι = 1 := by
  unfold hc
  rw [← Complex.ofReal_mul, ← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

lemma card_bvec : Fintype.card (BVec ι) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

lemma char_sum (w : BVec ι) :
    ∑ y : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ y).val = if w = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  by_cases hw : w = 0
  · rw [if_pos hw]
    subst hw
    simp only [zero_dotProduct, show (0 : ZMod 2).val = 0 from rfl, pow_zero, Finset.sum_const,
      Finset.card_univ, card_bvec, nsmul_eq_mul, mul_one]
    push_cast; ring
  · rw [if_neg hw]
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    have hj1 : w j = 1 := by rcases zcases (w j) with h | h; exact absurd h hj; exact h
    set ej : BVec ι := Pi.single j 1
    have hshift : ∑ y : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ y).val = ∑ y : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ (y + ej)).val :=
      (Equiv.sum_comp (Equiv.addRight ej) (fun y => (-1 : ℂ) ^ (w ⬝ᵥ y).val)).symm
    have hflip : ∀ y : BVec ι, (-1 : ℂ) ^ (w ⬝ᵥ (y + ej)).val = -((-1 : ℂ) ^ (w ⬝ᵥ y).val) := by
      intro y
      rw [dotProduct_add, neg_one_pow_add]
      have : w ⬝ᵥ ej = 1 := by simp [ej, dotProduct_single, hj1]
      rw [this, show (1 : ZMod 2).val = 1 from rfl, pow_one]; ring
    rw [Finset.sum_congr rfl (fun y _ => hflip y), Finset.sum_neg_distrib] at hshift
    linear_combination hshift / 2

lemma add_eq_zero_iff' (x y : BVec ι) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + y + y := by rw [add_assoc, addself, add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl; exact addself x

lemma dot_add_left' (x z y : BVec ι) :
    (-1 : ℂ) ^ (x ⬝ᵥ y).val * (-1 : ℂ) ^ (y ⬝ᵥ z).val = (-1 : ℂ) ^ ((x + z) ⬝ᵥ y).val := by
  rw [add_dotProduct, neg_one_pow_add, dotProduct_comm y z]

lemma H_sq : (hadamardAll : Op ι) * hadamardAll = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [H_apply]
  have : ∀ y, hc ι * (-1 : ℂ) ^ (x ⬝ᵥ y).val * (hc ι * (-1 : ℂ) ^ (y ⬝ᵥ z).val) =
      hc ι * hc ι * (-1 : ℂ) ^ ((x + z) ⬝ᵥ y).val := by
    intro y; rw [← dot_add_left']; ring
  rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, char_sum]
  by_cases h : x = z
  · subst h; rw [if_pos (addself x), if_pos rfl, hc_sq]
  · have h' : ¬ x + z = 0 := by
      intro h''; apply h
      have := congrArg (· + z) h''; simp only [add_assoc, addself, add_zero, zero_add] at this
      exact this
    rw [if_neg h', if_neg h, mul_zero]

lemma H_star : star (hadamardAll : Op ι) = hadamardAll := by
  ext x y
  rw [Matrix.star_apply, H_apply, H_apply, dotProduct_comm]
  simp only [hc, star_mul', Complex.star_def, Complex.conj_ofReal, map_pow, map_neg, map_one]

lemma H_X (a : BVec ι) : (hadamardAll : Op ι) * pauliX a * hadamardAll = pauliZ a := by
  ext x z
  rw [Matrix.mul_apply]
  have hXH : ∀ y, ((hadamardAll : Op ι) * pauliX a) x y = hc ι * (-1 : ℂ) ^ (x ⬝ᵥ (y + a)).val := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single (y + a)]
    · simp [pauliX, H_apply]
    · intro w _ hw; simp [pauliX, hw]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp only [hXH, H_apply]
  have : ∀ y, hc ι * (-1 : ℂ) ^ (x ⬝ᵥ (y + a)).val * (hc ι * (-1 : ℂ) ^ (y ⬝ᵥ z).val) =
      hc ι * hc ι * (-1 : ℂ) ^ (x ⬝ᵥ a).val * (-1 : ℂ) ^ ((x + z) ⬝ᵥ y).val := by
    intro y
    rw [← dot_add_left', dotProduct_add, neg_one_pow_add]; ring
  rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, char_sum]
  unfold pauliZ
  rw [Matrix.diagonal_apply]
  by_cases h : x = z
  · subst h; rw [if_pos (addself x), if_pos rfl, dotProduct_comm]
    have := hc_sq (ι := ι); linear_combination ((-1 : ℂ) ^ (a ⬝ᵥ x).val) * this
  · have h' : ¬ x + z = 0 := by
      intro h''; apply h
      have := congrArg (· + z) h''; simp only [add_assoc, addself, add_zero, zero_add] at this
      exact this
    rw [if_neg h', if_neg h, mul_zero]

lemma H_Z (b : BVec ι) : (hadamardAll : Op ι) * pauliZ b * hadamardAll = pauliX b := by
  ext x z
  unfold pauliZ
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, H_apply]
  have : ∀ y, hc ι * (-1 : ℂ) ^ (x ⬝ᵥ y).val * (-1 : ℂ) ^ (b ⬝ᵥ y).val * (hc ι * (-1 : ℂ) ^ (y ⬝ᵥ z).val) =
      hc ι * hc ι * (-1 : ℂ) ^ ((x + b + z) ⬝ᵥ y).val := by
    intro y
    rw [add_dotProduct, add_dotProduct, neg_one_pow_add, neg_one_pow_add, dotProduct_comm y z]; ring
  rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, char_sum]
  unfold pauliX
  rw [Matrix.of_apply]
  have key : x + b + z = 0 ↔ x = z + b := by
    rw [add_eq_zero_iff']
    constructor
    · intro h; rw [← h, add_assoc, addself, add_zero]
    · intro h; rw [h, add_assoc, addself, add_zero]
  by_cases h : x = z + b
  · rw [if_pos (key.mpr h), if_pos h, hc_sq]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h, mul_zero]

end Had

section Had2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma neg_one_pow_I (v : ℕ) : (-1 : ℂ) ^ v = I ^ (2 * v) := by
  rw [pow_mul, I_sq]

lemma ZX_comm (a b : BVec ι) :
    pauliZ a * pauliX b = ((-1 : ℂ) ^ (a ⬝ᵥ b).val) • (pauliX b * pauliZ a) := by
  ext x z
  unfold pauliZ pauliX
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
  simp only [Matrix.of_apply, smul_eq_mul]
  by_cases h : x = z + b
  · rw [if_pos h, h, dotProduct_add, neg_one_pow_add]; ring
  · rw [if_neg h]; ring

lemma H_pauli (P : Op ι) (hP : P ∈ (pauliGroupSet : Set (Op ι))) :
    (hadamardAll : Op ι) * P * hadamardAll ∈ (pauliGroupSet : Set (Op ι)) := by
  obtain ⟨a, b, k, rfl⟩ := hP
  refine ⟨b, a, k + 2 * (a ⬝ᵥ b).val, ?_⟩
  have h1 : (hadamardAll : Op ι) * pauliXZ a b * hadamardAll =
      (hadamardAll * pauliX a * hadamardAll) * (hadamardAll * pauliZ b * hadamardAll) := by
    unfold pauliXZ
    calc (hadamardAll : Op ι) * (pauliX a * pauliZ b) * hadamardAll
        = hadamardAll * pauliX a * (hadamardAll * hadamardAll) * pauliZ b * hadamardAll := by
          rw [H_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, h1, H_X, H_Z, ZX_comm, neg_one_pow_I, smul_smul, ← pow_add]
  rfl

lemma H_perm (A B : Matrix ι ι (ZMod 2)) (hAB : Aᵀ * B = 1) (hBA : B * Aᵀ = 1) :
    (hadamardAll : Op ι) * permOp (fun x => A *ᵥ x) * hadamardAll = permOp (fun x => B *ᵥ x) := by
  ext x z
  rw [Matrix.mul_apply]
  have hHP : ∀ w, ((hadamardAll : Op ι) * permOp (fun x => A *ᵥ x)) x w = hc ι * (-1 : ℂ) ^ (x ⬝ᵥ (A *ᵥ w)).val := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (A *ᵥ w)]
    · simp [permOp, H_apply]
    · intro y _ hy; simp [permOp, hy]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp only [hHP, H_apply]
  have : ∀ w, hc ι * (-1 : ℂ) ^ (x ⬝ᵥ (A *ᵥ w)).val * (hc ι * (-1 : ℂ) ^ (w ⬝ᵥ z).val) =
      hc ι * hc ι * (-1 : ℂ) ^ ((Aᵀ *ᵥ x + z) ⬝ᵥ w).val := by
    intro w
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, add_dotProduct, neg_one_pow_add,
      dotProduct_comm w z]; ring
  rw [Finset.sum_congr rfl (fun w _ => this w), ← Finset.mul_sum, char_sum]
  simp only [permOp, Matrix.of_apply]
  have key : Aᵀ *ᵥ x + z = 0 ↔ x = B *ᵥ z := by
    rw [add_eq_zero_iff']
    constructor
    · intro h; rw [← h, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    · intro h; rw [h, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  by_cases h : x = B *ᵥ z
  · rw [if_pos (key.mpr h), if_pos h, hc_sq]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h, mul_zero]

def tp (C : CSSCode ι) : CSSCode ι := ⟨C.SZ, C.SX⟩

lemma valid_tp (C : CSSCode ι) (h : C.IsValid) : (tp C).IsValid := by
  intro z hz x hx
  show x ⬝ᵥ z = 0
  have := h hx z hz
  rw [dotProduct_comm]; exact this

lemma mem_codeSpace_op (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  unfold codeSpace
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero]

lemma H_maps (C : CSSCode ι) (ψ : Vec ι) (hψ : ψ ∈ codeSpace C) :
    (hadamardAll : Op ι) *ᵥ ψ ∈ codeSpace (tp C) := by
  rw [mem_codeSpace_op] at hψ ⊢
  obtain ⟨hX, hZ⟩ := hψ
  have hXH : ∀ g : BVec ι, pauliX g * hadamardAll = hadamardAll * pauliZ g := by
    intro g
    rw [← H_Z g]
    simp only [Matrix.mul_assoc, H_sq, Matrix.mul_one]
  have hZH : ∀ g : BVec ι, pauliZ g * hadamardAll = hadamardAll * pauliX g := by
    intro g
    rw [← H_X g]
    simp only [Matrix.mul_assoc, H_sq, Matrix.mul_one]
  constructor
  · intro g hg
    rw [Matrix.mulVec_mulVec, hXH, ← Matrix.mulVec_mulVec, hZ g hg]
  · intro h hh
    rw [Matrix.mulVec_mulVec, hZH, ← Matrix.mulVec_mulVec, hX h hh]

lemma HH (ψ : Vec ι) : (hadamardAll : Op ι) *ᵥ ((hadamardAll : Op ι) *ᵥ ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, H_sq, Matrix.one_mulVec]

lemma code_H (C : CSSCode ι) :
    (codeSpace C).map (hadamardAll : Op ι).mulVecLin = codeSpace (tp C) := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩; exact H_maps C ψ hψ
  · intro hφ
    have := H_maps (tp C) φ hφ
    exact ⟨_, this, by rw [Matrix.mulVecLin_apply, HH]⟩

lemma reindex_H {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    reindexOp e (hadamardAll : Op ι) = hadamardAll := by
  ext x y
  simp only [reindexOp, Matrix.of_apply, H_apply]
  rw [dot_re]
  unfold hc
  rw [Fintype.card_congr e]

end Had2

/-! ## The X-basis case -/

section XPart

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

lemma opW_matE {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) : opW M N = permOp (fun x => matE M N *ᵥ x) := by
  rw [opW_perm]
  congr 1
  funext x
  have h13 := (eq_11_12 (triv σ) (triv κ) (triv_valid σ) (triv_valid κ) M N).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [Function.comp_apply, ← GR.joinVec_parts x, h13]
  unfold uMap vMap
  simp only [seed_join, ker_join]
  congr 1 <;> simp only [add_comm]

lemma H_opW {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) :
    (hadamardAll : Op (σ ⊕ κ)) * opW M N * hadamardAll = opWrev M N := by
  have h12 := (eq_11_12 (triv σ) (triv κ) (triv_valid σ) (triv_valid κ) M N).2.2.2.2.2.2.2.2.2.2.2.1
  have hAB : (matE M N)ᵀ * matEinvT M N = 1 := by
    have := congrArg Matrix.transpose h12
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have hBA : matEinvT M N * (matE M N)ᵀ = 1 := mul_eq_one_comm.mp hAB
  rw [opW_matE, H_perm _ _ hAB hBA]
  rfl

theorem xpart (Q : CSSCode ι) (hQ : Q.IsValid) (F : σ → Finset ι) (c : σ → ι)
    (hc : ∀ i, c i ∈ F i ∧ ∀ j, j ≠ i → c i ∉ F j) (f : BVec σ → ℝ)
    (hP : PreservesCode Q (xDiagPhase fun x => f fun i => parity (F i) x)) :
      ∃ e : ι ≃ σ ⊕ {j : ι // j ∉ Set.range c}, (∀ i, e (c i) = Sum.inl i) ∧
      ∃ (M : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2))
        (N : Matrix {j : ι // j ∉ Set.range c} σ (ZMod 2))
        (S : CSSCode σ) (K : CSSCode {j : ι // j ∉ Set.range c}),
        S.IsValid ∧ K.IsValid ∧ (∀ i, (F i).map e.toEmbedding = setF M i) ∧
        codeSpace (Q.reindex e) = (codeSpace (S.prod K)).map (opWrev M N).mulVecLin ∧
        PreservesCode S (xDiagPhase f) ∧
        reindexOp e (xDiagPhase fun x => f fun i => parity (F i) x) =
          xDiagPhase (fun x => f (parities M x)) ∧
        (IsCliffordOp (xDiagPhase fun x => f fun i => parity (F i) x) ↔
          IsCliffordOp (xDiagPhase f)) := by
  have hQT : (tp Q).IsValid := valid_tp Q hQ
  have hPT : PreservesCode (tp Q) (diagPhase fun x => f fun i => parity (F i) x) := by
    intro φ hφ
    have h1 := H_maps (tp Q) φ hφ
    have h2 := hP _ h1
    unfold xDiagPhase at h2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, HH] at h2
    have h3 := H_maps Q _ h2
    rw [HH] at h3
    exact h3
  obtain ⟨e, he, M, N, S', K', hS', hK', hF, hcode, hpres, hD, -, hcl⟩ :=
    zpart (tp Q) hQT F c hc f hPT
  refine ⟨e, he, M, N, tp S', tp K', valid_tp S' hS', valid_tp K' hK', hF, ?_, ?_, ?_, ?_⟩
  · have h1 : Q.reindex e = tp ((tp Q).reindex e) := rfl
    have h2 : (tp S').prod (tp K') = tp (S'.prod K') := rfl
    have hW : (hadamardAll : Op (σ ⊕ {j : ι // j ∉ Set.range c})) * opW M N =
        opWrev M N * hadamardAll := by
      rw [← H_opW, Matrix.mul_assoc _ hadamardAll hadamardAll, H_sq, Matrix.mul_one]
    rw [h1, ← code_H, hcode, h2, ← code_H]
    unfold coupledSpace
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
      ← Matrix.mulVecLin_mul, hW]
  · intro ψ hψ
    have h1 := H_maps (tp S') ψ hψ
    have h2 := hpres _ h1
    have h3 := H_maps S' _ h2
    unfold xDiagPhase
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h3
  · unfold xDiagPhase
    rw [reindexOp_mul, reindexOp_mul, reindex_H, hD]
    rfl
  · unfold xDiagPhase
    rw [cliff_conj _ _ H_sq H_star (fun P hP => H_pauli P hP),
      cliff_conj _ _ H_sq H_star (fun P hP => H_pauli P hP)]
    exact hcl

end XPart

end ConvAux

open ConvAux in
theorem solution {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (Q : CSSCode ι) (hQ : Q.IsValid) (F : σ → Finset ι) (c : σ → ι)
    (hc : ∀ i, c i ∈ F i ∧ ∀ j, j ≠ i → c i ∉ F j) (f : BVec σ → ℝ) :
    (PreservesCode Q (diagPhase fun x => f fun i => parity (F i) x) →
      ∃ e : ι ≃ σ ⊕ {j : ι // j ∉ Set.range c}, (∀ i, e (c i) = Sum.inl i) ∧
      ∃ (M : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2))
        (N : Matrix {j : ι // j ∉ Set.range c} σ (ZMod 2))
        (S : CSSCode σ) (K : CSSCode {j : ι // j ∉ Set.range c}),
        S.IsValid ∧ K.IsValid ∧ (∀ i, (F i).map e.toEmbedding = setF M i) ∧
        codeSpace (Q.reindex e) = coupledSpace S K M N ∧
        PreservesCode S (diagPhase f) ∧
        reindexOp e (diagPhase fun x => f fun i => parity (F i) x) = parityLayer M f ∧
        parityLayer M f * opW M N = opW M N * onLeft (diagPhase f) ∧
        (IsCliffordOp (diagPhase fun x => f fun i => parity (F i) x) ↔
          IsCliffordOp (diagPhase f))) ∧
    (PreservesCode Q (xDiagPhase fun x => f fun i => parity (F i) x) →
      ∃ e : ι ≃ σ ⊕ {j : ι // j ∉ Set.range c}, (∀ i, e (c i) = Sum.inl i) ∧
      ∃ (M : Matrix σ {j : ι // j ∉ Set.range c} (ZMod 2))
        (N : Matrix {j : ι // j ∉ Set.range c} σ (ZMod 2))
        (S : CSSCode σ) (K : CSSCode {j : ι // j ∉ Set.range c}),
        S.IsValid ∧ K.IsValid ∧ (∀ i, (F i).map e.toEmbedding = setF M i) ∧
        codeSpace (Q.reindex e) = (codeSpace (S.prod K)).map (opWrev M N).mulVecLin ∧
        PreservesCode S (xDiagPhase f) ∧
        reindexOp e (xDiagPhase fun x => f fun i => parity (F i) x) =
          xDiagPhase (fun x => f (parities M x)) ∧
        (IsCliffordOp (xDiagPhase fun x => f fun i => parity (F i) x) ↔
          IsCliffordOp (xDiagPhase f))) :=
  ⟨fun hP => zpart Q hQ F c hc f hP, fun hP => xpart Q hQ F c hc f hP⟩
