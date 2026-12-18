-- Prove2me | solution 1 for DepthOneCSS.q37_weight
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:58:52.105238+00:00
-- url     : https://prove2.me/submissions/8b03c9c3-8c77-46ab-b035-4d47337238df

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37
import Theorems.hex_d1.hex_27.Thm_DepthOneCSS_q37_distance
import Theorems.hex_b7.hex_47.Thm_DepthOneCSS_q37_dpart
import Theorems.hex_33.hex_bd.Thm_DepthOneCSS_eq_a5
import Theorems.hex_45.hex_ef.Thm_DepthOneCSS_eq_11_12
import Theorems.hex_30.hex_e7.Thm_DepthOneCSS_seed_support
import Theorems.hex_49.hex_c6.Thm_DepthOneCSS_ghz37_distance
import Theorems.hex_93.hex_7e.Thm_DepthOneCSS_correctable
import Theorems.hex_40.hex_2e.Thm_DepthOneCSS_qrm15_props

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Matrix Complex

open DepthOneCSS

namespace GhzRe

/-- The seed qubit whose set `F_i` contains kernel qubit `q` (index `q` is qubit `16 + q`). -/
def seedOf : Fin 22 → Fin 15 :=
  ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14]

lemma ghzM_eq : ∀ i q, ghzM i q = if i = seedOf q then 1 else 0 := by
  unfold ghzM seedOf
  simp only [Matrix.of_apply]
  decide

lemma disj : SetsDisjoint ghzM := by
  intro q i j hi hj
  rw [ghzM_eq] at hi hj
  split_ifs at hi hj with h1 h2
  · rw [h1, h2]
  all_goals exact absurd ‹(0 : ZMod 2) = 1› (by decide)

lemma ghzMT_mulVec (z : BVec (Fin 15)) : ghzMᵀ *ᵥ z = fun q => z (seedOf q) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ghzM_eq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]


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

end GhzRe

namespace Q37Aux

abbrev V := BVec (Fin 37)

def vecOf (m : ℕ) : V := fun i => if m.testBit i.val then 1 else 0

def pcR : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => m % 2 + pcR k (m / 2)

lemma vecOf_xor (a b : ℕ) : vecOf (a ^^^ b) = vecOf a + vecOf b := by
  funext i
  simp only [vecOf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma vecOf_zero : vecOf 0 = 0 := by
  funext i; simp [vecOf]

lemma pcR_eq (k m : ℕ) : pcR k m = ∑ i : Fin k, (if m.testBit i.val then 1 else 0) := by
  induction k generalizing m with
  | zero => simp [pcR]
  | succ k ih =>
    rw [pcR, ih, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.testBit_succ]

lemma wt_vecOf (m : ℕ) : wt (vecOf m) = pcR 37 m := by
  rw [pcR_eq]
  unfold wt supp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold vecOf
  cases m.testBit i.val <;> simp

lemma dot_vecOf (a b : ℕ) : vecOf a ⬝ᵥ vecOf b = ((pcR 37 (a &&& b) : ℕ) : ZMod 2) := by
  rw [pcR_eq]
  unfold dotProduct vecOf
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_land]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma natCast_zmod2_eq_one (n : ℕ) : ((n : ℕ) : ZMod 2) = 1 ↔ n % 2 = 1 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

def XL : List ℕ := [393216, 4294968320, 8589936640, 17179873280, 68719493120, 1179654, 2129929, 33620001, 117440528, 142606416, 3221226240, 34896617600, 276299840, 35458654464, 12885246128, 21485324806, 2215797824, 705960192]
def ZL : List ℕ := [6, 32776, 65568, 4718592, 268959744, 142607104, 167772208, 2684363008, 3305111552, 20979920, 68550736, 94404672, 103809027, 5368718976, 34946973697, 42949675904, 53150224896, 106300457088]
def XbarN : ℕ := 2162806
def ZbarN : ℕ := 1610711425

def getN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

lemma mem_perp_iff (Y : Submodule (ZMod 2) V) (v : V) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ y ∈ S, y ⬝ᵥ v = 0 := by
  constructor
  · intro h y hy
    exact h y (Submodule.subset_span hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy =>
      show (x + y) ⬝ᵥ v = 0
      rw [add_dotProduct]
      rw [show x ⬝ᵥ v = 0 from hx, show y ⬝ᵥ v = 0 from hy, add_zero]
    | smul a x _ hx =>
      show (a • x) ⬝ᵥ v = 0
      rw [smul_dotProduct, show x ⬝ᵥ v = 0 from hx, smul_zero]


lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide


lemma dot_zero_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 0) : vecOf a ⬝ᵥ vecOf b = 0 := by
  rw [dot_vecOf, ← ZMod.natCast_mod, h]; rfl

lemma dot_one_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 1) : vecOf a ⬝ᵥ vecOf b = 1 := by
  rw [dot_vecOf, natCast_zmod2_eq_one]; exact h

def xc (k : Fin 18) : V := vecOf (getN XL k)
def zc (k : Fin 18) : V := vecOf (getN ZL k)

lemma xlist : q37XChecks.map lab = List.ofFn xc := by decide +kernel
lemma zlist : q37ZChecks.map lab = List.ofFn zc := by decide +kernel

lemma SX_eq : q37.SX = Submodule.span (ZMod 2) (Set.range xc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37XChecks.map lab} = _
  rw [xlist]
  congr 1
  ext v
  exact List.mem_ofFn' xc v

lemma SZ_eq : q37.SZ = Submodule.span (ZMod 2) (Set.range zc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37ZChecks.map lab} = _
  rw [zlist]
  congr 1
  ext v
  exact List.mem_ofFn' zc v

lemma Xbar_eq : q37Xbar = vecOf XbarN := by decide +kernel
lemma Zbar_eq : q37Zbar = vecOf ZbarN := by decide +kernel

lemma mem_perp_SZ (v : V) : v ∈ perp q37.SZ ↔ ∀ k, zc k ⬝ᵥ v = 0 := by
  rw [SZ_eq, mem_perp_span]
  simp

lemma mem_perp_SX (v : V) : v ∈ perp q37.SX ↔ ∀ k, xc k ⬝ᵥ v = 0 := by
  rw [SX_eq, mem_perp_span]
  simp

lemma xc_mem (k : Fin 18) : xc k ∈ q37.SX := by
  rw [SX_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma zc_mem (k : Fin 18) : zc k ∈ q37.SZ := by
  rw [SZ_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma valid_nat : ∀ k k' : Fin 18, pcR 37 (getN ZL k &&& getN XL k') % 2 = 0 := by decide +kernel

lemma q37_valid : q37.IsValid := by
  unfold CSSCode.IsValid
  rw [SX_eq, Submodule.span_le]
  rintro _ ⟨k', rfl⟩
  rw [SetLike.mem_coe, mem_perp_SZ]
  intro k
  exact dot_zero_of _ _ (valid_nat k k')

lemma Xbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN ZL k &&& XbarN) % 2 = 0 := by decide +kernel
lemma Zbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN XL k &&& ZbarN) % 2 = 0 := by decide +kernel
lemma XZ_nat : pcR 37 (XbarN &&& ZbarN) % 2 = 1 := by decide +kernel

lemma Xbar_perp : q37Xbar ∈ perp q37.SZ := by
  rw [mem_perp_SZ, Xbar_eq]; intro k; exact dot_zero_of _ _ (Xbar_perp_nat k)

lemma Zbar_perp : q37Zbar ∈ perp q37.SX := by
  rw [mem_perp_SX, Zbar_eq]; intro k; exact dot_zero_of _ _ (Zbar_perp_nat k)

lemma XZ_dot : q37Xbar ⬝ᵥ q37Zbar = 1 := by
  rw [Xbar_eq, Zbar_eq]; exact dot_one_of _ _ XZ_nat


lemma perpSZ_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN ZL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SZ := by
  rw [mem_perp_SZ]; intro k; exact dot_zero_of _ _ (h k)

lemma perpSX_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN XL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SX := by
  rw [mem_perp_SX]; intro k; exact dot_zero_of _ _ (h k)


lemma Xbar_notin : q37Xbar ∉ q37.SX := by
  intro h
  have : q37Xbar ⬝ᵥ q37Zbar = 0 := (mem_perp_iff _ _).mp Zbar_perp q37Xbar h
  rw [XZ_dot] at this
  exact absurd this (by decide)

lemma Zbar_notin : q37Zbar ∉ q37.SZ := by
  intro h
  have : q37Zbar ⬝ᵥ q37Xbar = 0 := (mem_perp_iff _ _).mp Xbar_perp q37Zbar h
  rw [dotProduct_comm, XZ_dot] at this
  exact absurd this (by decide)

lemma Xbar_LX : q37Xbar ∈ q37.LX := ⟨Xbar_perp, Xbar_notin⟩
lemma Zbar_LZ : q37Zbar ∈ q37.LZ := ⟨Zbar_perp, Zbar_notin⟩

def xorSel (N : ℕ → ℕ) (κ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => xorSel N κ k ^^^ (if κ.testBit k then N k else 0)

lemma xorSel_mem (N : ℕ → ℕ) (κ : ℕ) (Y : Submodule (ZMod 2) V) (K : ℕ)
    (hN : ∀ k < K, vecOf (N k) ∈ Y) : ∀ k ≤ K, vecOf (xorSel N κ k) ∈ Y := by
  intro k
  induction k with
  | zero => intro _; rw [xorSel, vecOf_zero]; exact Y.zero_mem
  | succ k ih =>
    intro hk
    rw [xorSel, vecOf_xor]
    apply Y.add_mem (ih (by omega))
    split_ifs
    · exact hN k (by omega)
    · rw [vecOf_zero]; exact Y.zero_mem


lemma xN_mem : ∀ k < 18, vecOf (getN XL k) ∈ q37.SX := fun k hk => xc_mem ⟨k, hk⟩
lemma zN_mem : ∀ k < 18, vecOf (getN ZL k) ∈ q37.SZ := fun k hk => zc_mem ⟨k, hk⟩
def enumOK (N : ℕ → ℕ) (chk : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => chk acc
  | _+1, 0, acc => chk acc
  | k+1, t+1, acc => enumOK N chk k (t+1) acc && enumOK N chk k t (acc ^^^ N k)

lemma enumOK_sound (N : ℕ → ℕ) (chk : ℕ → Bool) : ∀ (k t acc : ℕ), enumOK N chk k t acc = true →
    ∀ S : Finset ℕ, S ⊆ Finset.range k → S.card ≤ t →
      ∃ m, vecOf m = vecOf acc + ∑ i ∈ S, vecOf (N i) ∧ chk m = true := by
  intro k
  induction k with
  | zero =>
    intro t acc h S hS _
    have : S = ∅ := by
      rw [Finset.range_zero] at hS; exact Finset.subset_empty.mp hS
    subst this
    exact ⟨acc, by simp, by simpa [enumOK] using h⟩
  | succ k ih =>
    intro t acc h S hS hc
    cases t with
    | zero =>
      have : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      subst this
      exact ⟨acc, by simp, by simpa [enumOK] using h⟩
    | succ t =>
      simp only [enumOK, Bool.and_eq_true] at h
      by_cases hk : k ∈ S
      · have hS' : S.erase k ⊆ Finset.range k := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have := hS hx1.2
          rw [Finset.mem_range] at this ⊢
          have : x ≠ k := hx1.1
          omega
        have hc' : (S.erase k).card ≤ t := by
          rw [Finset.card_erase_of_mem hk]; omega
        obtain ⟨m, hm, hchk⟩ := ih t (acc ^^^ N k) h.2 (S.erase k) hS' hc'
        refine ⟨m, ?_, hchk⟩
        rw [hm, vecOf_xor, ← Finset.add_sum_erase S _ hk]
        abel
      · have hS' : S ⊆ Finset.range k := by
          intro x hx
          have := hS hx
          rw [Finset.mem_range] at this ⊢
          have : x ≠ k := fun h => hk (h ▸ hx)
          omega
        exact ih (t+1) acc h.1 S hS' hc


/-! ## The code space of `Q37` -/

lemma perpSZ_eq : perp q37.SZ = q37.SX ⊔ Submodule.span (ZMod 2) {q37Xbar} := by
  have hle : q37.SX ⊔ Submodule.span (ZMod 2) {q37Xbar} ≤ perp q37.SZ := by
    apply sup_le q37_valid
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Xbar_perp
  have hinf : q37.SX ⊓ Submodule.span (ZMod 2) {q37Xbar} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    obtain ⟨hx1, c, rfl⟩ := hx
    rw [Submodule.mem_bot]
    rcases zmod2_cases c with h | h
    · rw [h, zero_smul]
    · rw [h, one_smul] at hx1; exact absurd hx1 Xbar_notin
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq q37.SX (Submodule.span (ZMod 2) {q37Xbar})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton] at h1
  · have hk := q37_distance.2.1
    unfold CSSCode.numLogical at hk
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    omega
  · intro h; apply Xbar_notin; rw [h]; exact q37.SX.zero_mem

lemma perpSZ_cases (x : V) (hx : x ∈ perp q37.SZ) : x ∈ q37.SX ∨ x - q37Xbar ∈ q37.SX := by
  rw [perpSZ_eq, Submodule.mem_sup] at hx
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  rw [Submodule.mem_span_singleton] at ht
  obtain ⟨c, rfl⟩ := ht
  rcases zmod2_cases c with h | h
  · left; rw [h, zero_smul, add_zero]; exact hs
  · right; rw [h, one_smul, add_sub_cancel_right]; exact hs

lemma add_self_V (g : V) : g + g = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (g i) with h' | h' <;> rw [h'] <;> rfl

lemma mulVec_pauliX (g : V) (ψ : Vec (Fin 37)) : pauliX g *ᵥ ψ = fun x => ψ (x + g) := by
  funext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x + g)]
  · simp [pauliX, add_assoc, add_self_V]
  · intro y _ hy
    simp only [pauliX, Matrix.of_apply]
    rw [if_neg]; · simp
    intro h; apply hy; rw [h, add_assoc, add_self_V, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mulVec_pauliZ (h : V) (ψ : Vec (Fin 37)) :
    pauliZ h *ᵥ ψ = fun x => (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  funext x; unfold pauliZ; rw [Matrix.mulVec_diagonal]

lemma mem_codeSpace (ψ : Vec (Fin 37)) : ψ ∈ codeSpace q37 ↔
    (∀ g ∈ q37.SX, ∀ x, ψ (x + g) = ψ x) ∧
      (∀ h ∈ q37.SZ, ∀ x, (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x = ψ x) := by
  unfold codeSpace
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero, mulVec_pauliX, mulVec_pauliZ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg x => congrFun (h1 g hg) x, fun h hh x => congrFun (h2 h hh) x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun g hg => funext (h1 g hg), fun h hh => funext (h2 h hh)⟩

/-- The logical basis state `|μ̄⟩` of `Q37`. -/
noncomputable def ls (μ : ZMod 2) : Vec (Fin 37) := logicalState q37 (fun _ : Fin 1 => q37Xbar) (fun _ => μ)

open Classical in
lemma ls_apply (μ : ZMod 2) (x : V) : ls μ x = if x - μ • q37Xbar ∈ q37.SX then 1 else 0 := by
  unfold ls logicalState
  simp only [Fin.sum_univ_one]

lemma ls_mem (μ : ZMod 2) : ls μ ∈ codeSpace q37 := by
  rw [mem_codeSpace]
  constructor
  · intro g hg x
    rw [ls_apply, ls_apply]
    congr 1
    apply propext
    have : x + g - μ • q37Xbar = (x - μ • q37Xbar) + g := by abel
    rw [this]
    exact ⟨fun h => by have := q37.SX.sub_mem h hg; rwa [add_sub_cancel_right] at this,
      fun h => q37.SX.add_mem h hg⟩
  · intro h hh x
    rw [ls_apply]
    split_ifs with hx
    · have hxp : x ∈ perp q37.SZ := by
        have : x = (x - μ • q37Xbar) + μ • q37Xbar := by abel
        rw [this]
        exact (perp q37.SZ).add_mem (q37_valid hx) ((perp q37.SZ).smul_mem _ Xbar_perp)
      have : h ⬝ᵥ x = 0 := hxp h hh
      rw [this]; simp
    · simp

lemma memSX_iff (v : V) : v ∈ q37.SX ↔ (∀ k, zc k ⬝ᵥ v = 0) ∧ v ⬝ᵥ q37Zbar = 0 := by
  rw [← mem_perp_SZ]
  constructor
  · intro h; exact ⟨q37_valid h, (mem_perp_iff _ _).mp Zbar_perp v h⟩
  · rintro ⟨h1, h2⟩
    rcases perpSZ_cases v h1 with h | h
    · exact h
    · exfalso
      have h3 : (v - q37Xbar) ⬝ᵥ q37Zbar = 0 := (mem_perp_iff _ _).mp Zbar_perp _ h
      rw [sub_dotProduct, h2, XZ_dot] at h3
      exact absurd h3 (by decide)

lemma perp_perp' (Y : Submodule (ZMod 2) V) : perp (perp Y) = Y := by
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

lemma memSZ_iff (v : V) : v ∈ q37.SZ ↔ v ∈ perp q37.SX ∧ q37Xbar ⬝ᵥ v = 0 := by
  rw [← perp_perp' q37.SZ, perpSZ_eq]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy),
      h q37Xbar (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
  · rintro ⟨h1, h2⟩ y hy
    rw [Submodule.mem_sup] at hy
    obtain ⟨s, hs, t, ht, rfl⟩ := hy
    rw [Submodule.mem_span_singleton] at ht
    obtain ⟨c, rfl⟩ := ht
    show (s + c • q37Xbar) ⬝ᵥ v = 0
    rw [add_dotProduct, show s ⬝ᵥ v = 0 from h1 s hs, smul_dotProduct, h2, smul_zero, add_zero]

lemma dot_vanish (b : V) (w : ℕ) (hb : ∀ q, b q ≠ 0 → w.testBit q.val = false) :
    b ⬝ᵥ vecOf w = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro q _
  by_cases h : b q = 0
  · rw [h, zero_mul]
  · simp [vecOf, hb q h]

lemma X_of_cert (a : V) (ha : a ∈ perp q37.SZ) (κ : ℕ)
    (hc : ∀ q, a q ≠ 0 → (xorSel (getN ZL) κ 18 ^^^ ZbarN).testBit q.val = false) : a ∈ q37.SX := by
  rw [memSX_iff]
  refine ⟨(mem_perp_SZ a).mp ha, ?_⟩
  have hz : vecOf (xorSel (getN ZL) κ 18) ∈ q37.SZ := xorSel_mem _ _ _ 18 zN_mem 18 le_rfl
  have h1 : vecOf (xorSel (getN ZL) κ 18) ⬝ᵥ a = 0 := ha _ hz
  have h2 := dot_vanish a _ hc
  rw [vecOf_xor, dotProduct_add, dotProduct_comm, h1, zero_add, ← Zbar_eq] at h2
  exact h2

lemma Z_of_cert (b : V) (hb : b ∈ perp q37.SX) (κ : ℕ)
    (hc : ∀ q, b q ≠ 0 → (xorSel (getN XL) κ 18 ^^^ XbarN).testBit q.val = false) : b ∈ q37.SZ := by
  rw [memSZ_iff]
  refine ⟨hb, ?_⟩
  have hx : vecOf (xorSel (getN XL) κ 18) ∈ q37.SX := xorSel_mem _ _ _ 18 xN_mem 18 le_rfl
  have h1 : vecOf (xorSel (getN XL) κ 18) ⬝ᵥ b = 0 := hb _ hx
  have h2 := dot_vanish b _ hc
  rw [vecOf_xor, dotProduct_add, dotProduct_comm, h1, zero_add, ← Xbar_eq, dotProduct_comm] at h2
  exact h2

def getN3 (t : List (List (List ℕ))) (a b c : ℕ) : ℕ := ((t.getD a []).getD b []).getD c 0


/-! ## Generic information-set machinery (sizes `a`, `b`) -/

lemma decompG {a b : ℕ} (Y : Submodule (ZMod 2) V) (I : Fin a → Fin 37) (J : Fin b → Fin 37)
    (g : Fin a → V) (y : Fin b → V)
    (hg : ∀ i, g i ∈ perp Y) (hgI : ∀ i i', g i (I i') = if i = i' then 1 else 0)
    (hy : ∀ j, y j ∈ Y) (hyJ : ∀ j j', y j (J j') = if j = j' then 1 else 0)
    (hcov : ∀ l, (∃ i, I i = l) ∨ (∃ j, J j = l))
    (v : V) (hv : v ∈ perp Y) : v = ∑ i, v (I i) • g i := by
  set w := v - ∑ i, v (I i) • g i with hwdef
  have hw : w ∈ perp Y := by
    apply Submodule.sub_mem _ hv
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg i)
  have hwI : ∀ i', w (I i') = 0 := by
    intro i'
    rw [hwdef, Pi.sub_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hgI, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hwJ : ∀ j, w (J j) = 0 := by
    intro j
    have h0 : y j ⬝ᵥ w = 0 := hw (y j) (hy j)
    have h1 : y j ⬝ᵥ w = w (J j) := by
      unfold dotProduct
      rw [Finset.sum_eq_single (J j)]
      · rw [hyJ, if_pos rfl, one_mul]
      · intro l _ hl
        rcases hcov l with ⟨i, rfl⟩ | ⟨j', rfl⟩
        · rw [hwI, mul_zero]
        · have : j ≠ j' := fun h => hl (h ▸ rfl)
          rw [hyJ, if_neg this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← h1, h0]
  have hw0 : w = 0 := by
    funext l
    rcases hcov l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hwI i
    · exact hwJ j
  exact (sub_eq_zero.mp hw0)

lemma sum_supportG {a : ℕ} (v : V) (I : Fin a → Fin 37) (g : Fin a → V) :
    ∑ i, v (I i) • g i = ∑ i ∈ univ.filter (fun i => v (I i) ≠ 0), g i := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases zmod2_cases (v (I i)) with h | h <;> simp [h]

lemma card_two_setsG {a : ℕ} (v : V) (I1 I2 : Fin a → Fin 37) (h1 : Function.Injective I1)
    (h2 : Function.Injective I2) (s : ℕ)
    (hov : (univ.filter fun l => (∃ i, I1 i = l) ∧ (∃ i, I2 i = l)).card ≤ s) :
    (univ.filter (fun i => v (I1 i) ≠ 0)).card + (univ.filter (fun i => v (I2 i) ≠ 0)).card ≤
      wt v + s := by
  set A := (univ.filter (fun i => v (I1 i) ≠ 0)).image I1
  set B := (univ.filter (fun i => v (I2 i) ≠ 0)).image I2
  have hA : A.card = (univ.filter (fun i => v (I1 i) ≠ 0)).card :=
    Finset.card_image_of_injective _ h1
  have hB : B.card = (univ.filter (fun i => v (I2 i) ≠ 0)).card :=
    Finset.card_image_of_injective _ h2
  have hAB : A ∪ B ⊆ supp v := by
    intro l hl
    unfold supp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hl with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  have hI : A ∩ B ⊆ univ.filter fun l => (∃ i, I1 i = l) ∧ (∃ i, I2 i = l) := by
    intro l hl
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hl).1
      exact ⟨i, rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hl).2
      exact ⟨i, rfl⟩
  have := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_le_card hAB
  have h4 := Finset.card_le_card hI
  unfold wt
  omega

def chkW (w U : ℕ) (m : ℕ) : Bool := !(decide (pcR 37 m ≤ w)) || decide (pcR 37 (m &&& U) % 2 = 0)

lemma chkW_spec (w U m : ℕ) (h : chkW w U m = true) :
    wt (vecOf m) ≤ w → vecOf m ⬝ᵥ vecOf U = 0 := by
  intro hw
  rw [wt_vecOf] at hw
  unfold chkW at h
  rw [decide_eq_true hw] at h
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rw [dot_vecOf, ← ZMod.natCast_mod, h]; rfl

lemma enum_vecG {a : ℕ} (gL : List ℕ) (w U t : ℕ) (h : enumOK (getN gL) (chkW w U) a t 0 = true)
    (S : Finset (Fin a)) (hS : S.card ≤ t) :
    wt (∑ i ∈ S, vecOf (getN gL i)) ≤ w → (∑ i ∈ S, vecOf (getN gL i)) ⬝ᵥ vecOf U = 0 := by
  have hsub : S.map Fin.valEmbedding ⊆ Finset.range a := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr i.isLt
  obtain ⟨m, hm, hchk⟩ := enumOK_sound (getN gL) (chkW w U) a t 0 h (S.map Fin.valEmbedding) hsub
    (by rw [Finset.card_map]; exact hS)
  rw [vecOf_zero, zero_add, Finset.sum_map] at hm
  have : (∑ i ∈ S, vecOf (getN gL i)) = vecOf m := by rw [hm]; rfl
  rw [this]
  exact chkW_spec w U m hchk

lemma low_vanish {a b : ℕ} (Y : Submodule (ZMod 2) V) (w : ℕ) (U : V)
    (I1 : Fin a → Fin 37) (J1 : Fin b → Fin 37) (g1 : Fin a → V) (y1 : Fin b → V)
    (hg1 : ∀ i, g1 i ∈ perp Y) (hgI1 : ∀ i i', g1 i (I1 i') = if i = i' then 1 else 0)
    (hy1 : ∀ j, y1 j ∈ Y) (hyJ1 : ∀ j j', y1 j (J1 j') = if j = j' then 1 else 0)
    (hcov1 : ∀ l, (∃ i, I1 i = l) ∨ (∃ j, J1 j = l))
    (I2 : Fin a → Fin 37) (J2 : Fin b → Fin 37) (g2 : Fin a → V) (y2 : Fin b → V)
    (hg2 : ∀ i, g2 i ∈ perp Y) (hgI2 : ∀ i i', g2 i (I2 i') = if i = i' then 1 else 0)
    (hy2 : ∀ j, y2 j ∈ Y) (hyJ2 : ∀ j j', y2 j (J2 j') = if j = j' then 1 else 0)
    (hcov2 : ∀ l, (∃ i, I2 i = l) ∨ (∃ j, J2 j = l))
    (hinj1 : Function.Injective I1) (hinj2 : Function.Injective I2) (s t1 t2 : ℕ)
    (hov : (univ.filter fun l => (∃ i, I1 i = l) ∧ (∃ i, I2 i = l)).card ≤ s)
    (hst : w + s < (t1 + 1) + (t2 + 1))
    (hen1 : ∀ S : Finset (Fin a), S.card ≤ t1 → wt (∑ i ∈ S, g1 i) ≤ w →
      (∑ i ∈ S, g1 i) ⬝ᵥ U = 0)
    (hen2 : ∀ S : Finset (Fin a), S.card ≤ t2 → wt (∑ i ∈ S, g2 i) ≤ w →
      (∑ i ∈ S, g2 i) ⬝ᵥ U = 0)
    (v : V) (hv : v ∈ perp Y) (hw : wt v ≤ w) : v ⬝ᵥ U = 0 := by
  have hc := card_two_setsG v I1 I2 hinj1 hinj2 s hov
  by_cases hc1 : (univ.filter (fun i => v (I1 i) ≠ 0)).card ≤ t1
  · have hd := decompG Y I1 J1 g1 y1 hg1 hgI1 hy1 hyJ1 hcov1 v hv
    rw [sum_supportG] at hd
    rw [hd] at hw ⊢
    exact hen1 _ hc1 hw
  · have hc2 : (univ.filter (fun i => v (I2 i) ≠ 0)).card ≤ t2 := by omega
    have hd := decompG Y I2 J2 g2 y2 hg2 hgI2 hy2 hyJ2 hcov2 v hv
    rw [sum_supportG] at hd
    rw [hd] at hw ⊢
    exact hen2 _ hc2 hw

lemma wt_fst_le (p : V × V) : wt p.1 ≤ CSSCode.pairWt p := by
  unfold wt CSSCode.pairWt
  apply Finset.card_le_card
  intro q hq
  unfold supp at hq; unfold pauliSupp
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, Or.inl hq.2⟩

lemma wt_snd_le (p : V × V) : wt p.2 ≤ CSSCode.pairWt p := by
  unfold wt CSSCode.pairWt
  apply Finset.card_le_card
  intro q hq
  unfold supp at hq; unfold pauliSupp
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, Or.inr hq.2⟩

def kerFst (U : V) : Submodule (ZMod 2) (V × V) where
  carrier := {p | p.1 ⬝ᵥ U = 0}
  add_mem' := by
    intro p q hp hq
    have hp' : p.1 ⬝ᵥ U = 0 := hp
    have hq' : q.1 ⬝ᵥ U = 0 := hq
    show (p.1 + q.1) ⬝ᵥ U = 0
    rw [add_dotProduct, hp', hq', add_zero]
  zero_mem' := by show (0 : V) ⬝ᵥ U = 0; simp
  smul_mem' := by
    intro c p hp
    have hp' : p.1 ⬝ᵥ U = 0 := hp
    show (c • p.1) ⬝ᵥ U = 0
    rw [smul_dotProduct, hp', smul_zero]

def kerSnd (U : V) : Submodule (ZMod 2) (V × V) where
  carrier := {p | p.2 ⬝ᵥ U = 0}
  add_mem' := by
    intro p q hp hq
    have hp' : p.2 ⬝ᵥ U = 0 := hp
    have hq' : q.2 ⬝ᵥ U = 0 := hq
    show (p.2 + q.2) ⬝ᵥ U = 0
    rw [add_dotProduct, hp', hq', add_zero]
  zero_mem' := by show (0 : V) ⬝ᵥ U = 0; simp
  smul_mem' := by
    intro c p hp
    have hp' : p.2 ⬝ᵥ U = 0 := hp
    show (c • p.2) ⬝ᵥ U = 0
    rw [smul_dotProduct, hp', smul_zero]

lemma mem_kerFst (U : V) (p : V × V) : p ∈ kerFst U ↔ p.1 ⬝ᵥ U = 0 := Iff.rfl
lemma mem_kerSnd (U : V) (p : V × V) : p ∈ kerSnd U ↔ p.2 ⬝ᵥ U = 0 := Iff.rfl

lemma gen_boundX (C : CSSCode (Fin 37)) (w : ℕ) (U : V)
    (hlow : ∀ x ∈ C.SX, wt x ≤ w → x ⬝ᵥ U = 0)
    (x0 : V) (hx0 : x0 ∈ C.SX) (hU : x0 ⬝ᵥ U ≠ 0)
    (G : Finset (V × V)) (hG : Submodule.span (ZMod 2) (G : Set (V × V)) = C.stabPairs) :
    ∃ g ∈ G, w + 1 ≤ CSSCode.pairWt g := by
  by_contra hcon
  push Not at hcon
  have hsub : Submodule.span (ZMod 2) (G : Set (V × V)) ≤ kerFst U := by
    rw [Submodule.span_le]
    intro g hg
    have hgS : g ∈ C.SX.prod C.SZ := by
      have : g ∈ Submodule.span (ZMod 2) (G : Set (V × V)) := Submodule.subset_span hg
      rw [hG] at this; exact this
    have h1 := hcon g hg
    rw [SetLike.mem_coe, mem_kerFst]
    exact hlow g.1 (Submodule.mem_prod.mp hgS).1 (by have := wt_fst_le g; omega)
  have hx : (x0, (0 : V)) ∈ Submodule.span (ZMod 2) (G : Set (V × V)) := by
    rw [hG]; exact Submodule.mem_prod.mpr ⟨hx0, C.SZ.zero_mem⟩
  have h2 : (x0, (0 : V)) ∈ kerFst U := hsub hx
  rw [mem_kerFst] at h2
  exact hU h2

lemma gen_boundZ (C : CSSCode (Fin 37)) (w : ℕ) (U : V)
    (hlow : ∀ x ∈ C.SZ, wt x ≤ w → x ⬝ᵥ U = 0)
    (x0 : V) (hx0 : x0 ∈ C.SZ) (hU : x0 ⬝ᵥ U ≠ 0)
    (G : Finset (V × V)) (hG : Submodule.span (ZMod 2) (G : Set (V × V)) = C.stabPairs) :
    ∃ g ∈ G, w + 1 ≤ CSSCode.pairWt g := by
  by_contra hcon
  push Not at hcon
  have hsub : Submodule.span (ZMod 2) (G : Set (V × V)) ≤ kerSnd U := by
    rw [Submodule.span_le]
    intro g hg
    have hgS : g ∈ C.SX.prod C.SZ := by
      have : g ∈ Submodule.span (ZMod 2) (G : Set (V × V)) := Submodule.subset_span hg
      rw [hG] at this; exact this
    have h1 := hcon g hg
    rw [SetLike.mem_coe, mem_kerSnd]
    exact hlow g.2 (Submodule.mem_prod.mp hgS).2 (by have := wt_snd_le g; omega)
  have hx : ((0 : V), x0) ∈ Submodule.span (ZMod 2) (G : Set (V × V)) := by
    rw [hG]; exact Submodule.mem_prod.mpr ⟨C.SX.zero_mem, hx0⟩
  have h2 : ((0 : V), x0) ∈ kerSnd U := hsub hx
  rw [mem_kerSnd] at h2
  exact hU h2

def QI1 : Fin 18 → Fin 37 := ![1, 4, 6, 7, 8, 14, 15, 16, 18, 19, 20, 21, 23, 29, 31, 32, 33, 34]
def QI2 : Fin 18 → Fin 37 := ![0, 2, 3, 5, 9, 10, 11, 12, 13, 17, 22, 24, 25, 26, 27, 30, 35, 36]
def QJ1 : Fin 19 → Fin 37 := ![0, 2, 3, 5, 9, 10, 11, 12, 13, 17, 22, 24, 25, 26, 27, 28, 30, 35, 36]
def QJ2 : Fin 19 → Fin 37 := ![1, 4, 6, 7, 8, 14, 15, 16, 18, 19, 20, 21, 23, 28, 29, 31, 32, 33, 34]
def Qg1L : List ℕ := [103246988806, 117440528, 35618165313, 68803497089, 84030209, 68719493120, 70028265992, 33620001, 393216, 524951040, 103248168448, 70030330369, 35509113345, 103700114433, 3305254913, 4294968320, 8589936640, 17179873280]
def Qg2L : List ℕ := [22021161409, 1310726, 22023291336, 12885246128, 30076568064, 4294968320, 8589936640, 17179873280, 11821440, 393216, 276299840, 32769310848, 26349928784, 6520046016, 142606416, 33297793280, 34908422400, 68719493120]
def Qy1L : List ℕ := [2694906305, 6, 32776, 65568, 12092226, 4833412226, 9129461888, 19336270144, 2684363008, 2696839616, 4718592, 2701656528, 37322834, 2762506640, 137920578, 268959744, 3231744064, 34906046530, 69259542658]
def Qy2L : List ℕ := [6, 167772208, 239075401, 83894441, 35534151945, 103079239721, 32776, 65568, 35484213796, 4718592, 35489063437, 35523666440, 35676758537, 272629760, 34946940937, 3305111552, 5452596777, 9714010656, 18303947273]
def QU : ℕ := 371195905
def Qx0 : ℕ := 21485324806
def Qg1c : List ℕ := [75568, 256, 216454, 16791, 224902, 16, 190972, 128, 1, 37674, 75536, 190908, 216710, 18839, 223878, 2, 4, 8]
def Qg2c : List ℕ := [148108, 33, 148172, 16384, 32805, 2, 4, 8, 241450, 1, 4096, 44069, 131596, 175913, 512, 33829, 239402, 16]
def GI1 : Fin 18 → Fin 37 := ![0, 3, 5, 6, 9, 10, 13, 14, 16, 19, 21, 23, 24, 29, 30, 33, 34, 36]
def GI2 : Fin 18 → Fin 37 := ![1, 2, 4, 7, 8, 11, 12, 15, 16, 20, 25, 27, 28, 30, 31, 32, 35, 36]
def GJ1 : Fin 19 → Fin 37 := ![1, 2, 4, 7, 8, 11, 12, 15, 17, 18, 20, 22, 25, 26, 27, 28, 31, 32, 35]
def GJ2 : Fin 19 → Fin 37 := ![0, 3, 5, 6, 9, 10, 13, 14, 17, 18, 19, 21, 22, 23, 24, 26, 29, 33, 34]
def Gg1L : List ℕ := [32769, 6442457118, 36507259186, 36507257044, 2147484160, 4294968320, 34359746560, 40802212224, 98304, 38927896710, 38690523398, 36650125446, 36592193798, 536871040, 1073742080, 8589936640, 17179873280, 109521672576]
def Gg2L : List ℕ := [17716749387, 17716757037, 25769828472, 536871040, 26306701056, 8589936640, 17179873280, 32769, 65537, 9211748961, 17752532065, 9269691489, 17989911137, 27380442624, 2147484160, 4294968320, 34359746560, 68719493120]
def Gy1L : List ℕ := [27787306, 27787340, 120, 69265277120, 69812109600, 77319915592, 85916667944, 27885665, 2228224, 8650752, 17825792, 4718592, 35651584, 83886080, 142606336, 268959744, 70892143208, 73017082888, 103107027040]
def Gy2L : List ℕ := [437354503, 30, 437256244, 437256274, 3490710276, 5536482562, 35468091666, 70195888404, 33685504, 134479872, 268959744, 35651584, 272629760, 142606336, 17825792, 68157440, 2047869318, 9798945040, 18555605270]
def GU : ℕ := 98305
def Gx0 : ℕ := 21845
def FI1 : Fin 10 → Fin 37 := ![0, 5, 8, 12, 14, 19, 27, 32, 33, 35]
def FI2 : Fin 10 → Fin 37 := ![3, 9, 10, 15, 17, 20, 26, 28, 29, 36]
def FJ1 : Fin 27 → Fin 37 := ![1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 34, 36]
def FJ2 : Fin 27 → Fin 37 := ![0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 25, 27, 30, 31, 32, 33, 34, 35]
def Fg1L : List ℕ := [2716304027, 2791309992, 1642070424, 19352916498, 69281923218, 33423390, 3112174288, 6473909784, 10744105482, 34903302282]
def Fg2L : List ℕ := [25801267224, 54760846080, 48318393600, 18278879505, 35459047698, 61230037268, 51665449008, 43377502288, 27380423040, 128849049600]
def Fy1L : List ℕ := [42950217731, 524292, 47245164841, 4429730065, 134217792, 34493972897, 13019124257, 4294968320, 8589936640, 34359746560, 32769, 65537, 42950348801, 42950479873, 1572864, 47247261985, 47249359137, 4438118657, 4446507265, 33554464, 67108896, 402653184, 35030843681, 1073742080, 15166607393, 17179873280, 68719493120]
def Fy2L : List ℕ := [32769, 131074, 1048580, 336756760, 67108896, 268435520, 536871040, 538085120, 69525834760, 69324542472, 69056210432, 68719493120, 98304, 393216, 1572864, 2097160, 4194312, 345145352, 353533960, 100663296, 402653184, 1611826688, 2147484160, 4294968320, 78115767304, 86504407560, 103415940608]
def FU : ℕ := 1
def Fx0 : ℕ := 21877593153
def Gg1mu : List ℕ := [0, 6, 3, 9, 0, 0, 0, 8, 0, 15, 5, 9, 3, 0, 0, 0, 0, 8]
def Gg2mu : List ℕ := [15, 13, 4, 0, 8, 0, 0, 0, 0, 9, 15, 11, 13, 8, 0, 0, 0, 0]
def Gy1k : List ℕ := [151, 104, 170, 56, 130, 40, 146, 186, 1, 4, 64, 16, 2, 128, 8, 48, 170, 16, 186]
def Gy2k : List ℕ := [63, 85, 184, 71, 48, 15, 71, 120, 3, 12, 48, 2, 32, 8, 64, 192, 63, 72, 119]
def Gx0mu : ℕ := 1
def Fy1mc : List ℕ := [28, 0, 5, 1, 0, 22, 30, 0, 0, 0, 0, 0, 28, 28, 0, 5, 5, 1, 1, 0, 0, 0, 22, 0, 30, 0, 0]
def Fy2mc : List ℕ := [0, 0, 0, 24, 0, 0, 0, 20, 19, 13, 2, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0, 20, 0, 0, 19, 13, 2]
def FZgens : List ℕ := [56371459200, 104689852800, 88583721600, 128849049600, 17723134089, 34903302282, 69264228492, 18119790786, 34923356308, 17818980516]
def Fg1c : List ℕ := [372, 580, 322, 356, 352, 288, 484, 325, 44, 32]
def FXI : Fin 26 → Fin 37 := ![0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33]
def FXJ : Fin 11 → Fin 37 := ![6, 7, 8, 15, 17, 19, 23, 26, 34, 35, 36]
def FXgens : List ℕ := [21845, 26214, 30840, 32640, 32769, 65537, 131074, 262146, 524292, 1048580, 2097160, 4194312, 8388624, 16777232, 33554464, 67108896, 134217792, 268435520, 536871040, 1073742080, 2147484160, 4294968320, 8589936640, 17179873280, 34359746560, 68719493120]
def FXg : List ℕ := [32769, 131074, 524292, 103088259464, 8388624, 67108896, 51615269632, 85908292928, 17247635904, 17179873280, 34359746560, 68719493120, 98304, 393216, 1572864, 103090356608, 103092453760, 25165824, 100663296, 134217792, 268435520, 536871040, 1073742080, 53762752768, 90203259200, 25837568448]
def FXgc : List ℕ := [16, 64, 256, 50336078, 4096, 32768, 25202771, 41947409, 8421706, 8388608, 16777216, 33554432, 48, 192, 768, 50337102, 50338126, 12288, 49152, 65536, 131072, 262144, 524288, 26251347, 44044561, 12616010]
def FXy : List ℕ := [13287558208, 9133099144, 16112422664, 6442550785, 10744105482, 12892769292, 6473909784, 10838084128, 32212262400, 36513522184, 73020752904]
def FXmu : List ℕ := [1, 2, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-! ## q37: low-weight X stabilizers -/

lemma dot_zero_iff (a b : ℕ) : vecOf a ⬝ᵥ vecOf b = 0 ↔ pcR 37 (a &&& b) % 2 = 0 := by
  rw [dot_vecOf, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (pcR 37 (a &&& b)) with h | h <;> rw [h] <;> decide

lemma Qg_eq1 : ∀ i : Fin 18, getN Qg1L i = xorSel (getN XL) (getN Qg1c i) 18 := by decide +kernel
lemma Qg_eq2 : ∀ i : Fin 18, getN Qg2L i = xorSel (getN XL) (getN Qg2c i) 18 := by decide +kernel

lemma Qg1_mem (i : Fin 18) : vecOf (getN Qg1L i) ∈ q37.SX := by
  rw [Qg_eq1]; exact xorSel_mem _ _ _ 18 xN_mem 18 le_rfl
lemma Qg2_mem (i : Fin 18) : vecOf (getN Qg2L i) ∈ q37.SX := by
  rw [Qg_eq2]; exact xorSel_mem _ _ _ 18 xN_mem 18 le_rfl

lemma Qy1_chk : ∀ j : Fin 19, ∀ k : Fin 18, pcR 37 (getN XL k &&& getN Qy1L j) % 2 = 0 := by
  decide +kernel
lemma Qy2_chk : ∀ j : Fin 19, ∀ k : Fin 18, pcR 37 (getN XL k &&& getN Qy2L j) % 2 = 0 := by
  decide +kernel

lemma Qy1_mem (j : Fin 19) : vecOf (getN Qy1L j) ∈ perp q37.SX := by
  rw [mem_perp_SX]; intro k; unfold xc; rw [dot_zero_iff]; exact Qy1_chk j k
lemma Qy2_mem (j : Fin 19) : vecOf (getN Qy2L j) ∈ perp q37.SX := by
  rw [mem_perp_SX]; intro k; unfold xc; rw [dot_zero_iff]; exact Qy2_chk j k

lemma QgI1 : ∀ i i' : Fin 18, vecOf (getN Qg1L i) (QI1 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma QgI2 : ∀ i i' : Fin 18, vecOf (getN Qg2L i) (QI2 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma QyJ1 : ∀ j j' : Fin 19, vecOf (getN Qy1L j) (QJ1 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma QyJ2 : ∀ j j' : Fin 19, vecOf (getN Qy2L j) (QJ2 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma Qcov1 : ∀ l, (∃ i, QI1 i = l) ∨ (∃ j, QJ1 j = l) := by decide +kernel
lemma Qcov2 : ∀ l, (∃ i, QI2 i = l) ∨ (∃ j, QJ2 j = l) := by decide +kernel
lemma Qinj1 : Function.Injective QI1 := by decide +kernel
lemma Qinj2 : Function.Injective QI2 := by decide +kernel
lemma Qov : (univ.filter fun l => (∃ i, QI1 i = l) ∧ (∃ i, QI2 i = l)).card ≤ 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma Qen1 : enumOK (getN Qg1L) (chkW 7 QU) 18 3 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma Qen2 : enumOK (getN Qg2L) (chkW 7 QU) 18 3 0 = true := by decide +kernel

lemma q37_low : ∀ x ∈ q37.SX, wt x ≤ 7 → x ⬝ᵥ vecOf QU = 0 := by
  intro x hx hw
  have hpp : perp (perp q37.SX) = q37.SX := perp_perp' _
  exact low_vanish (perp q37.SX) 7 (vecOf QU) QI1 QJ1 (fun i => vecOf (getN Qg1L i))
    (fun j => vecOf (getN Qy1L j)) (fun i => by rw [hpp]; exact Qg1_mem i) QgI1 Qy1_mem QyJ1 Qcov1
    QI2 QJ2 (fun i => vecOf (getN Qg2L i)) (fun j => vecOf (getN Qy2L j))
    (fun i => by rw [hpp]; exact Qg2_mem i) QgI2 Qy2_mem QyJ2 Qcov2 Qinj1 Qinj2 0 3 3 Qov
    (by norm_num) (fun S hS => enum_vecG Qg1L 7 QU 3 Qen1 S hS)
    (fun S hS => enum_vecG Qg2L 7 QU 3 Qen2 S hS) x (by rw [hpp]; exact hx) hw

lemma Qx0_mem : vecOf Qx0 ∈ q37.SX := by
  have : Qx0 = getN XL 15 := by decide
  rw [this]; exact xN_mem 15 (by norm_num)

lemma Qx0_dot : vecOf Qx0 ⬝ᵥ vecOf QU ≠ 0 := by
  rw [Ne, dot_zero_iff]; decide

theorem C2 : ∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
    Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = q37.stabPairs →
      ∃ g ∈ G, 8 ≤ CSSCode.pairWt g :=
  fun G hG => gen_boundX q37 7 (vecOf QU) q37_low (vecOf Qx0) Qx0_mem Qx0_dot G hG

/-! ## Coupled codes `ghz37` and `fano37` -/

abbrev eF : Fin 15 ⊕ Fin 22 ≃ Fin 37 := finSumFinEquiv

def sPart (v : V) : BVec (Fin 15) := fun i => v (eF (Sum.inl i))
def kPart (v : V) : BVec (Fin 22) := fun q => v (eF (Sum.inr q))

lemma comp_eF (v : V) : (fun j => v (eF j)) = joinVec (sPart v) (kPart v) := by
  funext j; cases j <;> rfl

lemma mem_reSX (C : CSSCode (Fin 15 ⊕ Fin 22)) (v : V) :
    v ∈ (C.reindex eF).SX ↔ joinVec (sPart v) (kPart v) ∈ C.SX := by
  rw [← comp_eF]
  show v ∈ C.SX.map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    convert hw using 1
    funext j; simp [LinearMap.funLeft_apply]
  · intro h
    exact ⟨_, h, by funext k; simp [LinearMap.funLeft_apply]⟩

lemma mem_reSZ (C : CSSCode (Fin 15 ⊕ Fin 22)) (v : V) :
    v ∈ (C.reindex eF).SZ ↔ joinVec (sPart v) (kPart v) ∈ C.SZ := by
  rw [← comp_eF]
  show v ∈ C.SZ.map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    convert hw using 1
    funext j; simp [LinearMap.funLeft_apply]
  · intro h
    exact ⟨_, h, by funext k; simp [LinearMap.funLeft_apply]⟩

lemma dot_split (v y : V) : v ⬝ᵥ y = sPart v ⬝ᵥ sPart y + kPart v ⬝ᵥ kPart y := by
  unfold dotProduct
  rw [← Equiv.sum_comp eF, Fintype.sum_sum_type]; rfl

lemma joinVec_inj {a a' : BVec (Fin 15)} {u u' : BVec (Fin 22)} (h : joinVec a u = joinVec a' u') :
    a = a' ∧ u = u' :=
  ⟨funext fun i => congrFun h (Sum.inl i), funext fun q => congrFun h (Sum.inr q)⟩

lemma addself15 (x : BVec (Fin 15)) : x + x = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (x i) with h | h <;> rw [h] <;> rfl

lemma mulVec_dot (b : BVec (Fin 22)) (s : BVec (Fin 15)) :
    (ghzM *ᵥ b) ⬝ᵥ s = b ⬝ᵥ (ghzMᵀ *ᵥ s) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma qrm15_valid : qrm15.IsValid := qrm15_props.1
lemma ghzK_valid : ghzKernel.IsValid := le_refl _
lemma allPlus_valid : (allPlus (Fin 22)).IsValid := by
  intro x _ y hy
  change y ∈ (⊥ : Submodule (ZMod 2) (BVec (Fin 22))) at hy
  rw [Submodule.mem_bot] at hy
  subst hy; show (0 : BVec (Fin 22)) ⬝ᵥ x = 0; simp

lemma ghzSX_char (w : BVec (Fin 15 ⊕ Fin 22)) :
    w ∈ (coupledCode qrm15 ghzKernel ghzM 0).SX ↔
      ∃ g ∈ qrm15.SX, ∃ b ∈ ghzKernel.SX, w = joinVec (g + ghzM *ᵥ b) b :=
  (eq_11_12 qrm15 ghzKernel qrm15_valid ghzK_valid ghzM 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w

lemma fanoSX_char (w : BVec (Fin 15 ⊕ Fin 22)) :
    w ∈ (coupledCode qrm15 (allPlus (Fin 22)) ghzM 0).SX ↔
      ∃ g ∈ qrm15.SX, ∃ b ∈ (allPlus (Fin 22)).SX, w = joinVec (g + ghzM *ᵥ b) b :=
  (eq_11_12 qrm15 (allPlus (Fin 22)) qrm15_valid allPlus_valid ghzM 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w

lemma fanoSZ_char (w : BVec (Fin 15 ⊕ Fin 22)) :
    w ∈ (coupledCode qrm15 (allPlus (Fin 22)) ghzM 0).SZ ↔
      ∃ z ∈ qrm15.SZ, ∃ y ∈ (allPlus (Fin 22)).SZ, w = joinVec z (ghzMᵀ *ᵥ z + y) :=
  (eq_11_12 qrm15 (allPlus (Fin 22)) qrm15_valid allPlus_valid ghzM 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w

lemma mem_ghzSX (v : V) (μ : Fin 4 → ZMod 2) (hb : kPart v ∈ ghzKernel.SX)
    (hg : sPart v + ghzM *ᵥ kPart v = cMu μ) : v ∈ ghz37.SX := by
  unfold ghz37
  rw [mem_reSX, ghzSX_char]
  refine ⟨cMu μ, Submodule.subset_span ⟨μ, rfl⟩, kPart v, hb, ?_⟩
  rw [← hg, add_assoc, addself15, add_zero]

lemma perp_ghzSX (y : V) (hs : sPart y ∈ perp qrm15.SX)
    (hk : ghzMᵀ *ᵥ sPart y + kPart y ∈ ghzKernel.SZ) : y ∈ perp ghz37.SX := by
  intro x hx
  unfold ghz37 at hx
  rw [mem_reSX, ghzSX_char] at hx
  obtain ⟨g, hg, b, hb, hxe⟩ := hx
  obtain ⟨h1, h2⟩ := joinVec_inj hxe
  show x ⬝ᵥ y = 0
  rw [dot_split, h1, h2, add_dotProduct, mulVec_dot]
  have e1 : g ⬝ᵥ sPart y = 0 := hs g hg
  have e2 : (ghzMᵀ *ᵥ sPart y + kPart y) ⬝ᵥ b = 0 := hb _ hk
  rw [e1, zero_add, ← dotProduct_add, dotProduct_comm]
  exact e2

lemma mem_fanoSZ (v : V) (hz : sPart v ∈ qrm15.SZ) (hk : kPart v = ghzMᵀ *ᵥ sPart v) :
    v ∈ fano37.SZ := by
  unfold fano37
  rw [mem_reSZ, fanoSZ_char]
  exact ⟨sPart v, hz, 0, Submodule.zero_mem _, by rw [add_zero, ← hk]⟩

lemma perp_fanoSZ (y : V) (μ : Fin 4 → ZMod 2) (c : ZMod 2)
    (h : sPart y + ghzM *ᵥ kPart y = cMu μ + c • allOnes15) : y ∈ perp fano37.SZ := by
  intro x hx
  unfold fano37 at hx
  rw [mem_reSZ, fanoSZ_char] at hx
  obtain ⟨z, hz, y0, hy0, hxe⟩ := hx
  rw [show y0 = 0 from (Submodule.mem_bot _).mp hy0, add_zero] at hxe
  obtain ⟨h1, h2⟩ := joinVec_inj hxe
  show x ⬝ᵥ y = 0
  rw [dot_split, h1, h2]
  have hm : cMu μ + c • allOnes15 ∈ qrm15.SX ⊔ Submodule.span (ZMod 2) {allOnes15} :=
    Submodule.add_mem_sup (Submodule.subset_span ⟨μ, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have e : (cMu μ + c • allOnes15) ⬝ᵥ z = 0 := hz _ hm
  have e3 : (ghzMᵀ *ᵥ z) ⬝ᵥ kPart y = z ⬝ᵥ (ghzM *ᵥ kPart y) := by
    rw [dotProduct_comm, ← mulVec_dot, dotProduct_comm]
  rw [e3, ← dotProduct_add, h, dotProduct_comm]
  exact e

lemma mem_fanoSX (v : V) (μ : Fin 4 → ZMod 2) (hg : sPart v + ghzM *ᵥ kPart v = cMu μ) :
    v ∈ fano37.SX := by
  unfold fano37
  rw [mem_reSX, fanoSX_char]
  refine ⟨cMu μ, Submodule.subset_span ⟨μ, rfl⟩, kPart v, Submodule.mem_top, ?_⟩
  rw [← hg, add_assoc, addself15, add_zero]

lemma perp_fanoSX (y : V) (hs : sPart y ∈ perp qrm15.SX)
    (hk : ghzMᵀ *ᵥ sPart y + kPart y = 0) : y ∈ perp fano37.SX := by
  intro x hx
  unfold fano37 at hx
  rw [mem_reSX, fanoSX_char] at hx
  obtain ⟨g, hg, b, -, hxe⟩ := hx
  obtain ⟨h1, h2⟩ := joinVec_inj hxe
  show x ⬝ᵥ y = 0
  rw [dot_split, h1, h2, add_dotProduct, mulVec_dot]
  have e1 : g ⬝ᵥ sPart y = 0 := hs g hg
  rw [e1, zero_add, ← dotProduct_add, hk, dotProduct_zero]

/-! ## ghz37: low-weight X stabilizers -/

def muF (m : ℕ) : Fin 4 → ZMod 2 := fun j => if m.testBit j.val then 1 else 0

def kzL : List (BVec (Fin 22)) := [klab [18, 22], klab [22, 26], klab [19, 24], klab [24, 28],
  klab [20, 23], klab [23, 29], klab [21, 25], klab [25, 27]]

def kzc (κ : ℕ) : BVec (Fin 22) :=
  ∑ t : Fin 8, if κ.testBit t.val then kzL.getD t.val 0 else 0

lemma kzc_mem (κ : ℕ) : kzc κ ∈ ghzKernel.SZ := by
  unfold kzc
  apply Submodule.sum_mem
  intro t _
  split_ifs
  · apply Submodule.subset_span
    show kzL.getD t.val 0 ∈ kzL
    have ht : t.val < kzL.length := by unfold kzL; simp
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  · exact Submodule.zero_mem _

lemma ghzSX_perp_iff (b : BVec (Fin 22)) : b ∈ ghzKernel.SX ↔ ∀ s ∈ kzL, s ⬝ᵥ b = 0 := by
  show b ∈ perp (Submodule.span (ZMod 2) {v | v ∈ kzL}) ↔ _
  rw [mem_perp_span]; rfl

def MrowL : List ℕ := [3, 12, 48, 192, 768, 3072, 12288, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152]
def McolL : List ℕ := [1, 1, 2, 2, 4, 4, 8, 8, 16, 16, 32, 32, 64, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384]
def colL : List ℕ := [21845, 26214, 30840, 32640]
def kzM : List ℕ := [68, 1088, 264, 4352, 144, 8320, 544, 2560]
def kzcolL : List ℕ := [0, 0, 1, 4, 16, 64, 3, 48, 12, 192, 2, 128, 8, 32, 0, 0, 0, 0, 0, 0, 0, 0]

def vecW {k : ℕ} (n : ℕ) : BVec (Fin k) := fun i => if n.testBit i.val then 1 else 0

lemma dotW {k : ℕ} (a b : ℕ) :
    (vecW a : BVec (Fin k)) ⬝ᵥ vecW b = ((pcR k (a &&& b) : ℕ) : ZMod 2) := by
  rw [pcR_eq]
  unfold dotProduct vecW
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_land]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma vecW_cast {k : ℕ} (n : ℕ) (i : Fin k) :
    (vecW n : BVec (Fin k)) i = ((if n.testBit i.val then 1 else 0 : ℕ) : ZMod 2) := by
  unfold vecW; split_ifs <;> simp

lemma sPart_vecOf (m : ℕ) : sPart (vecOf m) = vecW m := by funext i; rfl
lemma kPart_vecOf (m : ℕ) : kPart (vecOf m) = vecW (m >>> 15) := by
  funext q
  simp only [kPart, vecOf, vecW, Nat.testBit_shiftRight]
  rfl

lemma ghzM_row' : ∀ (q : Fin 22) (i : Fin 15),
    (ghzM i q : ZMod 2) = (if (getN MrowL i.val).testBit q.val then 1 else 0) := by
  decide +kernel
lemma ghzM_col' : ∀ (q : Fin 22) (i : Fin 15),
    (ghzM i q : ZMod 2) = (if (getN McolL q.val).testBit i.val then 1 else 0) := by
  decide +kernel
lemma ghzM_row (i : Fin 15) (q : Fin 22) : ghzM i q = (vecW (getN MrowL i) : BVec (Fin 22)) q :=
  ghzM_row' q i
lemma ghzM_col (q : Fin 22) (i : Fin 15) : ghzM i q = (vecW (getN McolL q) : BVec (Fin 15)) i :=
  ghzM_col' q i

lemma Mvec (n : ℕ) (i : Fin 15) :
    (ghzM *ᵥ (vecW n : BVec (Fin 22))) i = ((pcR 22 (getN MrowL i &&& n) : ℕ) : ZMod 2) := by
  rw [← dotW]
  show (fun q => ghzM i q) ⬝ᵥ _ = _
  congr 1
  funext q; exact ghzM_row i q

lemma MTvec (n : ℕ) (q : Fin 22) :
    (ghzMᵀ *ᵥ (vecW n : BVec (Fin 15))) q = ((pcR 15 (getN McolL q &&& n) : ℕ) : ZMod 2) := by
  rw [← dotW]
  show (fun i => ghzMᵀ q i) ⬝ᵥ _ = _
  congr 1
  funext i; exact ghzM_col q i

lemma rmLabel_bit : ∀ (i : Fin 15) (j : Fin 4), rmLabel i j = (vecW (i.val + 1) : BVec (Fin 4)) j := by
  decide +kernel
lemma rmLabel_col : ∀ (i : Fin 15) (j : Fin 4), rmLabel i j = (vecW (getN colL j) : BVec (Fin 15)) i := by
  decide +kernel

lemma cMu_bit (μ : ℕ) (i : Fin 15) : cMu (muF μ) i = ((pcR 4 (μ &&& (i.val + 1)) : ℕ) : ZMod 2) := by
  rw [← dotW]
  unfold cMu
  congr 1
  funext j; exact rmLabel_bit i j

lemma ham_bit (m : ℕ) (j : Fin 4) :
    (∑ i, (vecW m : BVec (Fin 15)) i • rmLabel i) j = ((pcR 15 (m &&& getN colL j) : ℕ) : ZMod 2) := by
  rw [← dotW, Finset.sum_apply]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, rmLabel_col]

lemma kzL_eq : kzL = (List.finRange 8).map (fun t : Fin 8 => (vecW (getN kzM t.val) : BVec (Fin 22))) := by
  decide +kernel

lemma kzc_bit (κ : ℕ) (q : Fin 22) : kzc κ q = ((pcR 8 (κ &&& getN kzcolL q) : ℕ) : ZMod 2) := by
  rw [← dotW]
  unfold kzc dotProduct
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  have h1 : (kzL.getD t.val 0) q = (vecW (getN kzcolL q) : BVec (Fin 8)) t := by
    revert t q; decide +kernel
  by_cases h : κ.testBit t.val
  · rw [if_pos h, h1]; simp [vecW, h]
  · rw [if_neg h]; simp [vecW, h]

lemma natcast_eq (a b : ℕ) (h : a % 2 = b % 2) : ((a : ℕ) : ZMod 2) = ((b : ℕ) : ZMod 2) :=
  (ZMod.natCast_eq_natCast_iff' a b 2).mpr h

lemma kz_perp_of (n : ℕ) (h : ∀ t : Fin 8, pcR 22 (getN kzM t &&& n) % 2 = 0) :
    (vecW n : BVec (Fin 22)) ∈ ghzKernel.SX := by
  rw [ghzSX_perp_iff, kzL_eq]
  intro s hs
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
  rw [dotW]; exact (natcast_eq _ 0 (by rw [h t])).trans Nat.cast_zero

lemma ghz_gen_of (m μ : ℕ) (ha : ∀ t : Fin 8, pcR 22 (getN kzM t &&& (m >>> 15)) % 2 = 0)
    (hb : ∀ i : Fin 15, ((if m.testBit i.val then 1 else 0) + pcR 22 (getN MrowL i &&& (m >>> 15))) % 2
      = pcR 4 (μ &&& (i.val + 1)) % 2) : vecOf m ∈ ghz37.SX := by
  apply mem_ghzSX _ (muF μ) (by rw [kPart_vecOf]; exact kz_perp_of _ ha)
  funext i
  rw [Pi.add_apply, sPart_vecOf, kPart_vecOf, Mvec, cMu_bit, vecW_cast, ← Nat.cast_add]
  exact natcast_eq _ _ (hb i)

lemma ham_of (y : ℕ) (ha : ∀ j : Fin 4, pcR 15 (y &&& getN colL j) % 2 = 0) :
    ∑ i, sPart (vecOf y) i • rmLabel i = 0 := by
  funext j
  rw [sPart_vecOf, ham_bit, Pi.zero_apply]
  exact (natcast_eq _ 0 (by rw [ha j])).trans Nat.cast_zero

lemma ghz_cert_of (y κ : ℕ) (ha : ∀ j : Fin 4, pcR 15 (y &&& getN colL j) % 2 = 0)
    (hb : ∀ q : Fin 22, (pcR 15 (getN McolL q &&& y) + (if (y >>> 15).testBit q.val then 1 else 0)) % 2
      = pcR 8 (κ &&& getN kzcolL q) % 2) : vecOf y ∈ perp ghz37.SX := by
  apply perp_ghzSX _ ((qrm15_props.2.2.1 _).mpr (ham_of y ha))
  have : ghzMᵀ *ᵥ sPart (vecOf y) + kPart (vecOf y) = kzc κ := by
    funext q
    rw [Pi.add_apply, sPart_vecOf, kPart_vecOf, MTvec, kzc_bit, vecW_cast, ← Nat.cast_add]
    exact natcast_eq _ _ (hb q)
  rw [this]; exact kzc_mem κ

lemma Gg1_chk : ∀ i : Fin 18, (∀ t : Fin 8, pcR 22 (getN kzM t &&& (getN Gg1L i >>> 15)) % 2 = 0) ∧
    (∀ i' : Fin 15, ((if (getN Gg1L i).testBit i'.val then 1 else 0) +
      pcR 22 (getN MrowL i' &&& (getN Gg1L i >>> 15))) % 2 = pcR 4 (getN Gg1mu i &&& (i'.val + 1)) % 2) := by
  decide +kernel
lemma Gg2_chk : ∀ i : Fin 18, (∀ t : Fin 8, pcR 22 (getN kzM t &&& (getN Gg2L i >>> 15)) % 2 = 0) ∧
    (∀ i' : Fin 15, ((if (getN Gg2L i).testBit i'.val then 1 else 0) +
      pcR 22 (getN MrowL i' &&& (getN Gg2L i >>> 15))) % 2 = pcR 4 (getN Gg2mu i &&& (i'.val + 1)) % 2) := by
  decide +kernel

lemma Gg1_mem (i : Fin 18) : vecOf (getN Gg1L i) ∈ ghz37.SX :=
  ghz_gen_of _ _ (Gg1_chk i).1 (Gg1_chk i).2
lemma Gg2_mem (i : Fin 18) : vecOf (getN Gg2L i) ∈ ghz37.SX :=
  ghz_gen_of _ _ (Gg2_chk i).1 (Gg2_chk i).2

lemma Gy1_chk : ∀ j : Fin 19, (∀ j' : Fin 4, pcR 15 (getN Gy1L j &&& getN colL j') % 2 = 0) ∧
    (∀ q : Fin 22, (pcR 15 (getN McolL q &&& getN Gy1L j) +
      (if (getN Gy1L j >>> 15).testBit q.val then 1 else 0)) % 2 =
        pcR 8 (getN Gy1k j &&& getN kzcolL q) % 2) := by
  decide +kernel
lemma Gy2_chk : ∀ j : Fin 19, (∀ j' : Fin 4, pcR 15 (getN Gy2L j &&& getN colL j') % 2 = 0) ∧
    (∀ q : Fin 22, (pcR 15 (getN McolL q &&& getN Gy2L j) +
      (if (getN Gy2L j >>> 15).testBit q.val then 1 else 0)) % 2 =
        pcR 8 (getN Gy2k j &&& getN kzcolL q) % 2) := by
  decide +kernel

lemma Gy1_mem (j : Fin 19) : vecOf (getN Gy1L j) ∈ perp ghz37.SX :=
  ghz_cert_of _ _ (Gy1_chk j).1 (Gy1_chk j).2
lemma Gy2_mem (j : Fin 19) : vecOf (getN Gy2L j) ∈ perp ghz37.SX :=
  ghz_cert_of _ _ (Gy2_chk j).1 (Gy2_chk j).2

lemma GgI1 : ∀ i i' : Fin 18, vecOf (getN Gg1L i) (GI1 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma GgI2 : ∀ i i' : Fin 18, vecOf (getN Gg2L i) (GI2 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma GyJ1 : ∀ j j' : Fin 19, vecOf (getN Gy1L j) (GJ1 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma GyJ2 : ∀ j j' : Fin 19, vecOf (getN Gy2L j) (GJ2 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma Gcov1 : ∀ l, (∃ i, GI1 i = l) ∨ (∃ j, GJ1 j = l) := by decide +kernel
lemma Gcov2 : ∀ l, (∃ i, GI2 i = l) ∨ (∃ j, GJ2 j = l) := by decide +kernel
lemma Ginj1 : Function.Injective GI1 := by decide +kernel
lemma Ginj2 : Function.Injective GI2 := by decide +kernel
lemma Gov : (univ.filter fun l => (∃ i, GI1 i = l) ∧ (∃ i, GI2 i = l)).card ≤ 3 := by decide +kernel

set_option maxRecDepth 100000 in
lemma Gen1 : enumOK (getN Gg1L) (chkW 7 GU) 18 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma Gen2 : enumOK (getN Gg2L) (chkW 7 GU) 18 5 0 = true := by decide +kernel

lemma ghz_low : ∀ x ∈ ghz37.SX, wt x ≤ 7 → x ⬝ᵥ vecOf GU = 0 := by
  intro x hx hw
  have hpp : perp (perp ghz37.SX) = ghz37.SX := perp_perp' _
  exact low_vanish (perp ghz37.SX) 7 (vecOf GU) GI1 GJ1 (fun i => vecOf (getN Gg1L i))
    (fun j => vecOf (getN Gy1L j)) (fun i => by rw [hpp]; exact Gg1_mem i) GgI1 Gy1_mem GyJ1 Gcov1
    GI2 GJ2 (fun i => vecOf (getN Gg2L i)) (fun j => vecOf (getN Gy2L j))
    (fun i => by rw [hpp]; exact Gg2_mem i) GgI2 Gy2_mem GyJ2 Gcov2 Ginj1 Ginj2 3 4 5 Gov
    (by norm_num) (fun S hS => enum_vecG Gg1L 7 GU 4 Gen1 S hS)
    (fun S hS => enum_vecG Gg2L 7 GU 5 Gen2 S hS) x (by rw [hpp]; exact hx) hw

lemma Gx0_chk : (∀ t : Fin 8, pcR 22 (getN kzM t &&& (Gx0 >>> 15)) % 2 = 0) ∧
    (∀ i' : Fin 15, ((if Gx0.testBit i'.val then 1 else 0) +
      pcR 22 (getN MrowL i' &&& (Gx0 >>> 15))) % 2 = pcR 4 (Gx0mu &&& (i'.val + 1)) % 2) := by
  decide +kernel

lemma Gx0_mem : vecOf Gx0 ∈ ghz37.SX := ghz_gen_of _ _ Gx0_chk.1 Gx0_chk.2

lemma Gx0_dot : vecOf Gx0 ⬝ᵥ vecOf GU ≠ 0 := by
  rw [Ne, dot_zero_iff]; decide

theorem C1 : ∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
    Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = ghz37.stabPairs →
      ∃ g ∈ G, 8 ≤ CSSCode.pairWt g :=
  fun G hG => gen_boundX ghz37 7 (vecOf GU) ghz_low (vecOf Gx0) Gx0_mem Gx0_dot G hG

/-! ## fano37 -/

lemma wt_vecW15 (m : ℕ) : wt (vecW m : BVec (Fin 15)) = pcR 15 m := by
  rw [pcR_eq]
  unfold wt supp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold vecW
  cases m.testBit i.val <;> simp

lemma fano_gen_of (m : ℕ) (ha : ∀ j : Fin 4, pcR 15 (m &&& getN colL j) % 2 = 0)
    (he : pcR 15 m % 2 = 0)
    (hk : ∀ q : Fin 22, (if (m >>> 15).testBit q.val then 1 else 0) % 2 =
      pcR 15 (getN McolL q &&& m) % 2) : vecOf m ∈ fano37.SZ := by
  apply mem_fanoSZ
  · rw [qrm15_props.2.2.2.1]
    refine ⟨ham_of m ha, ?_⟩
    rw [sPart_vecOf, wt_vecW15]; exact Nat.even_iff.mpr he
  · funext q
    rw [kPart_vecOf, sPart_vecOf, MTvec, vecW_cast]
    exact natcast_eq _ _ (hk q)

lemma fano_cert_of (y μ c : ℕ)
    (h : ∀ i : Fin 15, ((if y.testBit i.val then 1 else 0) + pcR 22 (getN MrowL i &&& (y >>> 15))) % 2 =
      (pcR 4 (μ &&& (i.val + 1)) + c) % 2) : vecOf y ∈ perp fano37.SZ := by
  apply perp_fanoSZ _ (muF μ) (c : ZMod 2)
  funext i
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, sPart_vecOf, kPart_vecOf, Mvec, cMu_bit, vecW_cast]
  simp only [allOnes15, smul_eq_mul, mul_one]
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact natcast_eq _ _ (h i)

lemma fano_X_of (m μ : ℕ)
    (hb : ∀ i : Fin 15, ((if m.testBit i.val then 1 else 0) + pcR 22 (getN MrowL i &&& (m >>> 15))) % 2
      = pcR 4 (μ &&& (i.val + 1)) % 2) : vecOf m ∈ fano37.SX := by
  apply mem_fanoSX _ (muF μ)
  funext i
  rw [Pi.add_apply, sPart_vecOf, kPart_vecOf, Mvec, cMu_bit, vecW_cast, ← Nat.cast_add]
  exact natcast_eq _ _ (hb i)

lemma fano_Xcert_of (y : ℕ) (ha : ∀ j : Fin 4, pcR 15 (y &&& getN colL j) % 2 = 0)
    (hb : ∀ q : Fin 22, (pcR 15 (getN McolL q &&& y) + (if (y >>> 15).testBit q.val then 1 else 0)) % 2
      = 0) : vecOf y ∈ perp fano37.SX := by
  apply perp_fanoSX _ ((qrm15_props.2.2.1 _).mpr (ham_of y ha))
  funext q
  rw [Pi.add_apply, sPart_vecOf, kPart_vecOf, MTvec, vecW_cast, ← Nat.cast_add, Pi.zero_apply]
  exact (natcast_eq _ 0 (by rw [hb q])).trans Nat.cast_zero

lemma Fg1_chk : ∀ i : Fin 10, (∀ j : Fin 4, pcR 15 (getN Fg1L i &&& getN colL j) % 2 = 0) ∧
    pcR 15 (getN Fg1L i) % 2 = 0 ∧ (∀ q : Fin 22, (if (getN Fg1L i >>> 15).testBit q.val then 1 else 0) % 2 =
      pcR 15 (getN McolL q &&& getN Fg1L i) % 2) := by decide +kernel
lemma Fg2_chk : ∀ i : Fin 10, (∀ j : Fin 4, pcR 15 (getN Fg2L i &&& getN colL j) % 2 = 0) ∧
    pcR 15 (getN Fg2L i) % 2 = 0 ∧ (∀ q : Fin 22, (if (getN Fg2L i >>> 15).testBit q.val then 1 else 0) % 2 =
      pcR 15 (getN McolL q &&& getN Fg2L i) % 2) := by decide +kernel

lemma Fg1_mem (i : Fin 10) : vecOf (getN Fg1L i) ∈ fano37.SZ :=
  fano_gen_of _ (Fg1_chk i).1 (Fg1_chk i).2.1 (Fg1_chk i).2.2
lemma Fg2_mem (i : Fin 10) : vecOf (getN Fg2L i) ∈ fano37.SZ :=
  fano_gen_of _ (Fg2_chk i).1 (Fg2_chk i).2.1 (Fg2_chk i).2.2

lemma Fy1_chk : ∀ j : Fin 27, ∀ i : Fin 15, ((if (getN Fy1L j).testBit i.val then 1 else 0) +
    pcR 22 (getN MrowL i &&& (getN Fy1L j >>> 15))) % 2 =
      (pcR 4 (getN Fy1mc j % 16 &&& (i.val + 1)) + getN Fy1mc j / 16) % 2 := by decide +kernel
lemma Fy2_chk : ∀ j : Fin 27, ∀ i : Fin 15, ((if (getN Fy2L j).testBit i.val then 1 else 0) +
    pcR 22 (getN MrowL i &&& (getN Fy2L j >>> 15))) % 2 =
      (pcR 4 (getN Fy2mc j % 16 &&& (i.val + 1)) + getN Fy2mc j / 16) % 2 := by decide +kernel

lemma Fy1_mem (j : Fin 27) : vecOf (getN Fy1L j) ∈ perp fano37.SZ := fano_cert_of _ _ _ (Fy1_chk j)
lemma Fy2_mem (j : Fin 27) : vecOf (getN Fy2L j) ∈ perp fano37.SZ := fano_cert_of _ _ _ (Fy2_chk j)

lemma FgI1 : ∀ i i' : Fin 10, vecOf (getN Fg1L i) (FI1 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma FgI2 : ∀ i i' : Fin 10, vecOf (getN Fg2L i) (FI2 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma FyJ1 : ∀ j j' : Fin 27, vecOf (getN Fy1L j) (FJ1 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma FyJ2 : ∀ j j' : Fin 27, vecOf (getN Fy2L j) (FJ2 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma Fcov1 : ∀ l, (∃ i, FI1 i = l) ∨ (∃ j, FJ1 j = l) := by decide +kernel
lemma Fcov2 : ∀ l, (∃ i, FI2 i = l) ∨ (∃ j, FJ2 j = l) := by decide +kernel
lemma Finj1 : Function.Injective FI1 := by decide +kernel
lemma Finj2 : Function.Injective FI2 := by decide +kernel
lemma Fov : (univ.filter fun l => (∃ i, FI1 i = l) ∧ (∃ i, FI2 i = l)).card ≤ 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma Fen1 : enumOK (getN Fg1L) (chkW 9 FU) 10 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma Fen2 : enumOK (getN Fg2L) (chkW 9 FU) 10 4 0 = true := by decide +kernel

lemma fano_low : ∀ x ∈ fano37.SZ, wt x ≤ 9 → x ⬝ᵥ vecOf FU = 0 := by
  intro x hx hw
  have hpp : perp (perp fano37.SZ) = fano37.SZ := perp_perp' _
  exact low_vanish (perp fano37.SZ) 9 (vecOf FU) FI1 FJ1 (fun i => vecOf (getN Fg1L i))
    (fun j => vecOf (getN Fy1L j)) (fun i => by rw [hpp]; exact Fg1_mem i) FgI1 Fy1_mem FyJ1 Fcov1
    FI2 FJ2 (fun i => vecOf (getN Fg2L i)) (fun j => vecOf (getN Fy2L j))
    (fun i => by rw [hpp]; exact Fg2_mem i) FgI2 Fy2_mem FyJ2 Fcov2 Finj1 Finj2 0 4 4 Fov
    (by norm_num) (fun S hS => enum_vecG Fg1L 9 FU 4 Fen1 S hS)
    (fun S hS => enum_vecG Fg2L 9 FU 4 Fen2 S hS) x (by rw [hpp]; exact hx) hw

lemma Fx0_chk : (∀ j : Fin 4, pcR 15 (Fx0 &&& getN colL j) % 2 = 0) ∧ pcR 15 Fx0 % 2 = 0 ∧
    (∀ q : Fin 22, (if (Fx0 >>> 15).testBit q.val then 1 else 0) % 2 = pcR 15 (getN McolL q &&& Fx0) % 2) := by
  decide +kernel

lemma Fx0_mem : vecOf Fx0 ∈ fano37.SZ := fano_gen_of _ Fx0_chk.1 Fx0_chk.2.1 Fx0_chk.2.2

lemma Fx0_dot : vecOf Fx0 ⬝ᵥ vecOf FU ≠ 0 := by
  rw [Ne, dot_zero_iff]; decide

theorem C5 : ∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
    Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = fano37.stabPairs →
      ∃ g ∈ G, 10 ≤ CSSCode.pairWt g :=
  fun G hG => gen_boundZ fano37 9 (vecOf FU) fano_low (vecOf Fx0) Fx0_mem Fx0_dot G hG

/-! ## fano37: a generating set of weight at most 10 -/

lemma FXgens_chk : ∀ k : Fin 26, ∀ i : Fin 15, ((if (getN FXgens k).testBit i.val then 1 else 0) +
    pcR 22 (getN MrowL i &&& (getN FXgens k >>> 15))) % 2 =
      pcR 4 (getN FXmu k &&& (i.val + 1)) % 2 := by decide +kernel

lemma FXgens_mem (k : Fin 26) : vecOf (getN FXgens k) ∈ fano37.SX := fano_X_of _ _ (FXgens_chk k)

lemma FXgens_mem' : ∀ k < 26, vecOf (getN FXgens k) ∈ fano37.SX := fun k hk => FXgens_mem ⟨k, hk⟩

lemma FZgens_chk : ∀ k : Fin 10, (∀ j : Fin 4, pcR 15 (getN FZgens k &&& getN colL j) % 2 = 0) ∧
    pcR 15 (getN FZgens k) % 2 = 0 ∧ (∀ q : Fin 22, (if (getN FZgens k >>> 15).testBit q.val then 1 else 0) % 2 =
      pcR 15 (getN McolL q &&& getN FZgens k) % 2) := by decide +kernel

lemma FZgens_mem (k : Fin 10) : vecOf (getN FZgens k) ∈ fano37.SZ :=
  fano_gen_of _ (FZgens_chk k).1 (FZgens_chk k).2.1 (FZgens_chk k).2.2

lemma FXg_eq : ∀ i : Fin 26, getN FXg i = xorSel (getN FXgens) (getN FXgc i) 26 := by decide +kernel
lemma Fg1_eq : ∀ i : Fin 10, getN Fg1L i = xorSel (getN FZgens) (getN Fg1c i) 10 := by decide +kernel

lemma FXy_chk : ∀ j : Fin 11, (∀ j' : Fin 4, pcR 15 (getN FXy j &&& getN colL j') % 2 = 0) ∧
    (∀ q : Fin 22, (pcR 15 (getN McolL q &&& getN FXy j) +
      (if (getN FXy j >>> 15).testBit q.val then 1 else 0)) % 2 = 0) := by decide +kernel

lemma FXy_mem (j : Fin 11) : vecOf (getN FXy j) ∈ perp fano37.SX :=
  fano_Xcert_of _ (FXy_chk j).1 (FXy_chk j).2

lemma FXgI : ∀ i i' : Fin 26, vecOf (getN FXg i) (FXI i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma FXyJ : ∀ j j' : Fin 11, vecOf (getN FXy j) (FXJ j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma FXcov : ∀ l, (∃ i, FXI i = l) ∨ (∃ j, FXJ j = l) := by decide +kernel

def fXs : Set V := Set.range fun k : Fin 26 => vecOf (getN FXgens k)
def fZs : Set V := Set.range fun k : Fin 10 => vecOf (getN FZgens k)

lemma span_X (x : V) (hx : x ∈ fano37.SX) : x ∈ Submodule.span (ZMod 2) fXs := by
  have hpp : perp (perp fano37.SX) = fano37.SX := perp_perp' _
  have hmem : ∀ k < 26, vecOf (getN FXgens k) ∈ Submodule.span (ZMod 2) fXs :=
    fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have hg : ∀ i : Fin 26, vecOf (getN FXg i) ∈ fano37.SX := by
    intro i; rw [FXg_eq]; exact xorSel_mem _ _ _ 26 FXgens_mem' 26 le_rfl
  have hd := decompG (perp fano37.SX) FXI FXJ (fun i => vecOf (getN FXg i)) (fun j => vecOf (getN FXy j))
    (fun i => by rw [hpp]; exact hg i) FXgI FXy_mem FXyJ FXcov x (by rw [hpp]; exact hx)
  rw [hd]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [FXg_eq]
  exact xorSel_mem _ _ _ 26 hmem 26 le_rfl

lemma span_Z (z : V) (hz : z ∈ fano37.SZ) : z ∈ Submodule.span (ZMod 2) fZs := by
  have hpp : perp (perp fano37.SZ) = fano37.SZ := perp_perp' _
  have hmem : ∀ k < 10, vecOf (getN FZgens k) ∈ Submodule.span (ZMod 2) fZs :=
    fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have hd := decompG (perp fano37.SZ) FI1 FJ1 (fun i => vecOf (getN Fg1L i)) (fun j => vecOf (getN Fy1L j))
    (fun i => by rw [hpp]; exact Fg1_mem i) FgI1 Fy1_mem FyJ1 Fcov1 z (by rw [hpp]; exact hz)
  rw [hd]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [Fg1_eq]
  exact xorSel_mem _ _ _ 10 hmem 10 le_rfl

def GX : Finset (V × V) := (List.ofFn fun k : Fin 26 => (vecOf (getN FXgens k), (0 : V))).toFinset
def GZ : Finset (V × V) := (List.ofFn fun k : Fin 10 => ((0 : V), vecOf (getN FZgens k))).toFinset

lemma pairWt_left (v : V) : CSSCode.pairWt (v, (0 : V)) = wt v := by
  unfold CSSCode.pairWt wt supp pauliSupp
  congr 1; ext q; simp

lemma pairWt_right (v : V) : CSSCode.pairWt ((0 : V), v) = wt v := by
  unfold CSSCode.pairWt wt supp pauliSupp
  congr 1; ext q; simp

lemma FXgens_wt : ∀ k : Fin 26, pcR 37 (getN FXgens k) ≤ 10 := by decide +kernel
lemma FZgens_wt : ∀ k : Fin 10, pcR 37 (getN FZgens k) ≤ 10 := by decide +kernel

theorem C6 : ∃ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
    Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = fano37.stabPairs ∧
      ∀ g ∈ G, CSSCode.pairWt g ≤ 10 := by
  refine ⟨GX ∪ GZ, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro g hg
      rw [Finset.coe_union, Set.mem_union] at hg
      rcases hg with hg | hg
      · rw [Finset.mem_coe, GX, List.mem_toFinset, List.mem_ofFn] at hg
        obtain ⟨k, rfl⟩ := hg
        exact Submodule.mem_prod.mpr ⟨FXgens_mem k, Submodule.zero_mem _⟩
      · rw [Finset.mem_coe, GZ, List.mem_toFinset, List.mem_ofFn] at hg
        obtain ⟨k, rfl⟩ := hg
        exact Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, FZgens_mem k⟩
    · intro p hp
      obtain ⟨hx, hz⟩ := Submodule.mem_prod.mp hp
      have hxs := span_X p.1 hx
      have hzs := span_Z p.2 hz
      have h1 : LinearMap.inl (ZMod 2) V V p.1 ∈
          Submodule.span (ZMod 2) ((GX ∪ GZ : Finset (V × V)) : Set (V × V)) := by
        apply Submodule.span_mono (s := LinearMap.inl (ZMod 2) V V '' fXs)
        · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
          rw [Finset.coe_union, Set.mem_union]; left
          rw [Finset.mem_coe, GX, List.mem_toFinset, List.mem_ofFn]
          exact ⟨k, rfl⟩
        · rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem hxs
      have h2 : LinearMap.inr (ZMod 2) V V p.2 ∈
          Submodule.span (ZMod 2) ((GX ∪ GZ : Finset (V × V)) : Set (V × V)) := by
        apply Submodule.span_mono (s := LinearMap.inr (ZMod 2) V V '' fZs)
        · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
          rw [Finset.coe_union, Set.mem_union]; right
          rw [Finset.mem_coe, GZ, List.mem_toFinset, List.mem_ofFn]
          exact ⟨k, rfl⟩
        · rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem hzs
      have := Submodule.add_mem _ h1 h2
      convert this using 1
      simp
  · intro g hg
    rw [Finset.mem_union] at hg
    rcases hg with hg | hg
    · rw [GX, List.mem_toFinset, List.mem_ofFn] at hg
      obtain ⟨k, rfl⟩ := hg
      rw [pairWt_left, wt_vecOf]; exact FXgens_wt k
    · rw [GZ, List.mem_toFinset, List.mem_ofFn] at hg
      obtain ⟨k, rfl⟩ := hg
      rw [pairWt_right, wt_vecOf]; exact FZgens_wt k

/-! ## fano37: validity, logical qubits, distance -/

lemma valid_re (C : CSSCode (Fin 15 ⊕ Fin 22)) (h : C.IsValid) : (C.reindex eF).IsValid := by
  intro x hx
  show x ∈ perp (C.SZ.map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm))
  rw [GhzRe.mem_perp_reindex]
  have hx' : x ∈ C.SX.map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm) := hx
  rw [GhzRe.mem_reindex_map] at hx'
  exact h hx'

lemma numLogical_re (C : CSSCode (Fin 15 ⊕ Fin 22)) : (C.reindex eF).numLogical = C.numLogical := by
  unfold CSSCode.numLogical
  have h1 : perp (C.reindex eF).SZ =
      (perp C.SZ).map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm) := by
    ext v
    rw [show (C.reindex eF).SZ = C.SZ.map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm) from rfl,
      GhzRe.mem_perp_reindex, GhzRe.mem_reindex_map]
  rw [h1]
  have e1 : (perp C.SZ).map (LinearMap.funLeft (ZMod 2) (ZMod 2) eF.symm) =
      (perp C.SZ).map ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eF.symm) :
        BVec (Fin 15 ⊕ Fin 22) →ₗ[ZMod 2] BVec (Fin 37)) := rfl
  have e2 : (C.reindex eF).SX =
      C.SX.map ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eF.symm) :
        BVec (Fin 15 ⊕ Fin 22) →ₗ[ZMod 2] BVec (Fin 37)) := rfl
  rw [e1, e2, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

lemma allPlus_stab : (allPlus (Fin 22)).IsStabilizerState := by
  show (⊤ : Submodule (ZMod 2) (BVec (Fin 22))) = perp ⊥
  ext x
  simp only [Submodule.mem_top, true_iff]
  intro y hy
  rw [Submodule.mem_bot] at hy
  subst hy; show (0 : BVec (Fin 22)) ⬝ᵥ x = 0; simp

lemma allPlus_num : (allPlus (Fin 22)).numLogical = 0 := by
  unfold CSSCode.numLogical
  have : perp (allPlus (Fin 22)).SZ = (allPlus (Fin 22)).SX := allPlus_stab.symm
  rw [this, Nat.sub_self]

theorem C7 : fano37.IsValid :=
  valid_re _ (eq_11_12 qrm15 (allPlus (Fin 22)) qrm15_valid allPlus_valid ghzM 0).1

theorem C8 : fano37.numLogical = 1 := by
  unfold fano37
  rw [numLogical_re, (eq_11_12 qrm15 (allPlus (Fin 22)) qrm15_valid allPlus_valid ghzM 0).2.2.1,
    allPlus_num, qrm15_props.2.1]

lemma hz0 : (lab [1, 8, 9] : BVec (Fin 15)) ∈ qrm15.LZ := by
  obtain ⟨-, -, hperp, hSZ, -⟩ := qrm15_props
  refine ⟨(hperp _).mpr (by decide), fun h => ?_⟩
  have := ((hSZ _).mp h).2
  revert this
  decide

lemma fano_dZQ : (coupledCode qrm15 (allPlus (Fin 22)) ghzM 0).dZ = 7 := by
  rw [GhzRe.dZ_coupled _ _ allPlus_stab]
  obtain ⟨hg1, hg2, -⟩ := ghz37_distance
  apply le_antisymm
  · calc (⨅ z ∈ qrm15.LZ, ⨅ y ∈ (allPlus (Fin 22)).SZ,
          (wt (inrVec y + zImage ghzM z) : ℕ∞))
        ≤ ⨅ y ∈ (allPlus (Fin 22)).SZ, (wt (inrVec y + zImage ghzM (lab [1, 8, 9])) : ℕ∞) :=
          iInf₂_le _ hz0
      _ ≤ (wt (inrVec (0 : BVec (Fin 22)) + zImage ghzM (lab [1, 8, 9])) : ℕ∞) :=
          iInf₂_le _ (Submodule.zero_mem _)
      _ = 7 := by
          unfold zImage
          rw [GhzRe.ghzMT_mulVec]
          have : wt (inrVec (0 : BVec (Fin 22)) + joinVec (lab [1, 8, 9] : BVec (Fin 15))
              (fun q => (lab [1, 8, 9] : BVec (Fin 15)) (GhzRe.seedOf q))) = 7 := by decide
          rw [this]; rfl
  · apply le_iInf₂
    intro z hz
    apply le_iInf₂
    intro y hy
    rw [show y = 0 from (Submodule.mem_bot _).mp hy]
    have h1 : (gammaCost z : ℕ∞) ≤ (wt (inrVec (0 : BVec (Fin 22)) + zImage ghzM z) : ℕ∞) := by
      rw [← hg1 z hz]; exact iInf₂_le _ (Submodule.zero_mem _)
    have h2 : (7 : ℕ∞) ≤ gammaCost z := by rw [← hg2]; exact iInf₂_le _ hz
    exact h2.trans h1

lemma fano_dXQ : (coupledCode qrm15 (allPlus (Fin 22)) ghzM 0).dX = 7 := by
  obtain ⟨-, hlow, -, hup⟩ := seed_support qrm15 (allPlus (Fin 22)) qrm15_valid allPlus_stab ghzM 0
  have hdX : qrm15.dX = 7 := qrm15_props.2.2.2.2.2.2.2.2.2.1
  apply le_antisymm
  · rw [← hdX]; exact hup _ allPlus_valid
  · rw [← hdX]; exact hlow GhzRe.disj

theorem C9 : fano37.dist = 7 := by
  unfold CSSCode.dist fano37
  rw [GhzRe.dX_reindex, GhzRe.dZ_reindex, fano_dXQ, fano_dZQ]; rfl

theorem C3 : ∀ c ∈ q37XChecks ++ q37ZChecks, wt (lab c : BVec (Fin 37)) ≤ 8 := by decide +kernel
theorem C4 : ∃ c ∈ q37XChecks ++ q37ZChecks, wt (lab c : BVec (Fin 37)) = 8 := by decide +kernel
theorem C10 : ∀ i, (setF ghzM i).card ≤ 3 := by decide +kernel

end Q37Aux

open Q37Aux in
theorem solution :
    (∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = ghz37.stabPairs →
        ∃ g ∈ G, 8 ≤ CSSCode.pairWt g) ∧
    (∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = q37.stabPairs →
        ∃ g ∈ G, 8 ≤ CSSCode.pairWt g) ∧
    (∀ c ∈ q37XChecks ++ q37ZChecks, wt (lab c : BVec (Fin 37)) ≤ 8) ∧
    (∃ c ∈ q37XChecks ++ q37ZChecks, wt (lab c : BVec (Fin 37)) = 8) ∧
    (∀ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = fano37.stabPairs →
        ∃ g ∈ G, 10 ≤ CSSCode.pairWt g) ∧
    (∃ G : Finset (BVec (Fin 37) × BVec (Fin 37)),
      Submodule.span (ZMod 2) (G : Set (BVec (Fin 37) × BVec (Fin 37))) = fano37.stabPairs ∧
        ∀ g ∈ G, CSSCode.pairWt g ≤ 10) ∧
    fano37.IsValid ∧ fano37.numLogical = 1 ∧ fano37.dist = 7 ∧
    ∀ i, (setF ghzM i).card ≤ 3 :=
  ⟨C1, C2, C3, C4, C5, C6, C7, C8, C9, C10⟩
