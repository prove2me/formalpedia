-- Prove2me | solution 1 for AutLimits.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:42:00.494273+00:00
-- url     : https://prove2.me/submissions/6f377ed7-4256-4684-a2cf-c74ef26fd1c5

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

set_option linter.unusedSectionVars false

namespace P2M_443ae856

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma dotForm_apply (x y : Q → ZMod 2) : dotForm Q x y = x ⬝ᵥ y := by
  simp [dotForm, Matrix.toBilin'_apply']

lemma mem_dotPerp {W : Submodule (ZMod 2) (Q → ZMod 2)} {y : Q → ZMod 2} :
    y ∈ dotPerp W ↔ ∀ w ∈ W, w ⬝ᵥ y = 0 := by
  simp [dotPerp, dotForm_apply]

lemma dotForm_nondeg : (dotForm Q).Nondegenerate := by
  unfold dotForm
  exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

lemma dotForm_refl : (dotForm Q).IsRefl := by
  intro x y h
  rw [dotForm_apply] at *
  rw [dotProduct_comm]; exact h

lemma finrank_dotPerp (W : Submodule (ZMod 2) (Q → ZMod 2)) :
    Module.finrank (ZMod 2) (dotPerp W) = Fintype.card Q - Module.finrank (ZMod 2) W := by
  unfold dotPerp
  rw [LinearMap.BilinForm.finrank_orthogonal dotForm_nondeg]
  simp

lemma dotPerp_dotPerp (W : Submodule (ZMod 2) (Q → ZMod 2)) :
    dotPerp (dotPerp W) = W := by
  unfold dotPerp
  exact LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondeg dotForm_refl W

lemma dotPerp_antitone {U V : Submodule (ZMod 2) (Q → ZMod 2)} (h : U ≤ V) :
    dotPerp V ≤ dotPerp U :=
  LinearMap.BilinForm.orthogonal_le h

lemma dotPerp_sup (U V : Submodule (ZMod 2) (Q → ZMod 2)) :
    dotPerp (U ⊔ V) = dotPerp U ⊓ dotPerp V := by
  apply le_antisymm
  · exact le_inf (dotPerp_antitone le_sup_left) (dotPerp_antitone le_sup_right)
  · intro y hy
    obtain ⟨hU, hV⟩ := Submodule.mem_inf.1 hy
    rw [mem_dotPerp] at hU hV ⊢
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    rw [add_dotProduct, hU u hu, hV v hv, add_zero]

lemma symp_eq (u w : BVec Q) :
    symp u w = xPart u ⬝ᵥ zPart w + zPart u ⬝ᵥ xPart w := by
  simp only [symp, sympForm, omegaMat, Matrix.toBilin'_apply']
  rw [Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, xPart, zPart]

@[simp] lemma xPart_elim (x z : Q → ZMod 2) : xPart (Sum.elim x z : BVec Q) = x := rfl
@[simp] lemma zPart_elim (x z : Q → ZMod 2) : zPart (Sum.elim x z : BVec Q) = z := rfl

lemma finrank_space {k : ℕ} (C : CSSCode Q k) :
    Module.finrank (ZMod 2) C.space =
      Module.finrank (ZMod 2) C.cx + Module.finrank (ZMod 2) C.cz := by
  let e : C.space ≃ₗ[ZMod 2] (C.cx × C.cz) :=
    { toFun := fun v => (⟨xPart v.1, ((C.space_eq v.1).1 v.2).1⟩,
        ⟨zPart v.1, ((C.space_eq v.1).1 v.2).2⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, (C.space_eq _).2 ⟨p.1.2, p.2.2⟩⟩
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl
      left_inv := by intro v; ext p; cases p <;> rfl
      right_inv := by intro p; rfl }
  rw [e.finrank_eq, Module.finrank_prod]

lemma cx_cz_orth {k : ℕ} (C : CSSCode Q k) {x z : Q → ZMod 2} (hx : x ∈ C.cx)
    (hz : z ∈ C.cz) : x ⬝ᵥ z = 0 := by
  have h1 : (Sum.elim x 0 : BVec Q) ∈ C.space := (C.space_eq _).2 ⟨hx, C.cz.zero_mem⟩
  have h2 : (Sum.elim 0 z : BVec Q) ∈ C.space := (C.space_eq _).2 ⟨C.cx.zero_mem, hz⟩
  have := C.isotropic _ h1 _ h2
  rw [symp_eq] at this
  simpa using this

lemma cx_le_perp_cz {k : ℕ} (C : CSSCode Q k) : C.cx ≤ dotPerp C.cz :=
  fun _ hx => mem_dotPerp.2 fun _ hz => by rw [dotProduct_comm]; exact cx_cz_orth C hx hz

lemma cz_le_perp_cx {k : ℕ} (C : CSSCode Q k) : C.cz ≤ dotPerp C.cx :=
  fun _ hz => mem_dotPerp.2 fun _ hx => cx_cz_orth C hx hz

/-! ### Permutations -/

lemma permVec_apply (σ : Equiv.Perm Q) (x : Q → ZMod 2) (i : Q) :
    permVec σ x i = x (σ.symm i) := rfl

lemma dot_perm (σ : Equiv.Perm Q) (x y : Q → ZMod 2) :
    permVec σ x ⬝ᵥ permVec σ y = x ⬝ᵥ y := by
  simp only [dotProduct, permVec_apply]
  exact Equiv.sum_comp σ.symm (fun j => x j * y j)

lemma permVec_inj (σ : Equiv.Perm Q) : Function.Injective (permVec σ) := by
  intro x y h
  funext i
  have := congrFun h (σ i)
  simpa [permVec_apply] using this

lemma finrank_map_perm (σ : Equiv.Perm Q) (U : Submodule (ZMod 2) (Q → ZMod 2)) :
    Module.finrank (ZMod 2) (U.map (permVec σ)) = Module.finrank (ZMod 2) U :=
  LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm) U

lemma perp_map (σ : Equiv.Perm Q) (U : Submodule (ZMod 2) (Q → ZMod 2)) :
    (dotPerp U).map (permVec σ) = dotPerp (U.map (permVec σ)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_dotPerp] at hy
    rw [mem_dotPerp]
    rintro _ ⟨u, hu, rfl⟩
    rw [dot_perm]; exact hy u hu
  · rw [finrank_map_perm, finrank_dotPerp, finrank_dotPerp, finrank_map_perm]

lemma map_inf_perm (σ : Equiv.Perm Q) (U V : Submodule (ZMod 2) (Q → ZMod 2)) :
    (U ⊓ V).map (permVec σ) = U.map (permVec σ) ⊓ V.map (permVec σ) :=
  Submodule.map_inf _ (permVec_inj σ)

lemma permMat_mulVec (σ : Equiv.Perm Q) (v : BVec Q) (p : Q ⊕ Q) :
    (permMat σ *ᵥ v) p = v (Sum.map σ.symm σ.symm p) := by
  simp only [permMat, mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map σ.symm σ.symm p)]
  · simp [Sum.map_map]
  · intro q _ hq
    rw [if_neg, zero_mul]
    rintro rfl
    apply hq
    simp [Sum.map_map]
  · simp

lemma xPart_permMat (σ : Equiv.Perm Q) (v : BVec Q) :
    xPart (permMat σ *ᵥ v) = permVec σ (xPart v) := by
  funext i
  rw [permVec_apply]
  simp only [xPart, permMat_mulVec, Sum.map_inl]

lemma zPart_permMat (σ : Equiv.Perm Q) (v : BVec Q) :
    zPart (permMat σ *ᵥ v) = permVec σ (zPart v) := by
  funext i
  rw [permVec_apply]
  simp only [zPart, permMat_mulVec, Sum.map_inr]

lemma cx_map_le {k : ℕ} (C : CSSCode Q k) (σ : Equiv.Perm Q)
    (h : Preserves C.toStabilizerCode (permMat σ)) : C.cx.map (permVec σ) ≤ C.cx := by
  rintro _ ⟨x, hx, rfl⟩
  have hv : (Sum.elim x 0 : BVec Q) ∈ C.space := (C.space_eq _).2 ⟨hx, C.cz.zero_mem⟩
  have hv' : Matrix.toLin' (permMat σ) (Sum.elim x 0 : BVec Q) ∈ C.space := by
    have : Matrix.toLin' (permMat σ) (Sum.elim x 0 : BVec Q) ∈
        C.space.map (Matrix.toLin' (permMat σ)) := Submodule.mem_map_of_mem hv
    unfold Preserves at h
    rwa [h] at this
  rw [Matrix.toLin'_apply] at hv'
  have := ((C.space_eq _).1 hv').1
  rwa [xPart_permMat] at this

lemma cz_map_le {k : ℕ} (C : CSSCode Q k) (σ : Equiv.Perm Q)
    (h : Preserves C.toStabilizerCode (permMat σ)) : C.cz.map (permVec σ) ≤ C.cz := by
  rintro _ ⟨z, hz, rfl⟩
  have hv : (Sum.elim 0 z : BVec Q) ∈ C.space := (C.space_eq _).2 ⟨C.cx.zero_mem, hz⟩
  have hv' : Matrix.toLin' (permMat σ) (Sum.elim 0 z : BVec Q) ∈ C.space := by
    have : Matrix.toLin' (permMat σ) (Sum.elim 0 z : BVec Q) ∈
        C.space.map (Matrix.toLin' (permMat σ)) := Submodule.mem_map_of_mem hv
    unfold Preserves at h
    rwa [h] at this
  rw [Matrix.toLin'_apply] at hv'
  have := ((C.space_eq _).1 hv').2
  rwa [zPart_permMat] at this

lemma perm_part {k : ℕ} (C : CSSCode Q k) (σ : Equiv.Perm Q)
    (h : Preserves C.toStabilizerCode (permMat σ)) :
    (Wsp C).map (permVec σ) = Wsp C ∧ (Tcap C).map (permVec σ) = Tcap C ∧
      C.cx.map (permVec σ) = C.cx ∧ C.cz.map (permVec σ) = C.cz ∧
      (Wsp C ⊔ C.cx).map (permVec σ) = Wsp C ⊔ C.cx ∧
      ((dotPerp C.cz) ⊓ dotPerp (Wsp C)).map (permVec σ) =
        (dotPerp C.cz) ⊓ dotPerp (Wsp C) := by
  have hx : C.cx.map (permVec σ) = C.cx :=
    Submodule.eq_of_le_of_finrank_eq (cx_map_le C σ h) (finrank_map_perm σ _)
  have hz : C.cz.map (permVec σ) = C.cz :=
    Submodule.eq_of_le_of_finrank_eq (cz_map_le C σ h) (finrank_map_perm σ _)
  have hW : (Wsp C).map (permVec σ) = Wsp C := by
    rw [Wsp, map_inf_perm, perp_map, perp_map, hx, hz]
  refine ⟨hW, ?_, hx, hz, ?_, ?_⟩
  · rw [Tcap, map_inf_perm, hx, hz]
  · rw [Submodule.map_sup, hW, hx]
  · rw [map_inf_perm, perp_map, perp_map, hz, hW]

/-! ### Structure of the subspaces -/

lemma perp_W {k : ℕ} (C : CSSCode Q k) : dotPerp (Wsp C) = C.cx ⊔ C.cz := by
  rw [Wsp, ← dotPerp_sup, dotPerp_dotPerp]

lemma Lam_eq {k : ℕ} (C : CSSCode Q k) :
    dotPerp C.cz ⊓ dotPerp (Wsp C) = C.cx ⊔ Rz C := by
  rw [perp_W, inf_comm, sup_inf_assoc_of_le _ (cx_le_perp_cz C)]
  rfl

lemma Rz_le_W {k : ℕ} (C : CSSCode Q k) : Rz C ≤ Wsp C :=
  fun _ hu => ⟨cz_le_perp_cx C hu.1, hu.2⟩

lemma T_le_Rx {k : ℕ} (C : CSSCode Q k) : Tcap C ≤ Rx C :=
  fun _ hu => ⟨hu.1, cz_le_perp_cx C hu.2⟩

lemma cx_inf_Rz {k : ℕ} (C : CSSCode Q k) : C.cx ⊓ Rz C = Tcap C := by
  apply le_antisymm
  · exact fun _ hu => ⟨hu.1, hu.2.1⟩
  · exact fun _ hu => ⟨hu.1, hu.2, cx_le_perp_cz C hu.1⟩

lemma W_inf_cx {k : ℕ} (C : CSSCode Q k) : Wsp C ⊓ C.cx = Rx C := by
  apply le_antisymm
  · exact fun _ hu => ⟨hu.2, hu.1.1⟩
  · exact fun _ hu => ⟨⟨hu.2, cx_le_perp_cz C hu.1⟩, hu.1⟩

lemma psd_dims {k : ℕ} (C : CSSCode Q k) (hC : IsPSD C) :
    Module.finrank (ZMod 2) C.cz = Module.finrank (ZMod 2) C.cx ∧
      Module.finrank (ZMod 2) (Rz C) = Module.finrank (ZMod 2) (Rx C) := by
  obtain ⟨π, h1, _⟩ := hC
  refine ⟨by rw [← h1, finrank_map_perm], ?_⟩
  have : (Rx C).map (permVec π) = Rz C := by
    rw [Rx, map_inf_perm, perp_map, h1]
    rfl
  rw [← this, finrank_map_perm]

end P2M_443ae856

open P2M_443ae856

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : IsPSD C) :
    Tcap C ≤ C.cx ∧ Tcap C ≤ C.cz ∧
    (∀ σ : Equiv.Perm Q, Preserves C.toStabilizerCode (permMat σ) →
      (Wsp C).map (permVec σ) = Wsp C ∧ (Tcap C).map (permVec σ) = Tcap C ∧
      C.cx.map (permVec σ) = C.cx ∧ C.cz.map (permVec σ) = C.cz ∧
      (Wsp C ⊔ C.cx).map (permVec σ) = Wsp C ⊔ C.cx ∧
      ((dotPerp C.cz) ⊓ dotPerp (Wsp C)).map (permVec σ) = (dotPerp C.cz) ⊓ dotPerp (Wsp C)) ∧
    C.cx ≤ dotPerp C.cz ⊓ dotPerp (Wsp C) ∧
    dotPerp C.cz ⊓ dotPerp (Wsp C) ≤ Wsp C ⊔ C.cx ∧
    Wsp C ⊔ C.cx ≤ dotPerp C.cz ∧
    Module.finrank (ZMod 2) ↥(dotPerp C.cz ⊓ dotPerp (Wsp C)) =
      Module.finrank (ZMod 2) C.cx + mDim C ∧
    Module.finrank (ZMod 2) ↥(Wsp C ⊔ C.cx) + mDim C = Module.finrank (ZMod 2) C.cx + k ∧
    (∀ w ∈ Wsp C, ∀ w' ∈ Wsp C, ∀ u ∈ Wsp C, ∀ u' ∈ Wsp C,
      w - u ∈ dotPerp C.cz ⊓ dotPerp (Wsp C) → w' - u' ∈ dotPerp C.cz ⊓ dotPerp (Wsp C) →
      dotForm Q w w' = dotForm Q u u') ∧
    (∀ w ∈ Wsp C, (∀ w' ∈ Wsp C, dotForm Q w w' = 0) → w ∈ dotPerp C.cz ⊓ dotPerp (Wsp C)) := by
  obtain ⟨hdz, hdR⟩ := psd_dims C hC
  have hTR : Module.finrank (ZMod 2) (Tcap C) ≤ Module.finrank (ZMod 2) (Rx C) :=
    Submodule.finrank_mono (T_le_Rx C)
  have hm : mDim C = Module.finrank (ZMod 2) (Rx C) - Module.finrank (ZMod 2) (Tcap C) := rfl
  refine ⟨inf_le_left, inf_le_right, fun σ hσ => perm_part C σ hσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C_x ≤ Λ`
    refine le_inf (cx_le_perp_cz C) (fun x hx => mem_dotPerp.2 fun w hw => ?_)
    rw [dotProduct_comm]
    exact (mem_dotPerp.1 hw.1) x hx
  · -- `Λ ≤ W + C_x`
    rw [Lam_eq]
    exact sup_le le_sup_right ((Rz_le_W C).trans le_sup_left)
  · exact sup_le inf_le_right (cx_le_perp_cz C)
  · -- `dim Λ = dim C_x + m`
    rw [Lam_eq]
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.cx (Rz C)
    rw [cx_inf_Rz] at h
    omega
  · -- `dim (W + C_x) + m = dim C_x + k`
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Wsp C) C.cx
    rw [W_inf_cx] at h1
    have h2 : Module.finrank (ZMod 2) (Wsp C) =
        Fintype.card Q - Module.finrank (ZMod 2) (C.cx ⊔ C.cz : Submodule (ZMod 2) _) := by
      rw [Wsp, ← dotPerp_sup, finrank_dotPerp]
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq C.cx C.cz
    have h4 : Module.finrank (ZMod 2) (C.cx ⊔ C.cz : Submodule (ZMod 2) _) ≤ Fintype.card Q := by
      have := Submodule.finrank_le (C.cx ⊔ C.cz)
      simpa using this
    have h5 := C.finrank_add
    have h6 := finrank_space C
    have h7 : Tcap C = C.cx ⊓ C.cz := rfl
    rw [← h7] at h3
    rw [hm]
    omega
  · intro w hw w' hw' u hu u' hu' h1 h2
    rw [dotForm_apply, dotForm_apply]
    have e1 := (mem_dotPerp.1 h1.2) w' hw'
    have e2 := (mem_dotPerp.1 h2.2) u hu
    rw [dotProduct_sub, sub_eq_zero] at e1 e2
    rw [dotProduct_comm, e1, dotProduct_comm, e2]
  · intro w hw h
    refine ⟨hw.2, mem_dotPerp.2 fun y hy => ?_⟩
    rw [dotProduct_comm, ← dotForm_apply]
    exact h y hy
