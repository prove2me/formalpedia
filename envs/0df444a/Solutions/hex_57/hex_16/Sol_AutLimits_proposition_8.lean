-- Prove2me | solution 1 for AutLimits.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:14:43.988684+00:00
-- url     : https://prove2.me/submissions/888e4251-c223-476d-9b33-9d3250b12531

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

set_option linter.unusedSectionVars false

namespace P2M_5716ba83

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

@[simp] lemma xPart_elim (x z : Q → ZMod 2) : xPart (Sum.elim x z : BVec Q) = x := rfl
@[simp] lemma zPart_elim (x z : Q → ZMod 2) : zPart (Sum.elim x z : BVec Q) = z := rfl

lemma symp_eq (u w : BVec Q) :
    symp u w = xPart u ⬝ᵥ zPart w + zPart u ⬝ᵥ xPart w := by
  simp only [symp, sympForm, omegaMat, Matrix.toBilin'_apply']
  rw [Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, xPart, zPart]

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

/-! ### Structure of the subspaces -/

lemma perp_W {k : ℕ} (C : CSSCode Q k) : dotPerp (Wsp C) = C.cx ⊔ C.cz := by
  rw [Wsp, ← dotPerp_sup, dotPerp_dotPerp]

lemma Rx_le_W {k : ℕ} (C : CSSCode Q k) : Rx C ≤ Wsp C :=
  fun _ hu => ⟨hu.2, cx_le_perp_cz C hu.1⟩

lemma Rz_le_W {k : ℕ} (C : CSSCode Q k) : Rz C ≤ Wsp C :=
  fun _ hu => ⟨cz_le_perp_cx C hu.1, hu.2⟩

lemma RxRz_le_W {k : ℕ} (C : CSSCode Q k) : Rx C ⊔ Rz C ≤ Wsp C :=
  sup_le (Rx_le_W C) (Rz_le_W C)

lemma T_le_Rx {k : ℕ} (C : CSSCode Q k) : Tcap C ≤ Rx C :=
  fun _ hu => ⟨hu.1, cz_le_perp_cx C hu.2⟩

lemma T_le_W {k : ℕ} (C : CSSCode Q k) : Tcap C ≤ Wsp C :=
  fun _ hu => ⟨cz_le_perp_cx C hu.2, cx_le_perp_cz C hu.1⟩

lemma T_eq {k : ℕ} (C : CSSCode Q k) : Tcap C = Rx C ⊓ Rz C := by
  apply le_antisymm
  · intro x hx
    exact ⟨⟨hx.1, cz_le_perp_cx C hx.2⟩, ⟨hx.2, cx_le_perp_cz C hx.1⟩⟩
  · intro x hx
    exact ⟨hx.1.1, hx.2.1⟩

lemma psd_dims {k : ℕ} (C : CSSCode Q k) (hC : IsPSD C) :
    Module.finrank (ZMod 2) C.cz = Module.finrank (ZMod 2) C.cx ∧
      Module.finrank (ZMod 2) (Rz C) = Module.finrank (ZMod 2) (Rx C) := by
  obtain ⟨π, h1, _⟩ := hC
  refine ⟨by rw [← h1, finrank_map_perm], ?_⟩
  have : (Rx C).map (permVec π) = Rz C := by
    rw [Rx, map_inf_perm, perp_map, h1]
    rfl
  rw [← this, finrank_map_perm]

lemma finrank_W {k : ℕ} (C : CSSCode Q k) :
    Module.finrank (ZMod 2) (Wsp C) = k + Module.finrank (ZMod 2) (Tcap C) := by
  have h2 : Module.finrank (ZMod 2) (Wsp C) =
      Fintype.card Q - Module.finrank (ZMod 2) (C.cx ⊔ C.cz : Submodule (ZMod 2) _) := by
    rw [Wsp, ← dotPerp_sup, finrank_dotPerp]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq C.cx C.cz
  have h5 := C.finrank_add
  have h6 := finrank_space C
  have h7 : Tcap C = C.cx ⊓ C.cz := rfl
  rw [← h7] at h3
  omega

lemma rad_iff {k : ℕ} (C : CSSCode Q k) (u : Q → ZMod 2) (hu : u ∈ Wsp C) :
    (∀ v ∈ Wsp C, dotForm Q u v = 0) ↔ u ∈ Rx C ⊔ Rz C := by
  constructor
  · intro h
    have hu' : u ∈ dotPerp (Wsp C) := mem_dotPerp.2 fun w hw => by
      rw [dotProduct_comm, ← dotForm_apply]; exact h w hw
    rw [perp_W] at hu'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu'
    refine Submodule.mem_sup.2 ⟨a, Submodule.mem_inf.2 ⟨ha, ?_⟩, b, Submodule.mem_inf.2 ⟨hb, ?_⟩, rfl⟩
    · rw [mem_dotPerp]
      intro w hw
      have e1 : w ⬝ᵥ (a + b) = 0 := (mem_dotPerp.1 hu.1) w hw
      have e2 : w ⬝ᵥ b = 0 := cx_cz_orth C hw hb
      rw [dotProduct_add, e2, add_zero] at e1
      exact e1
    · rw [mem_dotPerp]
      intro w hw
      have e1 : w ⬝ᵥ (a + b) = 0 := (mem_dotPerp.1 hu.2) w hw
      have e2 : w ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact cx_cz_orth C ha hw
      rw [dotProduct_add, e2, zero_add] at e1
      exact e1
  · intro h v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    rw [dotForm_apply, add_dotProduct, (mem_dotPerp.1 hv.1) a ha.1,
      (mem_dotPerp.1 hv.2) b hb.1, add_zero]

lemma rad_eq {k : ℕ} (C : CSSCode Q k) : Wsp C ⊓ dotPerp (Wsp C) = Rx C ⊔ Rz C := by
  ext x
  constructor
  · rintro ⟨hxW, hxp⟩
    refine (rad_iff C x hxW).1 fun v hv => ?_
    rw [dotForm_apply, dotProduct_comm]
    exact (mem_dotPerp.1 hxp) v hv
  · intro hx
    have hxW : x ∈ Wsp C := RxRz_le_W C hx
    refine ⟨hxW, mem_dotPerp.2 fun w hw => ?_⟩
    rw [dotProduct_comm, ← dotForm_apply]
    exact (rad_iff C x hxW).2 hx w hw

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

lemma zmod2_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x; decide

lemma self_dot (u : Q → ZMod 2) : u ⬝ᵥ u = onesVec Q ⬝ᵥ u := by
  simp only [dotProduct, onesVec, one_mul]
  exact Finset.sum_congr rfl fun i _ => zmod2_mul_self (u i)

lemma alt_iff {k : ℕ} (C : CSSCode Q k) :
    (∀ u ∈ Wsp C, dotForm Q u u = 0) ↔ onesVec Q ∈ C.cx ⊔ C.cz := by
  rw [← perp_W, mem_dotPerp]
  refine forall₂_congr fun u _ => ?_
  rw [dotForm_apply, self_dot, dotProduct_comm]

/-! ### Nondegenerate alternating forms have even rank -/

lemma even_rank_aux : ∀ (d : ℕ) (W : Submodule (ZMod 2) (Q → ZMod 2)),
    Module.finrank (ZMod 2) W = d → (∀ u ∈ W, u ⬝ᵥ u = 0) →
    Even (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) ↥(W ⊓ dotPerp W)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W hd halt
  by_cases hW : W ≤ dotPerp W
  · rw [inf_eq_left.2 hW, Nat.sub_self]; exact ⟨0, rfl⟩
  · obtain ⟨u, huW, hu⟩ := SetLike.not_le_iff_exists.1 hW
    rw [mem_dotPerp] at hu
    push Not at hu
    obtain ⟨v, hvW, hvu⟩ := hu
    have hvu1 : v ⬝ᵥ u = 1 := zmod2_ne_zero _ hvu
    have huv1 : u ⬝ᵥ v = 1 := by rw [dotProduct_comm]; exact hvu1
    have huu : u ⬝ᵥ u = 0 := halt u huW
    have hvv : v ⬝ᵥ v = 0 := halt v hvW
    let f : (Q → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
      LinearMap.prod (dotForm Q u) (dotForm Q v)
    have hf : ∀ x, f x = (u ⬝ᵥ x, v ⬝ᵥ x) := by
      intro x
      show ((dotForm Q) u x, (dotForm Q) v x) = _
      rw [dotForm_apply, dotForm_apply]
    set W' : Submodule (ZMod 2) (Q → ZMod 2) := W ⊓ LinearMap.ker f with hW'
    have memW' : ∀ x, x ∈ W' ↔ x ∈ W ∧ u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 := by
      intro x
      rw [hW', Submodule.mem_inf, LinearMap.mem_ker, hf, Prod.mk_eq_zero]
    -- dimension count
    have hdim : Module.finrank (ZMod 2) W' + 2 = Module.finrank (ZMod 2) W := by
      let g := f.comp W.subtype
      have hrange : LinearMap.range g = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨a, b⟩ -
        refine ⟨⟨b • u + a • v, W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW)⟩, ?_⟩
        simp only [g, LinearMap.comp_apply, Submodule.subtype_apply, hf, dotProduct_add,
          dotProduct_smul, smul_eq_mul, huu, huv1, hvu1, hvv]
        simp
      have hker : LinearMap.ker g = W'.comap W.subtype := by
        ext x
        simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.mem_comap, hW', Submodule.mem_inf, SetLike.coe_mem, true_and]
      have h1 := LinearMap.finrank_range_add_finrank_ker g
      rw [hrange, hker, finrank_top, (Submodule.comapSubtypeEquivOfLe
        (inf_le_left : W' ≤ W)).finrank_eq] at h1
      have h2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      have h3 : Module.finrank (ZMod 2) ↥W' = Module.finrank (ZMod 2) ↥(W ⊓ LinearMap.ker f) := rfl
      omega
    -- the radical is unchanged
    have hrad : W' ⊓ dotPerp W' = W ⊓ dotPerp W := by
      apply le_antisymm
      · rintro x ⟨hxW', hxp⟩
        obtain ⟨hxW, hux, hvx⟩ := (memW' x).1 hxW'
        refine ⟨hxW, mem_dotPerp.2 fun w hw => ?_⟩
        set w' := w - (v ⬝ᵥ w) • u - (u ⬝ᵥ w) • v with hw'
        have hw'W' : w' ∈ W' := by
          rw [memW']
          refine ⟨W.sub_mem (W.sub_mem hw (W.smul_mem _ huW)) (W.smul_mem _ hvW), ?_, ?_⟩
          · simp only [hw', dotProduct_sub, dotProduct_smul, smul_eq_mul, huu, huv1]
            ring
          · simp only [hw', dotProduct_sub, dotProduct_smul, smul_eq_mul, hvu1, hvv]
            ring
        have e1 : w' ⬝ᵥ x = 0 := (mem_dotPerp.1 hxp) w' hw'W'
        have hw_eq : w = w' + (v ⬝ᵥ w) • u + (u ⬝ᵥ w) • v := by
          rw [hw']; abel
        rw [hw_eq, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, e1, hux,
          hvx]
        simp
      · rintro x ⟨hxW, hxp⟩
        refine ⟨(memW' x).2 ⟨hxW, ?_, ?_⟩, dotPerp_antitone inf_le_left hxp⟩
        · exact (mem_dotPerp.1 hxp) u huW
        · exact (mem_dotPerp.1 hxp) v hvW
    have hlt : Module.finrank (ZMod 2) W' < d := by omega
    have hIH := ih _ hlt W' rfl (fun x hx => halt x ((memW' x).1 hx).1)
    rw [hrad] at hIH
    have hle : Module.finrank (ZMod 2) ↥(W ⊓ dotPerp W) ≤ Module.finrank (ZMod 2) W' := by
      rw [← hrad]; exact Submodule.finrank_mono inf_le_left
    have : Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) ↥(W ⊓ dotPerp W) =
        (Module.finrank (ZMod 2) W' - Module.finrank (ZMod 2) ↥(W ⊓ dotPerp W)) + 2 := by
      omega
    rw [this]
    exact hIH.add even_two

end P2M_5716ba83

open P2M_5716ba83

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : IsPSD C) :
    Tcap C = Rx C ⊓ Rz C ∧
    (∀ π : Equiv.Perm Q, C.cx.map (permVec π) = C.cz → C.cz.map (permVec π) = C.cx →
      (Rx C).map (permVec π) = Rz C ∧ (Rz C).map (permVec π) = Rx C ∧
      (Tcap C).map (permVec π) = Tcap C) ∧
    Module.finrank (ZMod 2) (Rx C) = Module.finrank (ZMod 2) (Rz C) ∧
    Tcap C ≤ Wsp C ∧
    Module.finrank (ZMod 2) (Wsp C ⧸ (Tcap C).comap (Wsp C).subtype) = k ∧
    (∀ u ∈ Wsp C, ∀ u' ∈ Wsp C, ∀ v ∈ Wsp C, ∀ v' ∈ Wsp C, u - u' ∈ Tcap C → v - v' ∈ Tcap C →
      dotForm Q u v = dotForm Q u' v') ∧
    Rx C ⊔ Rz C ≤ Wsp C ∧
    (∀ u ∈ Wsp C, (∀ v ∈ Wsp C, dotForm Q u v = 0) ↔ u ∈ Rx C ⊔ Rz C) ∧
    Module.finrank (ZMod 2) ↥(Rx C ⊔ Rz C) = Module.finrank (ZMod 2) (Tcap C) + 2 * mDim C ∧
    ((∀ u ∈ Wsp C, dotForm Q u u = 0) ↔ onesVec Q ∈ C.cx ⊔ C.cz) ∧
    (onesVec Q ∈ C.cx ⊔ C.cz → Even (Fintype.card Q) ∧ Even k ∧ Even (k - 2 * mDim C)) := by
  obtain ⟨hdz, hdR⟩ := psd_dims C hC
  have hTR : Module.finrank (ZMod 2) (Tcap C) ≤ Module.finrank (ZMod 2) (Rx C) :=
    Submodule.finrank_mono (T_le_Rx C)
  have hm : mDim C = Module.finrank (ZMod 2) (Rx C) - Module.finrank (ZMod 2) (Tcap C) := rfl
  have hRR : Module.finrank (ZMod 2) ↥(Rx C ⊔ Rz C) =
      Module.finrank (ZMod 2) (Tcap C) + 2 * mDim C := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Rx C) (Rz C)
    rw [← T_eq] at h
    omega
  refine ⟨T_eq C, ?_, hdR.symm, T_le_W C, ?_, ?_, RxRz_le_W C, fun u hu => rad_iff C u hu, hRR,
    alt_iff C, ?_⟩
  · intro π hx hz
    refine ⟨?_, ?_, ?_⟩
    · rw [Rx, map_inf_perm, perp_map, hx]; rfl
    · rw [Rz, map_inf_perm, perp_map, hz]; rfl
    · rw [Tcap, map_inf_perm, hx, hz]
      exact inf_comm _ _
  · have h1 := Submodule.finrank_quotient_add_finrank ((Tcap C).comap (Wsp C).subtype)
    rw [(Submodule.comapSubtypeEquivOfLe (T_le_W C)).finrank_eq, finrank_W] at h1
    omega
  · intro u hu u' hu' v hv v' hv' h1 h2
    rw [dotForm_apply, dotForm_apply]
    have e1 : (u - u') ⬝ᵥ v = 0 := (mem_dotPerp.1 hv.1) _ h1.1
    have e2 : (v - v') ⬝ᵥ u' = 0 := (mem_dotPerp.1 hu'.1) _ h2.1
    rw [sub_dotProduct, sub_eq_zero] at e1 e2
    rw [e1, dotProduct_comm u' v, e2]
    exact dotProduct_comm _ _
  · intro h1
    have halt : ∀ u ∈ Wsp C, u ⬝ᵥ u = 0 := fun u hu => by
      rw [← dotForm_apply]; exact (alt_iff C).2 h1 u hu
    have hev := even_rank_aux _ (Wsp C) rfl halt
    rw [rad_eq, finrank_W, hRR] at hev
    have hle : Module.finrank (ZMod 2) (Tcap C) + 2 * mDim C ≤
        k + Module.finrank (ZMod 2) (Tcap C) := by
      rw [← hRR, ← finrank_W]; exact Submodule.finrank_mono (RxRz_le_W C)
    have hk2 : Even (k - 2 * mDim C) := by
      have : k - 2 * mDim C = k + Module.finrank (ZMod 2) (Tcap C) -
          (Module.finrank (ZMod 2) (Tcap C) + 2 * mDim C) := by omega
      rw [this]; exact hev
    have hk : Even k := by
      have : k = (k - 2 * mDim C) + 2 * mDim C := by omega
      rw [this]; exact hk2.add (even_two_mul _)
    refine ⟨?_, hk, hk2⟩
    have e1 := C.finrank_add
    have e2 := finrank_space C
    have : Fintype.card Q = 2 * Module.finrank (ZMod 2) C.cx + k := by omega
    rw [this]; exact (even_two_mul _).add hk
