-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IsotropicDegreeBound.img_nrm_inf
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:14:53.56901+00:00
-- url     : https://prove2.me/submissions/2820c8c3-8aa2-4351-a788-f5b5c918f8b4

import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Definitions.hex_ba.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyIsotropicSubspaces
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsotropicDegreeBound GlobalTheory.CompanionTheory.PosYGlobal

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem aux_conj_conj (a : E) : conjE E (conjE E a) = a := by
  show IsCMField.complexConj E (IsCMField.complexConj E a) = a
  exact IsCMField.complexConj_apply_apply E a

theorem aux_mem_perpD (d : GL (Fin n) E) (B : Submodule E (Fin n → E)) (y : Fin n → E) :
    y ∈ perpD (conjE E) d B ↔ ∀ x ∈ B, bform d x y = 0 := by
  unfold perpD img
  rw [Submodule.mem_map]
  have h1 : ∀ w : Fin n → E, d.val *ᵥ ((d⁻¹ : GL (Fin n) E).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have h2 : ∀ w : Fin n → E, (d⁻¹ : GL (Fin n) E).val *ᵥ (d.val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  constructor
  · rintro ⟨z, hz, rfl⟩ x hx
    rw [Matrix.toLin'_apply]
    unfold bform
    rw [h2]
    exact hz x hx
  · intro h
    refine ⟨(d⁻¹ : GL (Fin n) E).val *ᵥ y, fun x hx => h x hx, ?_⟩
    rw [Matrix.toLin'_apply, h1]

noncomputable abbrev aux_st (M : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E := (M.map (conjE E))ᵀ

theorem aux_st_mul (A B : Matrix (Fin n) (Fin n) E) : aux_st (A * B) = aux_st B * aux_st A := by
  unfold aux_st
  rw [Matrix.map_mul, Matrix.transpose_mul]

theorem aux_st_st (A : Matrix (Fin n) (Fin n) E) : aux_st (aux_st A) = A := by
  ext i j
  simp [aux_st, aux_conj_conj]

theorem aux_st_one : aux_st (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  unfold aux_st
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]

theorem aux_nrm_val (d : GL (Fin n) E) : (nrm d).val = d.val * aux_st (d⁻¹ : GL (Fin n) E).val := rfl

theorem aux_dot (M : Matrix (Fin n) (Fin n) E) (x w : Fin n → E) :
    (fun i => conjE E ((M *ᵥ x) i)) ⬝ᵥ w = (fun i => conjE E (x i)) ⬝ᵥ (aux_st M *ᵥ w) := by
  have e : (fun i => conjE E ((M *ᵥ x) i)) = (M.map (conjE E)) *ᵥ (fun i => conjE E (x i)) := by
    funext i
    exact RingHom.map_mulVec (conjE E) M x i
  rw [e, Matrix.dotProduct_mulVec]
  unfold aux_st
  rw [Matrix.vecMul_transpose]

theorem aux_bform (d : GL (Fin n) E) (x v : Fin n → E) :
    bform d x v = (fun i => conjE E (x i)) ⬝ᵥ ((d⁻¹ : GL (Fin n) E).val *ᵥ v) := rfl

theorem aux_inv_st (d : GL (Fin n) E) : aux_st d.val * aux_st (d⁻¹ : GL (Fin n) E).val = 1 ∧
    aux_st (d⁻¹ : GL (Fin n) E).val * aux_st d.val = 1 := by
  constructor
  · rw [← aux_st_mul, Units.inv_mul, aux_st_one]
  · rw [← aux_st_mul, Units.mul_inv, aux_st_one]

theorem aux_nrm_nrm (d : GL (Fin n) E) (x v : Fin n → E) :
    bform d ((nrm d).val *ᵥ x) ((nrm d).val *ᵥ v) = bform d x v := by
  rw [aux_bform, aux_bform, aux_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have key : aux_st (nrm d).val * ((d⁻¹ : GL (Fin n) E).val * (nrm d).val) = (d⁻¹ : GL (Fin n) E).val := by
    rw [aux_nrm_val, aux_st_mul, aux_st_st]
    rw [← Matrix.mul_assoc (d⁻¹ : GL (Fin n) E).val d.val, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      (aux_inv_st d).1, Matrix.mul_one]
  rw [Matrix.mul_assoc, key]

theorem aux_symm (d : GL (Fin n) E) (x v : Fin n → E) :
    conjE E (bform d x v) = bform d v ((nrm d).val *ᵥ x) := by
  have e1 : conjE E (bform d x v) = (fun i => conjE E (((d⁻¹ : GL (Fin n) E).val *ᵥ v) i)) ⬝ᵥ x := by
    unfold bform dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, aux_conj_conj, mul_comm]
  rw [e1, aux_dot, aux_bform, Matrix.mulVec_mulVec, aux_nrm_val,
    ← Matrix.mul_assoc (d⁻¹ : GL (Fin n) E).val d.val, Units.inv_mul, Matrix.one_mul]

theorem aux_perpD_anti (d : GL (Fin n) E) {A B : Submodule E (Fin n → E)} (h : A ≤ B) :
    perpD (conjE E) d B ≤ perpD (conjE E) d A := by
  intro y hy
  rw [aux_mem_perpD] at hy ⊢
  exact fun x hx => hy x (h hx)

theorem aux_stb_mem {d : GL (Fin n) E} {B : Submodule E (Fin n → E)} (hB : Stb d B) :
    (∀ x ∈ B, (nrm d).val *ᵥ x ∈ B) ∧ (∀ y ∈ B, ∃ x ∈ B, (nrm d).val *ᵥ x = y) := by
  have h : B.map (Matrix.toLin' (nrm d).val) = B := hB
  constructor
  · intro x hx
    have : Matrix.toLin' (nrm d).val x ∈ B.map (Matrix.toLin' (nrm d).val) := Submodule.mem_map_of_mem hx
    rw [h, Matrix.toLin'_apply] at this
    exact this
  · intro y hy
    rw [← h, Submodule.mem_map] at hy
    obtain ⟨x, hx, e⟩ := hy
    exact ⟨x, hx, by rwa [Matrix.toLin'_apply] at e⟩

theorem aux_stb_of {d : GL (Fin n) E} {B : Submodule E (Fin n → E)}
    (h1 : ∀ x ∈ B, (nrm d).val *ᵥ x ∈ B) (h2 : ∀ y ∈ B, ∃ x ∈ B, (nrm d).val *ᵥ x = y) : Stb d B := by
  show B.map (Matrix.toLin' (nrm d).val) = B
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [Matrix.toLin'_apply]; exact h1 x hx
  · intro y hy
    obtain ⟨x, hx, e⟩ := h2 y hy
    exact ⟨x, hx, by rw [Matrix.toLin'_apply]; exact e⟩

theorem aux_inj (d : GL (Fin n) E) : Function.Injective (Matrix.toLin' (nrm d).val) := by
  intro a b h
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
  have := congrArg (fun w => ((nrm d)⁻¹ : GL (Fin n) E).val *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using this

theorem aux_stb_inf {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : Stb d A) (hB : Stb d B) : Stb d (A ⊓ B) := by
  show (A ⊓ B).map (Matrix.toLin' (nrm d).val) = A ⊓ B
  rw [Submodule.map_inf _ (aux_inj d)]
  have ha : A.map (Matrix.toLin' (nrm d).val) = A := hA
  have hb : B.map (Matrix.toLin' (nrm d).val) = B := hB
  rw [ha, hb]

theorem aux_stb_sup {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : Stb d A) (hB : Stb d B) : Stb d (A ⊔ B) := by
  show (A ⊔ B).map (Matrix.toLin' (nrm d).val) = A ⊔ B
  rw [Submodule.map_sup]
  have ha : A.map (Matrix.toLin' (nrm d).val) = A := hA
  have hb : B.map (Matrix.toLin' (nrm d).val) = B := hB
  rw [ha, hb]

theorem aux_stb_perpD {d : GL (Fin n) E} {B : Submodule E (Fin n → E)} (hB : Stb d B) : Stb d (perpD (conjE E) d B) := by
  refine aux_stb_of (fun y hy => ?_) (fun y hy => ?_)
  · rw [aux_mem_perpD] at hy ⊢
    intro x hx
    obtain ⟨x0, hx0, rfl⟩ := (aux_stb_mem hB).2 x hx
    rw [aux_nrm_nrm]; exact hy x0 hx0
  · have e : (nrm d).val *ᵥ (((nrm d)⁻¹ : GL (Fin n) E).val *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    refine ⟨_, ?_, e⟩
    rw [aux_mem_perpD] at hy ⊢
    intro x hx
    rw [← aux_nrm_nrm d, e]
    exact hy _ ((aux_stb_mem hB).1 x hx)

theorem aux_flip {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hB : Stb d B)
    (h : A ≤ perpD (conjE E) d B) : B ≤ perpD (conjE E) d A := by
  intro b hb
  rw [aux_mem_perpD]
  intro a ha
  obtain ⟨b0, hb0, rfl⟩ := (aux_stb_mem hB).2 b hb
  rw [← aux_symm]
  have := (aux_mem_perpD d B a).mp (h ha) b0 hb0
  rw [this, map_zero]

theorem aux_perpD_sup (d : GL (Fin n) E) (A B : Submodule E (Fin n → E)) {y : Fin n → E}
    (ha : y ∈ perpD (conjE E) d A) (hb : y ∈ perpD (conjE E) d B) : y ∈ perpD (conjE E) d (A ⊔ B) := by
  rw [aux_mem_perpD] at ha hb ⊢
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have : bform d (u + v) y = bform d u y + bform d v y := by
    unfold bform
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, map_add, add_mul])
  rw [this, ha u hu, hb v hv, add_zero]

theorem aux_iso_of_le {d : GL (Fin n) E} {W W' : Submodule E (Fin n → E)} (hW : IsoStab d W) (hs : Stb d W') (h : W' ≤ W) :
    IsoStab d W' := ⟨hs, h.trans (hW.2.trans (aux_perpD_anti d h))⟩

theorem aux_iso_sup {d : GL (Fin n) E} {A B : Submodule E (Fin n → E)} (hA : IsoStab d A) (hB : IsoStab d B)
    (h : A ≤ perpD (conjE E) d B) : IsoStab d (A ⊔ B) := by
  have hBA := aux_flip (A := A) hB.1 h
  refine ⟨aux_stb_sup hA.1 hB.1, sup_le ?_ ?_⟩
  · intro y hy
    exact aux_perpD_sup d A B (hA.2 hy) (h hy)
  · intro y hy
    exact aux_perpD_sup d A B (hBA hy) (hB.2 hy)

end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory.CuspRep PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsotropicDegreeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) (hW : img (nrm d) W = W) :
    img (nrm d) (W ⊓ perpD (conjE E) d W) = W ⊓ perpD (conjE E) d W  := by
  have h : GlobalTheory.CompanionTheory.PosYGlobal.Stb d W := hW
  exact aux_stb_inf h (aux_stb_perpD h)

