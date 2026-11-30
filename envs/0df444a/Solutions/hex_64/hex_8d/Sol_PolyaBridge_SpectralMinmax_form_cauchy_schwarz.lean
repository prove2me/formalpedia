-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.form_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:58.526547+00:00
-- url     : https://prove2.me/submissions/2971b0f7-4058-496a-b8aa-3a061ee080ff

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_c9.hex_23.Thm_PolyaBridge_CoerciveForm_form_self_nonneg
public import Theorems.hex_fe.hex_11.Thm_inner_apply_sq_le_of_psd


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hSym : ∀ u v, B u v = B v u) (u v : V) :
    (B u v) ^ 2 ≤ B u u * B v v := by
  let T : V →L[ℝ] V := InnerProductSpace.continuousLinearMapOfBilin B
  have hRep : ∀ x y : V, ⟪T x, y⟫_ℝ = B x y :=
    InnerProductSpace.continuousLinearMapOfBilin_apply B
  have hTsym : ∀ x y : V, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    intro x y
    calc
      ⟪T x, y⟫_ℝ = B x y := hRep x y
      _ = B y x := hSym x y
      _ = ⟪T y, x⟫_ℝ := (hRep y x).symm
      _ = ⟪x, T y⟫_ℝ := real_inner_comm x (T y)
  have hTpos : ∀ x : V, 0 ≤ ⟪T x, x⟫_ℝ := by
    intro x
    rw [hRep]
    exact CoerciveForm.form_self_nonneg B hB x
  simpa only [hRep] using _root_.inner_apply_sq_le_of_psd hTsym hTpos u v
end PolyaBridge.SpectralMinmax
