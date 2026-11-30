-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.PositiveEigenFamily.threshold_le_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:45.621316+00:00
-- url     : https://prove2.me/submissions/26ef8066-042a-4e81-a736-643a46f1529a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_af.hex_a9.Thm_PolyaBridge_CompactSpectral_quadratic_lower_on_eigenspan

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}
namespace PolyaBridge.CompactSpectral.PositiveEigenFamily
theorem _root_.solution (f : PositiveEigenFamily T j) (hj : 0 < j)
    {s : ℝ} (hs : s ∈ SpectralThreshold T j) : s ≤ f.values (j - 1) := by
  classical
  obtain ⟨_, g, hg, ν, hν⟩ := hs
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range g)
  have hWdim : Module.finrank ℝ W = j := by
    dsimp [W]
    rw [finrank_span_eq_card hg.linearIndependent, Fintype.card_fin]
  letI : Module.Finite ℝ W := Module.finite_of_finrank_pos (by
    rw [hWdim]
    exact hj)
  let coordinates : W →ₗ[ℝ] (Fin (j - 1) → ℝ) :=
    { toFun := fun x i => ⟪f.vectors i, (x : H)⟫_ℝ
      map_add' := by
        intro x y
        ext i
        simp [inner_add_right]
      map_smul' := by
        intro c x
        ext i
        simp [inner_smul_right] }
  have hker : LinearMap.ker coordinates ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [hWdim]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hx0' : (x : H) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hxOrth : ∀ l < j - 1, ⟪f.vectors l, (x : H)⟫_ℝ = 0 := by
    intro l hl
    have hzero := congrFun (LinearMap.mem_ker.mp hx) (⟨l, hl⟩ : Fin (j - 1))
    simpa [coordinates] using hzero
  have hLower : s * ‖(x : H)‖ ^ 2 ≤ ⟪T (x : H), (x : H)⟫_ℝ :=
    quadratic_lower_on_eigenspan hg ν (fun i => (hν i).1) (fun i => (hν i).2) x.property
  have hUpper := f.maximal (j - 1) (by omega) (x : H) hxOrth
  have hNormPos : 0 < ‖(x : H)‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hLower.trans hUpper) hNormPos
end PolyaBridge.CompactSpectral.PositiveEigenFamily
