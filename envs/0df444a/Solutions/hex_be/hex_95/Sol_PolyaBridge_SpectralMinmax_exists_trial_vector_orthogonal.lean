-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.exists_trial_vector_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:09.932566+00:00
-- url     : https://prove2.me/submissions/ef880b85-71f6-4213-8659-a2d2e2a10871

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
omit [CompleteSpace V] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (J : V →L[ℝ] H)
    {j : ℕ} (hj : 0 < j) (W : Submodule ℝ V)
    (hWdim : Module.finrank ℝ W = j) (e : ℕ → H) :
    ∃ u : V, u ∈ W ∧ u ≠ 0 ∧ ∀ l < j - 1, ⟪e l, J u⟫_ℝ = 0 := by
  classical
  letI : Module.Finite ℝ W := Module.finite_of_finrank_pos (by
    rw [hWdim]
    exact hj)
  let coordinates : W →ₗ[ℝ] (Fin (j - 1) → ℝ) :=
    { toFun := fun u i => ⟪e i, J (u : V)⟫_ℝ
      map_add' := by
        intro u v
        ext i
        simp [inner_add_right]
      map_smul' := by
        intro c u
        ext i
        simp [inner_smul_right] }
  have hker : LinearMap.ker coordinates ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [hWdim]; omega)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨u, u.property, (fun h => hu0 (Subtype.ext h)), ?_⟩
  intro l hl
  have hzero := congrFun (LinearMap.mem_ker.mp hu) (⟨l, hl⟩ : Fin (j - 1))
  simpa [coordinates] using hzero
end PolyaBridge.SpectralMinmax
