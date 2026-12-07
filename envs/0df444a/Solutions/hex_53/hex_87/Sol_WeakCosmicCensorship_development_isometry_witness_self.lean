-- Prove2me | solution 1 for WeakCosmicCensorship.development_isometry_witness_self
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T11:16:31.892743+00:00
-- url     : https://prove2.me/submissions/d2705347-aae6-47e6-afb9-19c3ff3f3b96

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The Jacobian of the identity map is the identity matrix. -/
private lemma jac_id (x : Coords) : jac (id : Coords → Coords) x = 1 := by
  ext a b
  simp only [jac, Matrix.of_apply, Matrix.one_apply, id_eq]
  have h1 : pd b (fun y : Coords => y a) x = (dir b) a := by
    simp only [pd]
    have hfd : fderiv ℝ (fun y : Coords => y a) x
        = (ContinuousLinearMap.proj a : Coords →L[ℝ] ℝ) :=
      ContinuousLinearMap.fderiv (f := ContinuousLinearMap.proj a) (x := x)
    rw [hfd]
    rfl
  rw [h1]
  simp [dir, Pi.single_apply]

/-- The identity map is an isometry witness of a development into itself. -/
theorem _root_.solution {h k : Field3} (D : Development h k) :
    ∃ F : Coords → Coords,
      MapsTo F D.U D.U ∧ InjOn F D.U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F D.U ∧
      (∀ x ∈ D.U, ∀ v w : Coords,
        gip D.g x v w = gip D.g (F x) ((jac F x).mulVec v) ((jac F x).mulVec w)) ∧
      (∀ x : Coords3, F (D.ι x) = D.ι x) := by
  refine ⟨id, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hx
  · intro x _ y _ h
    exact h
  · exact contDiff_id.contDiffOn
  · intro x _ v w
    show gip D.g x v w
      = gip D.g x ((jac (id : Coords → Coords) x).mulVec v)
          ((jac (id : Coords → Coords) x).mulVec w)
    rw [jac_id, Matrix.one_mulVec, Matrix.one_mulVec]
  · intro x
    rfl

end WeakCosmicCensorship
