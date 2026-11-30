-- Prove2me | solution 1 for PI.VolSemiDirect.W.isClosed_spanR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:35:10.448961+00:00
-- url     : https://prove2.me/submissions/d9b1a9fe-12ab-48c0-9cdb-761dc1ab2041

import Mathlib
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Theorems.hex_4c.hex_67.Thm_PI_VolSemiDirect_W_exists_proj_mat
import Theorems.hex_9e.hex_82.Thm_PI_VolSemiDirect_W_mem_spanR_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {R}
namespace PI.VolSemiDirect.W
theorem _root_.solution [IsTopologicalRing (R ⊗[F] E)] [T2Space (R ⊗[F] E)] {m : ℕ}
    (Y : Fin m → Fin n → E) (s : Set (Fin m)) :
    IsClosed (spanR (F := F) R Y s : Set (Fin n → R ⊗[F] E)) := by
  obtain ⟨P, h1, h2⟩ := exists_proj_mat (Submodule.span E (Y '' s))
  have hset : (spanR (F := F) R Y s : Set (Fin n → R ⊗[F] E)) =
      {v | (P.map (inclR (F := F) R)) *ᵥ v = v} := by
    ext v
    exact mem_spanR_iff (F := F) (R := R) Y s P h1 h2 v
  rw [hset]
  exact isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_id
end PI.VolSemiDirect.W
