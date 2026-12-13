-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.orthSum_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:47.38263+00:00
-- url     : https://prove2.me/submissions/cc3135fb-89f3-4664-978d-45522f111843

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b4.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_PsdConeAddMem
import Theorems.hex_c3.hex_07.Thm_Formalism_F_orthSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {X₁ X₂ : Type} [AddCommGroup X₁] [AddCommGroup X₂]
theorem solution (B₁ : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ) (B₂ : X₂ →ₗ[ℤ] X₂ →ₗ[ℤ] ℝ) (u v : X₁ × X₂) :
    orthSum B₁ B₂ u v = B₁ u.1 v.1 + B₂ u.2 v.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold orthSum; first | rfl | simp_all | ring | omega | grind | aesop)
