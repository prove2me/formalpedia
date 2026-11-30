-- Prove2me | solution 1 for Formalism.L2.G.Model.span_muV_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:21:22.939679+00:00
-- url     : https://prove2.me/submissions/e7230c16-bd9b-4379-a20d-c838af78af60

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_9b.hex_2f.Thm_Formalism_L2_G_Model_bc_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [Field K'] [Algebra R' K']
  {φK : K →+* K'}
  {X X' : Type} [AddCommGroup X] [Module K X] [Module R X] [IsScalarTower R K X]
  [AddCommGroup X'] [Module K' X'] [Module R' X'] [IsScalarTower R' K' X']
  (μ : X →ₛₗ[φK] X') (Vs : Submodule K X) (Vs' : Submodule K' X') (hV : ∀ z ∈ Vs, μ z ∈ Vs')
namespace Formalism.L2.G.Model
theorem _root_.solution (h : BC μ Vs Vs') {I : Type} (x : Module.Basis I K Vs) :
    ⊤ ≤ Submodule.span K' (Set.range fun i => muV μ Vs Vs' hV (x i)) := by
  intro v' _
  have hv : (v' : X') ∈ Submodule.span K' (μ '' (Vs : Set X)) := by
    have h2 : Vs' ≤ Submodule.span K' (μ '' (Vs : Set X)) := le_of_eq h
    exact h2 v'.2
  have hle : Submodule.span K' (μ '' (Vs : Set X)) ≤
      (Submodule.span K' (Set.range fun i => muV μ Vs Vs' hV (x i))).map Vs'.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨muV μ Vs Vs' hV ⟨z, hz⟩, ?_, rfl⟩
    have h1 : (⟨z, hz⟩ : Vs) ∈ Submodule.span K (Set.range x) := by rw [x.span_eq]; trivial
    have h2 := (bc_span (muV μ Vs Vs' hV) (Set.range x)).mem h1
    rw [← Set.range_comp] at h2
    exact h2
  obtain ⟨y, hy, hye⟩ := hle hv
  have : y = v' := Subtype.ext hye
  rw [← this]
  exact hy
end Formalism.L2.G.Model
