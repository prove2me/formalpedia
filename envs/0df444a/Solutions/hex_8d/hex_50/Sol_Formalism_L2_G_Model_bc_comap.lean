-- Prove2me | solution 1 for Formalism.L2.G.Model.bc_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:10.11413+00:00
-- url     : https://prove2.me/submissions/2954872e-7baf-44cd-9a15-f89cac2843fc

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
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
theorem _root_.solution (A : Submodule R X) (A' : Submodule R' X') (hA : ∀ z ∈ A, z ∈ Vs) (h : BC μ A A') :
    BC (muV μ Vs Vs' hV) (A.comap (Vs.subtype.restrictScalars R)) (A'.comap (Vs'.subtype.restrictScalars R')) := by
  unfold BC
  apply le_antisymm
  · intro v' hv'
    have hv2 : (v' : X') ∈ A' := hv'
    have hmap : (Submodule.span R' (muV μ Vs Vs' hV '' ((A.comap (Vs.subtype.restrictScalars R) :
        Submodule R Vs) : Set Vs))).map (Vs'.subtype.restrictScalars R') = A' := by
      rw [h, Submodule.map_span, ← Set.image_comp]
      congr 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hA z hz⟩, hz, rfl⟩
    rw [← hmap] at hv2
    obtain ⟨y, hy, hye⟩ := hv2
    have : y = v' := Subtype.ext hye
    rw [← this]
    exact hy
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact h.mem hx
end Formalism.L2.G.Model
