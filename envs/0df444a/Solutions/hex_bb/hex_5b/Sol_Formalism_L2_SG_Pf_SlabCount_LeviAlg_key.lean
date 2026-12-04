-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCount.LeviAlg.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:01:37.788325+00:00
-- url     : https://prove2.me/submissions/968355cc-a0d4-4402-9a93-d8218d4042cb

import Definitions.hex_b5.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviSteps
import Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
import Theorems.hex_82.hex_82.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_gd_W_sub
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.SlabCount.LeviAlg
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u' : D.what₂.Word)
variable {X u'}
namespace Formalism.L2.SG.Pf.SlabCount.LeviAlg
theorem _root_.solution {σ τ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) (hσ' : Gd X u' σ⁻¹) (hτ : Gd X u' τ)
    (hτ' : Gd X u' τ⁻¹) (he : ∀ w : Wsp X u', piWL X u' (τ w) = piWL X u' (σ w)) {x : (VS D).V}
    (hx : x ∈ orth (VS D) (XS X)) : (τ⁻¹ * σ) x - x ∈ XS X := by
  have hr := sub_piW X u' hx
  have hw := piW_mem X u' x
  have dec : ∀ ρ : (VS D).V ≃ₗ[D.host.E] (VS D).V, Gd X u' ρ → Gd X u' ρ⁻¹ →
      ρ x - (piWL X u' (ρ (piWL X u' x)) + (x - piWL X u' x)) ∈ XS X := by
    intro ρ h1 h2
    have e : ρ x - (piWL X u' (ρ (piWL X u' x)) + (x - piWL X u' x)) =
        (ρ (piWL X u' x) - piWL X u' (ρ (piWL X u' x))) + (ρ (x - piWL X u' x) - (x - piWL X u' x)) := by
      rw [map_sub ρ x]; abel
    rw [e]
    exact add_mem (gd_W_sub h1 h2 hw) (gd_xz_sub h1 hr)
  have h1 := dec σ hσ hσ'
  have h2 := dec τ hτ hτ'
  rw [← he ⟨_, hw⟩] at h1
  have h3 : σ x - τ x ∈ XS X := by
    have e : σ x - τ x = (σ x - (piWL X u' (τ (piWL X u' x)) + (x - piWL X u' x))) -
        (τ x - (piWL X u' (τ (piWL X u' x)) + (x - piWL X u' x))) := by abel
    rw [e]; exact sub_mem h1 h2
  have e : (τ⁻¹ * σ) x - x = τ⁻¹ (σ x - τ x) := by
    rw [map_sub, Formalism.L2.SG.Pf.le_mul_app, Formalism.L2.SG.Pf.le_inv_app τ (τ x), LinearEquiv.symm_apply_apply]
  rw [e]
  exact gd_xs hτ' h3
end Formalism.L2.SG.Pf.SlabCount.LeviAlg
