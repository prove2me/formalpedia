-- Prove2me | solution 1 for GlobalTheory.WeilVacCollapse.unr_void
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:32.717122+00:00
-- url     : https://prove2.me/submissions/dc19fc3a-b114-4d4d-a0be-09668a64d0de

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Theorems.hex_60.hex_eb.Thm_GlobalTheory_WeilVacCollapse_eq_zero_of_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.WeilVacCollapse
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilVacCollapse
theorem _root_.solution {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) (V W : HSp D)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) {u u' : WA V W} (hu : u ∈ latVWS V W S) (hu' : u' ∈ latVWS V W S)
    (hne : Wl.ψ (symplH V W u u') ≠ 1) (Φ : X.Sch V W)
    (hΦ : ∀ x ∈ latVWS V W S, Heisenberg₂ Wl.ψ V W x (Wl.evS V W Φ) = Wl.evS V W Φ) :
    Φ = 0 ∧ ∀ χ χ' (p : GA D V × GA D W), Wl.om V W χ χ' p Φ = Φ := by
  have h0 : Φ = 0 := Wl.evS_inj V W (by
    rw [eq_zero_of_fixed Wl.ψ V W _ hu hu' hne _ hΦ, map_zero])
  exact ⟨h0, fun χ χ' p => by rw [h0, map_zero]⟩
end GlobalTheory.WeilVacCollapse
