-- Prove2me | solution 1 for PI.RepsIndep.Tr.IsLift_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:54.259813+00:00
-- url     : https://prove2.me/submissions/c2a50a66-a402-475d-ab6a-3386be384e16

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Theorems.hex_3a.hex_da.Thm_PI_RepsIndep_Tr_ap_mem_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.RepsIndep.Tr
theorem _root_.solution {T : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) {Λ : Submodule (𝓞 E) S.V}
    {F : LFlag S r T} (h : IsLift Λ F) : IsLift (Formalism.HermitianLatticesTheory.gmap γ Λ) (mapL γ hγ F) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨ap_mem_gmap.2 h1, by show γ F.zt = γ F.fl.z; rw [h2]⟩
end PI.RepsIndep.Tr
