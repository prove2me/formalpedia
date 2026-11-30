-- Prove2me | solution 1 for PI.RepsIndep.Tr.ModG_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:03:52.740512+00:00
-- url     : https://prove2.me/submissions/3a2008b1-e764-4ff6-b873-e22085fa3d8d

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Theorems.hex_3a.hex_da.Thm_PI_RepsIndep_Tr_ap_mem_gmap
import Theorems.hex_de.hex_52.Thm_PI_RepsIndep_Tr_gmap_locP
import Theorems.hex_f4.hex_45.Thm_PI_RepsIndep_Tr_gmap_smul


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
theorem _root_.solution {γ : S.V ≃ₗ[E] S.V} {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {x : S.V} (h : ModG S Λ g x) :
    ModG S (Formalism.HermitianLatticesTheory.gmap γ Λ) g (γ x) := by
  intro P hP
  have h1 := h P hP
  rw [← gmap_smul, ← gmap_locP, ap_mem_gmap]
  exact h1
end PI.RepsIndep.Tr
