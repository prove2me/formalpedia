-- Prove2me | solution 1 for PI.RepsIndep.Tr.IsGeneric_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:22:01.997923+00:00
-- url     : https://prove2.me/submissions/0bcc35a5-c222-44ee-959e-1e2e9ac89644

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Theorems.hex_99.hex_86.Thm_PI_RepsIndep_Tr_AdmWit_map
import Theorems.hex_0a.hex_77.Thm_PI_RepsIndep_Tr_UU_map
import Theorems.hex_da.hex_4d.Thm_PI_RepsIndep_Tr_BLat_map
import Theorems.hex_3f.hex_77.Thm_PI_RepsIndep_Tr_Mplus_map
import Theorems.hex_de.hex_52.Thm_PI_RepsIndep_Tr_gmap_locP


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
theorem _root_.solution {T T' : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) {Λ : Submodule (𝓞 E) S.V}
    {g : ℕ} {F : LFlag S r T} {F' : LFlag S r T'} (h : IsGeneric Λ g F F') :
    IsGeneric (Formalism.HermitianLatticesTheory.gmap γ Λ) g (mapL γ hγ F) (mapL γ hγ F') := by
  obtain ⟨ξ, hξ, hP⟩ := h
  refine ⟨ξ, AdmWit_map hγ hξ, fun P => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · rw [BLat_map hγ, Mplus_map hγ, ← gmap_locP, ← gmap_locP, (hP P).1 hg]
  · rw [BLat_map hγ, UU_map hγ, ← gmap_locP, ← gmap_locP, (hP P).2 hg]
end PI.RepsIndep.Tr
