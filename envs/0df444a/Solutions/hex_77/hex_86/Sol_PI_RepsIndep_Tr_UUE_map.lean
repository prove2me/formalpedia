-- Prove2me | solution 1 for PI.RepsIndep.Tr.UUE_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:50.143451+00:00
-- url     : https://prove2.me/submissions/586c685f-8786-44f9-8be2-163dbc69fb78

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Theorems.hex_0a.hex_77.Thm_PI_RepsIndep_Tr_UU_map
import Theorems.hex_eb.hex_3a.Thm_PI_RepsIndep_Tr_spanE_gmap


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
theorem _root_.solution {T T' : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (Λ : Submodule (𝓞 E) S.V)
    (F : LFlag S r T) (F' : LFlag S r T') :
    UUE (Formalism.HermitianLatticesTheory.gmap γ Λ) (mapL γ hγ F) (mapL γ hγ F') = (UUE Λ F F').map (γ : S.V →ₗ[E] S.V) := by
  rw [UUE, UUE, UU_map hγ, spanE_gmap]
end PI.RepsIndep.Tr
