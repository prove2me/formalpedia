-- Prove2me | solution 1 for PI.RepsIndep.Tr.IsAutLam_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:36:59.991776+00:00
-- url     : https://prove2.me/submissions/1bbf660c-fe28-47d9-8545-8de8beb9d925

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Theorems.hex_0b.hex_70.Thm_PI_RepsIndep_Tr_conj_apply
import Theorems.hex_76.hex_f7.Thm_PI_RepsIndep_Tr_gmap_trans
import Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_S_Pv_Frames_conj_apply
import Theorems.hex_c3.hex_db.Thm_PI_RepsIndep_Tr_gmap_symm_gmap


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
theorem _root_.solution {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) {Λ : Submodule (𝓞 E) S.V}
    {n : S.V ≃ₗ[E] S.V} (h : IsAutLam S Λ n) : IsAutLam S (Formalism.HermitianLatticesTheory.gmap γ Λ) (conj γ n) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x y => ?_, ?_⟩
  · rw [conj_apply, conj_apply, iso_ap hγ, iso_ap h1, iso_ap (iso_symm hγ)]
  · rw [conj, gmap_trans, gmap_trans, gmap_symm_gmap, h2]
end PI.RepsIndep.Tr
