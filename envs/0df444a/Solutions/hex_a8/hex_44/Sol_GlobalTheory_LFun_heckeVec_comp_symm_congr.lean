-- Prove2me | solution 1 for GlobalTheory.LFun.heckeVec_comp_symm_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:01:17.220443+00:00
-- url     : https://prove2.me/submissions/bfd302ff-fbd7-4416-a56e-4c2a9831b6cf

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_bb.hex_17.Thm_GlobalTheory_LFun_heckeVec_comp_symm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ G V} {K : Subgroup G} {h : G → ℂ} {x : V}
namespace GlobalTheory.LFun
theorem _root_.solution (e e' : G ≃* H) {K' : Subgroup H} (hK : ∀ g, g ∈ K ↔ e g ∈ K') {k : H} (hk : k ∈ K')
    (he : ∀ g, e' g = k⁻¹ * e g * k) {h' : H → ℂ} (hh : IsBiInv K' h') (hx : x ∈ fixed ρ K) :
    heckeVec (ρ.comp e'.symm.toMonoidHom) K' h' x = heckeVec (ρ.comp e.symm.toMonoidHom) K' h' x := by
  have hK' : ∀ g, g ∈ K ↔ e' g ∈ K' := fun g => by
    rw [hK, he, K'.mul_mem_cancel_right hk, K'.mul_mem_cancel_left (inv_mem hk)]
  rw [heckeVec_comp_symm e hK hh hx, heckeVec_comp_symm e' hK' hh hx]
  congr 1
  funext g
  exact (congrArg h' (he g)).trans (hh ⟨_, inv_mem hk⟩ ⟨_, hk⟩ _)
end GlobalTheory.LFun
