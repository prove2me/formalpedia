-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.Asm.invU_pullH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:31:22.79716+00:00
-- url     : https://prove2.me/submissions/5607317c-5bdd-4c02-bfc0-cbb82b2beb6f

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
import Definitions.hex_dc.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_OrbitRepresentatives_Reps0
import Definitions.hex_68.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_StepModH
import Definitions.hex_5d.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_ModBoundT
import Definitions.hex_e1.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_HomomorphismContinuity_T2SpaceLocalField
import Theorems.hex_77.hex_0e.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Asm_hom_act
import Theorems.hex_e0.hex_8c.Thm_PositivityTheory_RgUd_TP_Nil_Orb_Asm_comp_hom_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_bd.Thm_PositivityTheory_RgUd_TP_Nil_Orb_comp_hom_mem
import Theorems.hex_da.hex_1b.Thm_PositivityTheory_RgUd_TP_Nil_Orb_hom_act
import Theorems.hex_b7.hex_fe.Thm_PositivityTheory_RgUd_T_Desc_Asm_isClosed_Bz
import Theorems.hex_6e.hex_08.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_action_mem_orbit_closure
import Theorems.hex_af.hex_07.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_comp_mem_supportedIn
import Theorems.hex_62.hex_7a.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_exists_open_orbit
import Theorems.hex_8c.hex_ff.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isClosed_Bz
import Theorems.hex_09.hex_ee.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isNilpotent_iff_pow
import Theorems.hex_25.hex_34.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_orb_subset_UU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
open PositivityTheory.RgUd.T.Nil.Orb (GzS orb stab modul act_mul act_one)
open PositivityTheory.RgUd.T.Nil.Orb.Oasm (exists_open_orbit isClosed_Bz isNilpotent_iff_pow comp_mem_supportedIn orb_subset_UU
  action_mem_orbit_closure)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.TP.Nil.Orb.Asm.t2SpaceLocalField
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.TP.Nil.Orb.Asm
theorem _root_.solution (t : kˣ) {ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (hξ : InvU Z ξ) : InvU Z (pullH t ξ) := by
  intro g hg f hf
  show ξ (fun p => f (act g (hom t p))) = ξ (fun p => f (hom t p))
  have e : (fun p => f (act g (hom t p))) = fun p => (fun q => f (hom t q)) (act g p) := by
    funext p; show f (act g (hom t p)) = f (hom t (act g p)); rw [hom_act]
  rw [e]
  exact hξ g hg _ (comp_hom_mem t hf)
end PositivityTheory.RgUd.TP.Nil.Orb.Asm
