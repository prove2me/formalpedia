-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.prv_and_kernel_commutation_up_to_units_of_rests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:35.039382+00:00
-- url     : https://prove2.me/submissions/210552ee-cae4-4e75-81bc-5dfeb0bd8fe3

import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
import Definitions.hex_1d.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FormValuationGeNegDegree
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Definitions.hex_d3.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestrictedHeckeIntegralOfEdges
import Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
import Definitions.hex_ca.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeConditionOfAdm
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
import Definitions.hex_ab.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbBrJet
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Theorems.hex_fe.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_linD
import Theorems.hex_1d.hex_8a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_low_term_bound_of_eO_eq_zero_of_aux0
import Theorems.hex_90.hex_75.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_alternate_expansion_of_relations
import Theorems.hex_49.hex_a1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_countLoc
import Theorems.hex_95.hex_91.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_formB
import Theorems.hex_0a.hex_48.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_form_valuation_of_bound
import Theorems.hex_9e.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_heckeCondition_of_adm
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hecke_integral_of_forms
import Theorems.hex_42.hex_bf.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_isFractionRing_of_pos_eO
import Theorems.hex_27.hex_29.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latticeChain_succ_of_partial
import Theorems.hex_3b.hex_90.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lift_bound_of_integrality
import Theorems.hex_d8.hex_3a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pKf_ne
import Theorems.hex_a7.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ramifiedLattice_of_chain_estimates
import Theorems.hex_b0.hex_3a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restRat
import Theorems.hex_2a.hex_4a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restTmFQ
import Theorems.hex_69.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restricted_hecke_integral
import Theorems.hex_1d.hex_ad.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_slopeEstimate_of_lemmaB_slopeLine
import Theorems.hex_db.hex_38.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_theorem_A_entries_of_corollary
import Theorems.hex_d2.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_theorem_of_alternate_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
variable {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y) (R : Rests D X Y) :
    Conclusion₂ D X Y ∧ KernelCommutationUpToUnits D X := by
  have hF : FormB X Y := formB D X Y hA
  have hH : RestHecke X := heckeCondition_of_adm D X Y hA countLoc (restTmFQ X)
  obtain ⟨_, _, _, _, h3, h3b, _, _, _, _, _, h8, _⟩ := hA
  have p2b := hecke_integral_of_forms D hF R.Ent R.U2
  have p3 := latticeChain_succ_of_partial D hF R.Ent R.U2 (restricted_hecke_integral X)
  have pAlt := alternate_expansion_of_relations X D hH (restTmFQ X) h3b p3 p2b
  have p4 := theorem_of_alternate_form X D pAlt
  have p5D : LowTermBound D X Y := by
    rcases Nat.eq_zero_or_pos X.eO with he | he
    · exact low_term_bound_of_eO_eq_zero_of_aux0 D Y he (form_valuation_of_bound D hF h3)
    · exact lift_bound_of_integrality D (isFractionRing_of_pos_eO Y he) (pKf_ne Y) (linD X) hF R.Ent p4
        (fun v F hFm => h8.2 v F hFm)
  exact ⟨⟨form_valuation_of_bound D hF h3, R.S1, R.allPlacesExpansion, slopeEstimate_of_lemmaB_slopeLine D hF R.Ent R.U2, theorem_A_entries_of_corollary D R.Ent (restRat X) R.U2, R.U2, p2b, p3, p4,
    ramifiedLattice_of_chain_estimates D R.U2 p5D, p5D⟩, pAlt⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
