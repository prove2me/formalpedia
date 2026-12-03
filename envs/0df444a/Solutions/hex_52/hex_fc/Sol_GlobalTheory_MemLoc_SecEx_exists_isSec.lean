-- Prove2me | solution 1 for GlobalTheory.MemLoc.SecEx.exists_isSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:04.956565+00:00
-- url     : https://prove2.me/submissions/b60eff4c-c789-42d0-8fda-dc80768dce38

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_9b.hex_2d.Thm_GlobalTheory_MemLoc_SecEx_ker_localizedTheta_eq_span_eisenstein
import Theorems.hex_7f.hex_db.Thm_GlobalTheory_MemLoc_SecEx_fontaineTheta_surjective
import Theorems.hex_71.hex_1d.Thm_GlobalTheory_MemLoc_SecEx_qP_coe
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_MemLoc_SecEx_algebraMap_eq_fontaineTheta_padicMap
import Theorems.hex_76.hex_15.Thm_DeRhamPlusEquivExists_Bridge_exists_bdRp_equiv
import Theorems.hex_86.hex_69.Thm_DividedPowerFiltrationIff_Bridge_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_ba.hex_58.Thm_EvaluationAlgebra_Bridge_ev_alg
import Theorems.hex_59.hex_ce.Thm_GeneratorAlgebraRelation_Bridge_padicIntMap_eq_algebraMap_comp
import Theorems.hex_03.hex_36.Thm_GlobalTheory_RingIface_ev_alg
import Theorems.hex_ff.hex_40.Thm_GlobalTheory_RingIface_exists_bdRp_equiv
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_RingIface_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_c4.hex_5c.Thm_GlobalTheory_RingIface_padicIntMap_eq_algebraMap_comp
import Theorems.hex_62.hex_41.Thm_GlobalTheory_RingIface_thetaD_alg
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_RingIface_thetaD_of_mem_FilP
import Theorems.hex_a8.hex_a9.Thm_ThetaDeRhamAlgebra_Bridge_thetaD_alg
import Theorems.hex_a6.hex_91.Thm_ThetaOfFiltration_Bridge_thetaD_of_mem_FilP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecEx
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.SecEx
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∃ o : Om l →+* Per.BdRp l, IsSec o := by
  obtain ⟨g, h1, h2⟩ := exists_lift (qP l) (Per.θP l) (fontaineTheta_surjective l) (Per.kerP l) (ker_localizedTheta_eq_span_eisenstein l)
    (algebraMap (Om l) ℂ_[l]) (algebraMap_eq_fontaineTheta_padicMap l)
  obtain ⟨e, he1, he2⟩ := GlobalTheory.RingIface.exists_bdRp_equiv l
  refine ⟨(e.symm : _ →+* Per.BdRp l).comp g, fun x => ?_, fun z => ?_⟩
  · obtain ⟨s, hs, hs'⟩ := h1 x
    have h3 : Per.ev l 1 (e.symm (g x)) = Ideal.Quotient.mk _ s := by
      rw [← he2, RingEquiv.apply_symm_apply, hs]
    have h4 : e.symm (g x) - algebraMap (Per.AinfP l) (Per.BdRp l) s ∈ Per.FilP l 1 := by
      rw [GlobalTheory.RingIface.mem_filtration_iff_mem_kerTheta_pow, map_sub, h3, GlobalTheory.RingIface.ev_alg, sub_self]
    have h5 := GlobalTheory.RingIface.thetaD_of_mem_FilP l h4
    rw [map_sub, GlobalTheory.RingIface.thetaD_alg, sub_eq_zero] at h5
    exact h5.trans hs'
  · have h3 : e.symm (g (algebraMap ℚ_[l] (Om l) (z : ℚ_[l]))) =
        algebraMap (Per.AinfP l) (Per.BdRp l) (algebraMap (Per.Ainf l) (Per.AinfP l) (Per.zA l z)) := by
      rw [h2, qP_coe, GlobalTheory.RingIface.padicIntMap_eq_algebraMap_comp, ← he1, RingEquiv.symm_apply_apply]
    exact h3
end GlobalTheory.MemLoc.SecEx
