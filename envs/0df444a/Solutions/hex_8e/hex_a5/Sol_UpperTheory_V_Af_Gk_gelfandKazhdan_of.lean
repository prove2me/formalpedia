-- Prove2me | solution 1 for UpperTheory.V.Af.Gk.gelfandKazhdan_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:06:38.759461+00:00
-- url     : https://prove2.me/submissions/2b3d30bd-d772-4315-958e-1f88bd036d92

import Mathlib
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Theorems.hex_2b.hex_c5.Thm_UpperTheory_V_Af_Gk_hasPairing_of_herm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Formalism.L2.Host UpperTheory.V.TR
open GlobalTheory.CuspRep (GA Af invT locGL)
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Gk
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
namespace UpperTheory.V.Af.Gk
theorem _root_.solution (h1 : ConjSub) (h2 : SatConj) (h3 : SatAE) (h4 : UnitTwist) (h5 : PairOfTwist) (h6 : PairZero)
    (h7 : HermEx) (smo : Published.StrongMultOneReal) : Published.GelfandKazhdanReal := by
  intro F _ _ _ a π
  change HasPairing π
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact h6 F π
  obtain ⟨χ, hχ⟩ := h4 F a ha π
  refine h5 F a π χ ?_
  generalize π.twist χ = π at hχ
  obtain ⟨H, hH⟩ := h7 F a ha π hχ
  obtain ⟨π', C, hC⟩ := h1 F a π
  obtain ⟨T, hT⟩ := smo F a ha π.dual π' ((h3 F a π).mono fun w ⟨B, hB⟩ => ⟨_, hB.dual,
    h2 F a w _ _ (π.locRep w) (π'.locRep w) H C hH.definite (fun g => hH.fin (locGL F a w g))
      (fun g => hC (.fin (locGL F a w g))) B hB⟩)
  refine hasPairing_of_herm hH (T.trans C.symm) fun o φ => C.injective ?_
  change C (C.symm (T _)) = C (π.op o (C.symm (T φ)))
  rw [hC, C.apply_symm_apply, C.apply_symm_apply, hT]
end UpperTheory.V.Af.Gk
