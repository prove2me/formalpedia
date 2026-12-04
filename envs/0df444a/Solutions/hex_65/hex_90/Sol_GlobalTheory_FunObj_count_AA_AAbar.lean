-- Prove2me | solution 1 for GlobalTheory.FunObj.count_AA_AAbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:03:41.469225+00:00
-- url     : https://prove2.me/submissions/b07dba3c-9719-4bbd-97bf-9f326109ff62

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_a8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiDiagonalEpsilonGramMulVec
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_FunObj_coeIdeal_conj_smul
import Theorems.hex_04.hex_82.Thm_GlobalTheory_FunObj_count_conj_smul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_45.hex_38.Thm_GlobalTheory_HalfCompare_ccE_ne_bot
import Theorems.hex_3f.hex_33.Thm_GlobalTheory_HalfCompare_primeToAA_of_not_mem
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_b3.hex_50.Thm_GlobalTheory_StdFrames_natCast_mem_cP
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count
import Theorems.hex_e9.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_bb_ne_bot
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc} (W : G.Weil)
namespace GlobalTheory.FunObj
theorem _root_.solution (w : Pl D.host.E) (hw : ((GlobalTheory.HalfCompare.badInt D : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) :
    FractionalIdeal.count D.host.E w D.host.AA = 0 ∧ FractionalIdeal.count D.host.E w D.host.AAbar = 0 := by
  have hc : D.host.ccE ≠ ⊥ := GlobalTheory.HalfCompare.ccE_ne_bot D
  have hb : D.host.𝔟 ≠ ⊥ := ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.bb_ne_bot D
  have hne : ∀ J : Ideal (𝓞 D.host.E), J ≠ ⊥ →
      ((D.host.conj • J : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≠ 0 := fun J hJ => by
    rw [coeIdeal_conj_smul, Ne, FractionalIdeal.coeIdeal_eq_zero,
      Ideal.map_eq_bot_iff_of_injective (Formalism.DivisionValues.cO D.host.E).injective]
    exact hJ
  have hne' : ∀ J : Ideal (𝓞 D.host.E), J ≠ ⊥ → ((J : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≠ 0 :=
    fun J hJ => by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJ
  have hw' : ((GlobalTheory.HalfCompare.badInt D : ℕ) : 𝓞 D.host.E) ∉ (GlobalTheory.IdemSupport.cP w).asIdeal := by
    rwa [GlobalTheory.StdFrames.natCast_mem_cP]
  have h1 : FractionalIdeal.count D.host.E w D.host.AA = 0 := GlobalTheory.HalfCompare.primeToAA_of_not_mem hw
  have h2 : FractionalIdeal.count D.host.E (GlobalTheory.IdemSupport.cP w) D.host.AA = 0 :=
    GlobalTheory.HalfCompare.primeToAA_of_not_mem hw'
  refine ⟨h1, ?_⟩
  unfold Formalism.BasicNotions.Host.AA Formalism.BasicNotions.Host.AA0 at h2
  unfold Formalism.BasicNotions.Host.AAbar
  rw [FractionalIdeal.count_mul _ _ (hne' _ hc) (inv_ne_zero (hne' _ hb)), FractionalIdeal.count_inv] at h2
  rw [FractionalIdeal.count_mul _ _ (hne _ hc) (inv_ne_zero (hne _ hb)), FractionalIdeal.count_inv,
    count_conj_smul _ hc, count_conj_smul _ hb]
  omega
end GlobalTheory.FunObj
