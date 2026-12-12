-- Prove2me | solution 1 for GlobalTheory.PlaceChain.idem_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:08.189482+00:00
-- url     : https://prove2.me/submissions/b013bd89-b0c6-4527-8466-44cc7ec8ea48

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceAtIff
import Definitions.hex_e6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExOneEqSelf
import Definitions.hex_45.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRowFlagTiltUnique
import Definitions.hex_52.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFinitePointsOfHasLocalLatticeMatrices
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_d2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridBasePointTrivialOffTensorPlaces
import Definitions.hex_a8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdemAtUniqueOrth
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_1c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDoubleCosetPointsChainPlaceByPlace
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_PlaceChain_orth
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_75.hex_37.Thm_GlobalTheory_ExpansionInvariance_idem_conj_sum
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_FD_FundamentalDomainTranslate_orth
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.PlaceChain
open GlobalTheory.ExpansionInvariance
variable {D : D7}
private lemma mul_self_and_mul_cA_eq_zero_of_isIdemAt {e : AE D} {w : Pl D.host.E} (h : Formalism.L2.NTheta.IsIdemAt e w) :
    e * e = e ∧ e * cA D e = 0 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h
  exact ⟨h1, h2⟩
section Fam
variable {P : Finset (Pl D.host.E)} {e : AE D} {eL : P → AE D}
end Fam
end GlobalTheory.PlaceChain
namespace GlobalTheory.PlaceChain
open GlobalTheory.ExpansionInvariance
end GlobalTheory.PlaceChain
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.PlaceChain
open GlobalTheory.ExpansionInvariance
variable {D : D7}
variable {P : Finset (Pl D.host.E)} {e : AE D} {eL : P → AE D}
namespace GlobalTheory.PlaceChain
theorem _root_.solution (he : IsIdemSum e P) (h : ∀ w, Formalism.L2.NTheta.IsIdemAt (eL w) w.1) (S : Finset P) :
    (∑ w ∈ S, (eL w + cA D (eL w))) * (∑ w ∈ S, (eL w + cA D (eL w))) = (∑ w ∈ S, (eL w + cA D (eL w))) ∧
      cA D (∑ w ∈ S, (eL w + cA D (eL w))) = ∑ w ∈ S, (eL w + cA D (eL w)) := by
  have hi : ∀ u, (eL u + cA D (eL u)) * (eL u + cA D (eL u)) = eL u + cA D (eL u) ∧
      cA D (eL u + cA D (eL u)) = eL u + cA D (eL u) := fun u =>
    idem_conj_sum (mul_self_and_mul_cA_eq_zero_of_isIdemAt (h u)).1 (mul_self_and_mul_cA_eq_zero_of_isIdemAt (h u)).2
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_eq_single u (fun v _ hv => orth he h (Ne.symm hv)) (fun hu' => absurd hu hu'), (hi u).1]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => (hi u).2
end GlobalTheory.PlaceChain
