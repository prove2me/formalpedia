-- Prove2me | solution 1 for UpperTheory.Lit.Sw47.fockAniso_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:21:53.948104+00:00
-- url     : https://prove2.me/submissions/1a9d5dd2-2742-49fd-ba22-61f9341dfd56

import Definitions.hex_dd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeFormAnisoOfGlobalEuler
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilFockDoubledPairOfWeilAndIchino
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_0c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLatticeStatement
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMatrixCoefficientSourceInertPlace
import Definitions.hex_ec.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoOfRanges
import Theorems.hex_1a.hex_9f.Thm_UpperTheory_Lit_Sw47_re_sZero_gt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_Core_Rk_IP_isHeckeCharacter_inv_of_isHeckeCharacter
import Theorems.hex_7f.hex_7f.Thm_GlobalTheory_Core_Rk_IP_swSection_eq_swSec
import Theorems.hex_61.hex_2a.Thm_GlobalTheory_Doubling_isCompact_Khat
import Theorems.hex_76.hex_9f.Thm_GlobalTheory_Eis_SphConv_eisValueAt_flat
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_Eis_sphConv
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fd.hex_e0.Thm_GlobalTheory_RallisIP_wittIdx_eq_wittIndex
import Theorems.hex_d1.hex_91.Thm_GlobalTheory_T_adelicIwasawa_doubledGroup_selfDualLattice
import Theorems.hex_6f.hex_30.Thm_GlobalTheory_T_doublingSiegelWeilSection_mem_degeneratePrincipalSeries
import Theorems.hex_91.hex_f4.Thm_GlobalTheory_T_fock_vector_finite_under_compact_commuting_cartan
import Theorems.hex_37.hex_18.Thm_GlobalTheory_VacSource_isSelfDualC_frameLat
import Theorems.hex_9d.hex_38.Thm_GlobalTheory_WeilAtPlace_isSelfDualC_frameLat
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Sw47
open GlobalTheory.BottomRallis
namespace UpperTheory.Lit.Sw47
theorem _root_.solution : GlobalTheory.Published.WeilSiegelFormulaUnitary → ∀ D, FockAnisoGt D := by
  intro hWeil D ψ A B ha hab hB χB omh homh a hmaj θ sS sB hθ hS hBc hKc ν 𝓕 hcov mH hmH φ hF
  have hφ := hF.1
  have hK := GlobalTheory.T.fock_vector_finite_under_compact_commuting_cartan D ψ θ (dblSp A) B 1 χB omh sS sB homh hθ hS hBc (Khat A a) (isCompact_Khat A a) hKc φ hF
  have hI : HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a) :=
    GlobalTheory.T.adelicIwasawa_doubledGroup_selfDualLattice D A (frameLat A) a (GlobalTheory.WeilAtPlace.isSelfDualC_frameLat A) hmaj
  have hwitt : Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∨ A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank := by
    rw [GlobalTheory.RallisIP.wittIdx_eq_wittIndex]; exact Or.inl hB
  obtain ⟨-, hW2⟩ := hWeil D A B mH hmH ha hwitt
  obtain ⟨hint, hser⟩ := hW2 ψ χB omh homh φ hφ
  refine ⟨hint, ?_⟩
  have hsum : ∀ g, GlobalTheory.Eis.eis A (GlobalTheory.SiegelFormula.swSection A B ν 𝓕 omh φ) g =
      ⨍ q, descend (GQ B) (fun h => thetaKO omh g h φ) q ∂autMeasure B mH := fun g =>
    ((hser hab ν 𝓕 hcov).2 g).2
  have hmem := GlobalTheory.T.doublingSiegelWeilSection_mem_degeneratePrincipalSeries GlobalTheory.weilRepresentationUnitaryPair D ψ A B χB omh homh ν 𝓕 hcov φ hφ a hK
  have hv := GlobalTheory.Eis.SphConv.eisValueAt_flat hI hmem (GlobalTheory.Eis.sphConv D A a hI) (isHeckeCharacter_inv_of_isHeckeCharacter homh.hecT)
    (re_sZero_gt A B hab)
  have he : GlobalTheory.Eis.eis A (swSec A B omh ν 𝓕 φ) = GlobalTheory.ThetaMean.thetaMean omh mH φ := by
    funext g
    rw [← swSection_eq_swSec]
    exact hsum g
  rw [he] at hv
  exact hv
end UpperTheory.Lit.Sw47
