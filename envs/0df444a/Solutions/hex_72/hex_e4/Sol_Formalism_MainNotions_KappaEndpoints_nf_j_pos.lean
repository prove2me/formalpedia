-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.nf_j_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:48:19.632+00:00
-- url     : https://prove2.me/submissions/162c8639-1d05-452e-ad45-60f4a2629fc2

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_e4.hex_9d.Thm_Formalism_MainNotions_KappaEndpoints_nf_Xa
import Theorems.hex_d3.hex_39.Thm_Formalism_MainNotions_KappaEndpoints_nf_X_eq
import Theorems.hex_1c.hex_07.Thm_Formalism_MainNotions_KappaEndpoints_nf_X
import Theorems.hex_6c.hex_57.Thm_Formalism_MainNotions_KappaEndpoints_normal_form_z_eq
import Theorems.hex_2c.hex_e1.Thm_Formalism_MainNotions_KappaEndpoints_nf_Xplus_eq
import Theorems.hex_dd.hex_c9.Thm_Formalism_HermitianLatticeCounting_Final_S6_nFJZero
import Theorems.hex_16.hex_49.Thm_Formalism_MainNotions_BridgeLemma_cIdFlag_of_tie
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hTg : ∀ u : D.what₂.Word, (D.mem u).A.T ≠ D.host.g 0 ∧ (D.mem u).A.T ≠ D.host.g 1)
    {u : D.what₂.Word} (t : D.s.Term u u) (hr : D.s.relevant t) (hid : ¬ D.s.isId t) (j : ℕ) (hj : j ≤ D.R.rS) (c : D.host.E)
    (hN : Formalism.HermitianLatticeCounting.S6.NFFull (nfF (X.fl t).fl (nf_T_ne D u)) (nfF (X.fl' t).fl (nf_T_ne D u)) j hj c) : 1 ≤ j := by
  by_contra hj0
  have hj0 : j = 0 := by omega
  subst hj0
  obtain ⟨k1, -, k3⟩ := Formalism.HermitianLatticeCounting.Final.S6.nFJZero _ _ _ _ _ _ c hN.1
  apply hid
  have hXa : ∀ a, (X.fl' t).fl.Xa a = (X.fl t).fl.Xa a := fun a => by
    have h := k1 a; rwa [nf_Xa, nf_Xa] at h
  refine cIdFlag_of_tie X hTg u t ⟨hXa, ?_⟩ hr
  rw [nf_X, normal_form_z_eq, normal_form_z_eq] at k3
  exact nf_Xplus_eq _ _ (by rw [nf_X_eq, nf_X_eq]; exact hXa _) c hN.1.1 k3
end Formalism.MainNotions.KappaEndpoints
