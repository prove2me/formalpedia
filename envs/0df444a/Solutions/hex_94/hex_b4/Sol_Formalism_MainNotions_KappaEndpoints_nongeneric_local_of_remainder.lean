-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.nongeneric_local_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:22.983585+00:00
-- url     : https://prove2.me/submissions/b4b5b7d3-8798-4624-adca-3e1251fbd114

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
import Theorems.hex_9f.hex_7a.Thm_Formalism_MainNotions_KappaEndpoints_ng_Hp_ge_one
import Theorems.hex_91.hex_88.Thm_P2M_Formalism_MainNotions_KappaEndpoints_NGEqStep__of_orbit_2fea396f8dba
import Theorems.hex_8e.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_NGAt_of_noTerms
import Theorems.hex_47.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_NGAt_of_steps
import Theorems.hex_f0.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma_NGAt_of_primeTo__73c95e4d6b24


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (k r c : ℕ) (C₀ C : ℝ) (hk : 4 * r + 7 ≤ k) (hC1 : (gainBoundConstant c C₀ : ℝ) ≤ C)
    (hC2 : (nongenericConstantNoGain c : ℝ) ≤ C) (h : NGLeft k r c C₀) : NonGenericAndKTwoTheorems.NonGenericLocalBound k r C := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H hrk P hP
  by_cases hex : ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t
  · obtain ⟨hgood, hbad⟩ := h F E M hOK V H hrk P hP hex
    obtain ⟨d, t, ht⟩ := hex
    have hG : P.Gv ≠ 0 := hP.2.2.1
    have hH : 1 ≤ P.Hp := ng_Hp_ge_one hOK hG ht
    by_cases hp : P.PrimeTo
    · exact NGAt_of_primeTo' hOK k C hp (fun R => NGEqStep'_of_orbit hp hP (hgood hp).1 (hgood hp).2 R)
    · exact NGAt_of_steps hOK k c C₀ C hH hC1 hC2 (fun R d0 => (hbad hp R d0).1.some.toSteps hOK hG hH hk)
        (fun R d0 => (hbad hp R d0).2.1.some.toSteps hOK hH) (fun R d0 => (hbad hp R d0).2.2.some.toSteps hOK hH)
        (fun h' => absurd h' hp)
  · refine NGAt_of_noTerms hOK k C (fun R d => ?_)
    by_contra hne
    obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.2 hne
    exact hex ⟨d, t, (R.hRT d).1 ht⟩
end Formalism.MainNotions.KappaEndpoints
