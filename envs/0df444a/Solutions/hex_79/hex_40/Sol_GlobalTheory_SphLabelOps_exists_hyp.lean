-- Prove2me | solution 1 for GlobalTheory.SphLabelOps.exists_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:55:10.304349+00:00
-- url     : https://prove2.me/submissions/322af622-864b-40ae-975b-832d9a4b2ac7

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletedLatticeBasisAtPrime
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisor
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Theorems.hex_bf.hex_da.Thm_GlobalTheory_SphLabelOps_mem_stabG
import Theorems.hex_90.hex_ef.Thm_GlobalTheory_SphLabelOps_hyp_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphLabelOps
open Formalism.L2.NTheta GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}
namespace GlobalTheory.SphLabelOps
theorem _root_.solution (V : HSp D) (P : HeightOneSpectrum (𝓞 D.host.E)) :
    ∃ K : Subgroup (GA D V), hyp V P = K := by
  obtain ⟨e, f, h⟩ := (supported_group_and_prime_idempotents V).2.1 P
  have h0 := (supported_group_and_prime_idempotents V).2.2.1 P e f h
  obtain ⟨L, hL⟩ := ((supported_group_and_prime_idempotents V).1 f h0.1 h0.2.1).1
  exact ⟨stabG V ⊓ L, (hyp_eq h).trans (Set.ext fun k => and_congr (mem_stabG k).symm (hL k).symm)⟩
end GlobalTheory.SphLabelOps
