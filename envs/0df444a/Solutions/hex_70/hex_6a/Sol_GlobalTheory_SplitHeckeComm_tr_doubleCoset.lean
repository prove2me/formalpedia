-- Prove2me | solution 1 for GlobalTheory.SplitHeckeComm.tr_doubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:15:33.89665+00:00
-- url     : https://prove2.me/submissions/8b4da6d5-d72e-4dab-94d7-6da93378dc1c

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOperatorsCommOfAntiInvolution
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_SplitHeckeComm_loc_tr
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_SplitHeckeComm_mem_Umax_of_loc
import Theorems.hex_7a.hex_7f.Thm_GlobalTheory_SplitHeckeComm_tr_mem_trivSub
import Theorems.hex_aa.hex_70.Thm_Formalism_UG_Final_CartanDecomp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d5.hex_82.Thm_Formalism_UG_P_heckecomm_tr_dc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_4c.hex_f2.Thm_GlobalTheory_SplitLift_exists_trivOutside_loc_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.SplitHeckeComm
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitHeckeComm
theorem _root_.solution (s : SplitPlace L) (g : GAf L n) (hg : g ∈ trivSub n {s.v}) :
    ∃ k₁ ∈ Umax L n, ∃ k₂ ∈ Umax L n, k₁ ∈ trivSub n {s.v} ∧ k₂ ∈ trivSub n {s.v} ∧ tr g = k₁ * g * k₂ := by
  obtain ⟨a, b, e⟩ := Formalism.UG.P.heckecomm_tr_dc Formalism.UG.Final.CartanDecomp L⁺ s.v n (s.loc n g)
  obtain ⟨k, hk, ek⟩ := GlobalTheory.SplitLift.exists_trivOutside_loc_eq n s a.1
  have hk' : k ∈ trivSub n {s.v} := hk
  have ht : (k * g)⁻¹ * tr g ∈ trivSub n {s.v} := mul_mem (inv_mem (mul_mem hk' hg)) (tr_mem_trivSub _ g hg)
  refine ⟨k, mem_Umax_of_loc s k hk (ek ▸ a.2), (k * g)⁻¹ * tr g, mem_Umax_of_loc s _ ht ?_, hk', ht, by group⟩
  rw [map_mul, map_inv, map_mul, loc_tr, e, ek, inv_mul_cancel_left]
  exact b.2
end GlobalTheory.SplitHeckeComm
