-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.good_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:59:45.496532+00:00
-- url     : https://prove2.me/submissions/bd8b92bd-50cd-4893-85b4-c4b5c79e48f9

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_8c.hex_43.Thm_Formalism_MainNotions_BridgeLemma_quad_rows
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Finset
open scoped ComplexOrder
variable {P ι : Type}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (good : P → Prop) (K Kt Kg : P → P → ℂ) (c0 c : ι → P → ℂ) (R : Finset ι) (Dsup : ℝ)
    (n0 φ e : P → ℝ) (hn0 : ∀ w, 0 ≤ n0 w)
    (hKe : ∀ p q, K p q = (Dsup : ℂ) * Kt p q / ((φ p * φ q : ℝ) : ℂ))
    (hc : ∀ ρ w, c ρ w = c0 ρ w * ((e w : ℝ) : ℂ))
    (hde : ∀ ρ w, c0 ρ w ≠ 0 → (Real.sqrt (n0 w) * φ w)⁻¹ = e w)
    (h1 : ∀ (J : Type) [Fintype J] (w : J → P), (∀ x, good (w x)) →
      ((Dsup : ℂ) • (Matrix.of fun x y => Kt (w x) (w y)) -
        Matrix.of fun x y => Kg (w x) (w y) / ((Real.sqrt (n0 (w x) * n0 (w y)) : ℝ) : ℂ)).PosSemidef)
    (h2 : ∀ (J : Type) [Fintype J] (w : J → P), (∀ x, good (w x)) →
      (Matrix.of fun x y => Kg (w x) (w y) - ∑ ρ ∈ R, c0 ρ (w x) * star (c0 ρ (w y))).PosSemidef)
    (Xg : Finset P) (a : P → ℂ) (hX : ∀ p ∈ Xg, good p) :
    0 ≤ ∑ p ∈ Xg, ∑ q ∈ Xg, star (a p) * (K p q - ∑ ρ ∈ R, c ρ p * star (c ρ q)) * a q := by
  have hs : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
  have hw : ∀ x : Xg, good x.1 := fun x => hX x.1 x.2
  have Q := quad_rows (fun x y : Xg => Kt x.1 y.1) (fun x y : Xg => Kg x.1 y.1)
    (fun x y : Xg => ∑ ρ ∈ R, c0 ρ x.1 * star (c0 ρ y.1)) Dsup (fun x : Xg => n0 x.1) (fun x : Xg => φ x.1)
    (fun x => hn0 x.1) (h1 Xg Subtype.val hw) (h2 Xg Subtype.val hw) (fun x : Xg => a x.1)
  have term : ∀ ρ p q, c ρ p * star (c ρ q) =
      c0 ρ p * star (c0 ρ q) * ((((Real.sqrt (n0 p) * φ p)⁻¹ * (Real.sqrt (n0 q) * φ q)⁻¹ : ℝ)) : ℂ) := by
    intro ρ p q
    by_cases hp : c0 ρ p = 0
    · simp [hc, hp]
    by_cases hq : c0 ρ q = 0
    · simp [hc, hq]
    rw [hc, hc, star_mul', hs, ← hde ρ p hp, ← hde ρ q hq]
    push_cast
    ring
  rw [← Finset.sum_coe_sort Xg]
  convert Q using 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort Xg]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [hKe, Finset.sum_mul, term]
end Formalism.MainNotions.BridgeLemma
