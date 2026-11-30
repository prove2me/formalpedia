-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_cechD_9b15ff5ea35a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:20:59.804491+00:00
-- url     : https://prove2.me/submissions/20e3d7c2-c340-423c-bfb5-546c1bce5a86

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_85.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_apply_f7bba52af8b9
import Theorems.hex_6a.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476
import Theorems.hex_d6.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_swap_255b65fe6672
import Theorems.hex_9e.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_step_64fd58db95d1
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (n : ℕ) (φ : KH.CechC S ι M n) :
    KH.cechD S ι M (n + 1) (KH.cechD S ι M n φ) = 0 := by
  funext I
  obtain ⟨I, hI⟩ := I
  refine (cechD_apply S M (n + 1) (KH.cechD S ι M n φ) ⟨I, hI⟩).trans ?_
  refine (Finset.sum_congr rfl fun p hp => step S M n φ I hI hp).trans ?_
  refine (Finset.sum_product' _ _ (fun p q => pairTerm S M n φ I p q)).symm.trans ?_
  refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hx
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hx
    show pairTerm S M n φ I p q + pairTerm S M n φ I q p = 0
    by_cases hpq : p = q
    · subst hpq
      rw [pairTerm_self S M n φ I hI hp, add_zero]
    · exact pairTerm_swap S M n φ I hp hq hpq
  · rintro ⟨p, q⟩ hx hne heq
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    exact hne (pairTerm_self S M n φ I hI (Finset.mem_product.1 hx).1)
  · rintro ⟨p, q⟩ hx
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hx
    exact Finset.mem_product.2 ⟨hq, hp⟩
  · rintro x -
    exact Prod.swap_swap x
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
