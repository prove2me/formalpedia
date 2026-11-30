-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_div_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:00.801557+00:00
-- url     : https://prove2.me/submissions/1cdcd0c4-c4c0-4951-97e1-7cb2045ff39e

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_fa.hex_56.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_div_one
import Theorems.hex_cb.hex_d7.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_degOther_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hE : FieldMultidegreeDivisibility) (LL : Letters ι) (tasks : List (Set ι × (Fin r → ι) × ℕ)) :
    (∀ t ∈ tasks, Function.Injective t.2.1 ∧ ∀ l, t.2.1 l ∈ t.1 ∧ LL.vec (t.2.1 l) = true) →
    ∀ (d : ι → ℕ) (G : MvPolynomial (ι × Fin r) R0), G ∈ Pol R0 r d →
    (∀ t ∈ tasks, (((otherVectorDegree LL t.1 t.2.1 d : ℤ) + (((tasks.map fun t => t.2.2).sum : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      valS LL t.1 G) →
    ∃ (d' : ι → ℕ) (Qt : MvPolynomial (ι × Fin r) R0), Qt ∈ Pol R0 r d' ∧
      G = (tasks.map fun t => letterDeterminant R0 t.2.1 ^ t.2.2).prod * Qt ∧
      ∀ (S' : Set ι) (x : ℤ), ((x : ℤ) : WithTop ℤ) ≤ valS LL S' G →
        ((x - (((tasks.map fun t => t.2.2).sum : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ valS LL S' Qt := by
  induction tasks with
  | nil =>
    intro _ d G hG _
    exact ⟨d, G, hG, by simp, fun S' t ht => by simpa using ht⟩
  | cons t ts ih =>
    intro ht d G hG hv
    have h0 := hv t List.mem_cons_self
    have hsum : (((List.map (fun t : Set ι × (Fin r → ι) × ℕ => t.2.2) (t :: ts)).sum : ℕ) : ℤ) =
        (t.2.2 : ℤ) + (((ts.map fun t => t.2.2).sum : ℕ) : ℤ) := by
      rw [List.map_cons, List.sum_cons]; push_cast; ring
    rw [hsum] at h0
    obtain ⟨Q1, hQ1, hG1, hval1⟩ := dv_div_one hE LL t.1 t.2.1 (ht t List.mem_cons_self).1
      (ht t List.mem_cons_self).2 d G hG t.2.2 (le_trans (WithTop.coe_le_coe.2 (by omega)) h0)
    obtain ⟨d', Qt, hQt, hQ1e, hval2⟩ := ih (fun t' h => ht t' (List.mem_cons_of_mem _ h))
      (d - t.2.2 • dv_eA t.2.1) Q1 hQ1 (fun t' h' => by
        have h1 := hv t' (List.mem_cons_of_mem _ h')
        rw [hsum] at h1
        have h2 := hval1 t'.1 _ h1
        have h3 := dv_degOther_mono LL t'.1 t'.2.1 d (d - t.2.2 • dv_eA t.2.1) (fun i => Nat.sub_le _ _)
        exact le_trans (WithTop.coe_le_coe.2 (by omega)) h2)
    refine ⟨d', Qt, hQt, ?_, fun S' x hx => ?_⟩
    · rw [List.map_cons, List.prod_cons, mul_assoc, ← hQ1e]; exact hG1
    · have h4 := hval2 S' _ (hval1 S' x hx)
      rw [hsum]
      exact le_trans (WithTop.coe_le_coe.2 (by omega)) h4
end Formalism.MainNotions.G.symbolGeneratorData
