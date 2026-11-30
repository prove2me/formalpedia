-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.derivation_valuation_at_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:24:15.73862+00:00
-- url     : https://prove2.me/submissions/13211788-be63-44d8-982f-c0bcce7e02fc

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_ec.hex_5f.Thm_Formalism_MainNotions_G_Joints_monoL_eq
import Theorems.hex_22.hex_db.Thm_Formalism_MainNotions_G_Joints_divDer_monoL
import Theorems.hex_d5.hex_2c.Thm_Formalism_MainNotions_G_Joints_der_term
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DerivativeDigitExpansion D) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (hvk : ∀ (c : ℕ) (o : O), geQ (vK p ((p : KK O) ^ c * algebraMap O (KK O) o)) (c : ℝ)) :
    DerivativeCongruenceAtRing p O := by
  intro g r M rho hrho c _hc
  obtain ⟨T, γ, hT1, hT2, hT3⟩ := h p hp h5 g (Fin r) rho M hrho c
  refine ⟨T.image (derTriple (p ^ g) M rho), fun t => ((γ t.2.2 : ℤ) : O), ?_, ?_⟩
  · intro t ht
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨fun a => Nat.mod_lt _ (pow_pos hp.pos g), hT1 l hl⟩
  · intro be mo
    have hinj : Set.InjOn (derTriple (p ^ g) M rho) (T : Set (Fin r → ℕ)) := by
      intro l _ l' _ hll
      exact congrArg (fun t => t.2.2) hll
    rw [Finset.sum_image hinj]
    have e2 : (∑ l ∈ T, C (algebraMap O (KK O) ((γ (derTriple (p ^ g) M rho l).2.2 : ℤ) : O) *
          ∏ a, (((be a).choose ((derTriple (p ^ g) M rho l).2.2 a) : ℕ) : KK O)) *
            monoL (K := KK O) (derTriple (p ^ g) M rho l).1 *
            monoL (K := KK O) (fun a => p ^ g * (be a - (derTriple (p ^ g) M rho l).2.2 a +
              (derTriple (p ^ g) M rho l).2.1 a))) =
        C (∑ l ∈ T, algebraMap O (KK O) ((γ l : ℤ) : O) * ∏ a, (((be a).choose (l a) : ℕ) : KK O)) *
          monoL fun a => rho a + p ^ g * be a - M a := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l hl => der_term (p ^ g) M rho l be (hT2 l hl) _
    rw [e2, divDer_monoL, ← sub_mul, ← map_sub]
    obtain ⟨z, hz⟩ := hT3 be
    have e3 : (∏ a, (((rho a + p ^ g * be a).choose (M a) : ℕ) : KK O)) -
        ∑ l ∈ T, algebraMap O (KK O) ((γ l : ℤ) : O) * ∏ a, (((be a).choose (l a) : ℕ) : KK O) =
        (p : KK O) ^ c * algebraMap O (KK O) ((z : ℤ) : O) := by
      have := congrArg (fun n : ℤ => (n : KK O)) hz
      push_cast at this
      simpa using this
    rw [e3, coeff_C_mul, monoL_eq, coeff_monomial]
    split_ifs
    · rw [mul_one]; exact hvk c _
    · have := hvk c 0
      simpa using this
end Formalism.MainNotions.G.Joints
