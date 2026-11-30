-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.bracket_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:02:59.837262+00:00
-- url     : https://prove2.me/submissions/2671d91b-ba36-4aa6-baaf-7e9869e22c36

import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Definitions.hex_a9.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeBeyond
import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Theorems.hex_31.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_toNat_cast
import Theorems.hex_06.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_brk_core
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hF : PairFactsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (hN : CoarseDegreesLargeAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : BracketAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hI hc j rz ry hd A hA1 hA2 mu lam hp hk
  obtain ⟨hC0, hCnn, hρ, hl0, hls, hn⟩ := hF X hD hI hc j rz ry hd A hA1 hA2 mu lam hp
  obtain ⟨hkA, hkAi, hkCi, hpk, hk10, hLa1, hLak⟩ := hN X hD hI hc j rz ry hd A hA1
  have hroom : 2 * segS X.TT j + 1 ≤ X.m := by
    obtain ⟨⟨-, -, -, -, h5, -, h7, -⟩, -⟩ := hI
    have := (h5 j).2
    omega
  have hkdef : X.k = (X.m : ℝ) + 1 := rfl
  rw [hkdef] at hkA hkAi hkCi hpk hk10 hLak
  have hk' : ∃ i0, ¬ ((((pairO mu (clA C0 CE1 CE2 X j rz ry) i0 - pairRho mu i0 : ℤ) : ℝ)) +
      4 * ((clA C0 CE1 CE2 X j rz ry i0 : ℝ) + X.m) / (X.p : ℝ) ^ 2 ≤
        X.La C0 * max ((pairC mu i0 : ℤ) : ℝ) (clA C0 CE1 CE2 X j rz ry i0 : ℝ) / ((X.m : ℝ) + 1) ∧
      (clC C0 CE1 CE2 X j rz ry i0 : ℝ) * (1 - X.La C0 / ((X.m : ℝ) + 1)) ≤
        ((pairN (s := segS X.TT j) lam i0 : ℤ) : ℝ)) := by
    unfold KeptPair at hk
    exact not_forall.mp hk
  obtain ⟨θ, h0, h1, h2⟩ := brk_core (segS X.TT j) X.m (X.La C0) (X.p : ℝ) (A : ℝ) ((lam 0 : ℤ) : ℝ)
    (fun i => (clA C0 CE1 CE2 X j rz ry i : ℝ)) (fun i => (clC C0 CE1 CE2 X j rz ry i : ℝ))
    (fun i => ((pairRho mu i : ℤ) : ℝ)) (fun i => ((pairO mu (clA C0 CE1 CE2 X j rz ry) i - pairRho mu i : ℤ) : ℝ))
    (fun i => ((pairN (s := segS X.TT j) lam i : ℤ) : ℝ)) (fun l => ((pairC mu l : ℤ) : ℝ))
    hroom hk10 hLa1 hLak hpk hkA hkAi hkCi (by simp only [hC0]; push_cast; rfl)
    (fun l => by have := hCnn l; exact_mod_cast this)
    (fun i => by
      obtain ⟨a, b, c, d⟩ := hρ i
      exact ⟨by exact_mod_cast a, by exact_mod_cast b, c, d⟩)
    (fun i => by simp only [pairO]; push_cast; ring)
    (by exact_mod_cast hl0) (by exact_mod_cast hls)
    (fun i => by
      obtain ⟨a, b⟩ := hn i
      exact ⟨by exact_mod_cast a, b⟩) hk'
  refine ⟨θ, h0, h1, ?_⟩
  have e0 : (((lam 0).toNat : ℝ) + X.m) = ((lam 0 : ℤ) : ℝ) + X.m := by rw [nk_toNat_cast _ hl0]
  have e1 : ∏ i : Fin (segS X.TT j), (((pairRho mu i).toNat : ℝ) + X.m) =
      ∏ i : Fin (segS X.TT j), (((pairRho mu i : ℤ) : ℝ) + X.m) :=
    Finset.prod_congr rfl fun i _ => by rw [nk_toNat_cast _ (hρ i).1]
  have e2 : ∏ i : Fin (segS X.TT j), (((pairN (s := segS X.TT j) lam i).toNat : ℝ) + X.m) =
      ∏ i : Fin (segS X.TT j), (((pairN (s := segS X.TT j) lam i : ℤ) : ℝ) + X.m) :=
    Finset.prod_congr rfl fun i _ => by rw [nk_toNat_cast _ (hn i).1]
  rw [e0, e1, e2]
  exact h2
end Formalism.MainNotions.ColumnSystems.Pf
