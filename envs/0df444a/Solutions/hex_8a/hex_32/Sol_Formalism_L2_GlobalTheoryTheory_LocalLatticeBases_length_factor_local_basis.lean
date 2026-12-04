-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_factor_local_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:55.290503+00:00
-- url     : https://prove2.me/submissions/6163a006-24f6-4667-8f0e-b04d90922d44

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Theorems.hex_85.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_factor_elementary_diag
import Theorems.hex_6b.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_ring_is_dvr
import Theorems.hex_32.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_basis_change_decomp
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_98.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_loc_Ow
import Theorems.hex_58.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dominant_natWeight_antitone
import Theorems.hex_dc.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dominant_natWeight_sum
import Theorems.hex_15.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rowNu_self_alt
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (A : AtTTied u) (w : D.what₂.places.Pl) (hw : OverT D u w)
    (v : (D.mem u).A.vT) (Lv : LvTied u A 0 (Nat.zero_le _)) (c : (D.mem u).C.cls 0)
    (hLc0 : clsCrd D u 0 (Nat.zero_le _) c ≤ Ld D u 0 (Nat.zero_le _) c) (B B' : GL (Fin (D.R.N 0)) D.host.E)
    (hB : IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B)
    (hB' : IsLocBasis (D.mem u).A.T (Lk A 0 (Nat.zero_le _) v c : Set _) B')
    (hunit : ((((B⁻¹ * B' : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E)).map
        (embT D ((D.fm u).tauOf w v))).det * (((D.mem u).A.T : ℂ))⁻¹ ∈ bwA_Ow D w ∧
      ((D.mem u).A.T : ℂ) * (((((B⁻¹ * B' : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E)).map
        (embT D ((D.fm u).tauOf w v))).det)⁻¹ ∈ bwA_Ow D w)
    (Nτ : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ)
    (hN : Nτ = bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v)) :
    ∃ n : ℕ, Module.length (bwA_Ow D w)
      (((bwA_span (bwA_Ow D w) le_rfl ((D.fm u).lam 0 ((D.fm u).tauOf w v)).natW).map (mvPolynomialRowLinearMap (bwA_Ow D w) Nτ)).map
          (mvPolynomialScalingMap (bwA_Ow D w) (Nτ.det ^ ((D.fm u).lam 0 ((D.fm u).tauOf w v)).detShift)) ⧸
        ((bwA_span (bwA_Ow D w) le_rfl ((D.fm u).lam 0 ((D.fm u).tauOf w v)).natW).map
          (mvPolynomialScalingMap (bwA_Ow D w) (((D.mem u).A.T : ℂ) ^ (D.fm u).bTop ((D.fm u).tauOf w v)))).comap
          (((bwA_span (bwA_Ow D w) le_rfl ((D.fm u).lam 0 ((D.fm u).tauOf w v)).natW).map
            (mvPolynomialRowLinearMap (bwA_Ow D w) Nτ)).map
              (mvPolynomialScalingMap (bwA_Ow D w) (Nτ.det ^ ((D.fm u).lam 0 ((D.fm u).tauOf w v)).detShift))).subtype) = n ∧
      (D.R.k : ℚ) * n = (D.what₂.places.ramIdx w : ℚ) *
        (Module.finrank ℤ (delSq ℤ (D.R.N 0) ((D.fm u).lam 0 ((D.fm u).tauOf w v))) : ℚ) *
        ((wsum ((D.fm u).lam 0 ((D.fm u).tauOf w v)) : ℚ) + (D.R.k : ℚ) * ((D.fm u).bTop ((D.fm u).tauOf w v) : ℚ)) := by
  haveI := local_ring_is_dvr D w
  obtain ⟨K₁, K₂, j, ϖ, ε, η, hϖ, h₁, h₂, hKK, hTη, hdec⟩ :=
    local_basis_change_decomp D u A w hw v 0 (Nat.zero_le _) Lv c hLc0 B B' hB hB' hunit
  set lam := (D.fm u).lam 0 ((D.fm u).tauOf w v) with hlam
  set p : ℂ := (((ε : bwA_Ow D w) * ϖ ^ D.what₂.places.ramIdx w : bwA_Ow D w) : ℂ) with hp
  have hp0 : p ≠ 0 := by
    rw [hp]
    intro h
    have h' : ((ε : bwA_Ow D w) * ϖ ^ D.what₂.places.ramIdx w : bwA_Ow D w) = 0 := Subtype.ext h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact ε.ne_zero h''
    · exact hϖ.ne_zero (pow_eq_zero_iff'.1 h'' |>.1)
  have hNe : Nτ = K₁ * Matrix.diagonal (Function.update 1 j p⁻¹) * K₂ := by rw [hN, hdec]
  have hdetN : Nτ.det = p⁻¹ := by
    rw [hNe, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
    linear_combination p⁻¹ * hKK
  set s := lam.detShift with hsdef
  have hb : (D.fm u).bTop ((D.fm u).tauOf w v) = -s := rfl

  let f : (bwA_Ow D w)ˣ →* ℂˣ := Units.map ((bwA_Ow D w).subtype : bwA_Ow D w →* ℂ)
  set η' : (bwA_Ow D w)ˣ := η ^ (-s) with hη'
  have hη'c : (((η' : bwA_Ow D w)) : ℂ) = (((η : bwA_Ow D w)) : ℂ) ^ (-s) := by
    have e1 : (((η' : bwA_Ow D w)) : ℂ) = ((f η' : ℂˣ) : ℂ) := rfl
    have e2 : (((η : bwA_Ow D w)) : ℂ) = ((f η : ℂˣ) : ℂ) := rfl
    rw [e1, e2, hη', map_zpow, Units.val_zpow_eq_zpow_val]
  have hT : (((D.mem u).A.T : ℂ)) ^ (D.fm u).bTop ((D.fm u).tauOf w v) =
      Nτ.det ^ s * (((η' : bwA_Ow D w)) : ℂ) := by
    rw [hb, hTη, hdetN, hη'c, mul_zpow, inv_zpow', mul_comm]
  have hc0 : Nτ.det ^ s ≠ 0 := zpow_ne_zero _ (by rw [hdetN]; exact inv_ne_zero hp0)
  rw [hT, show mvPolynomialRowLinearMap (bwA_Ow D w) (n := D.R.N 0) Nτ =
      mvPolynomialRowLinearMap (bwA_Ow D w) (K₁ * Matrix.diagonal (Function.update 1 j p⁻¹) * K₂) by rw [hNe]]
  obtain ⟨n, hn, hrn⟩ := length_factor_elementary_diag (O := bwA_Ow D w) le_rfl lam.natW (dominant_natWeight_antitone lam) (bwD_loc_Ow D w) ϖ hϖ
    ε (D.what₂.places.ramIdx w) j K₁ K₂ h₁ h₂ hKK (Nτ.det ^ s) hc0 η'
  refine ⟨n, hn, ?_⟩
  have hk : D.R.N 0 = D.R.k := D.R.N_zero
  have hsum := dominant_natWeight_sum lam
  simp only [rowNu_self_alt] at hrn
  have hq : (D.R.N 0 : ℚ) * n = (D.what₂.places.ramIdx w : ℚ) *
      (Module.finrank ℤ (Formalism.GradedWeylDivisibility.weyl ℤ (D.R.N 0) (D.R.N 0) le_rfl lam.natW) : ℚ) * ((∑ a, lam.natW a : ℕ) : ℚ) := by
    exact_mod_cast hrn
  have hsumQ : ((∑ a, lam.natW a : ℕ) : ℚ) = ((∑ a, lam.w a : ℤ) : ℚ) - (D.R.N 0 : ℚ) * s := by exact_mod_cast hsum
  rw [hsumQ] at hq
  have hdel : delSq ℤ (D.R.N 0) lam = Formalism.GradedWeylDivisibility.weyl ℤ (D.R.N 0) (D.R.N 0) le_rfl lam.natW := rfl
  rw [hdel, hb, ← hk, hq]
  simp only [wsum]
  push_cast
  ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
