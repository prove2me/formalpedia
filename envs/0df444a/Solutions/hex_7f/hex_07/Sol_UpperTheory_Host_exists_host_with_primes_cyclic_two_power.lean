-- Prove2me | solution 1 for UpperTheory.Host.exists_host_with_primes_cyclic_two_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:18:02.807582+00:00
-- url     : https://prove2.me/submissions/3d253466-0548-4ea1-b3d0-dca9439bf7e9

import Mathlib
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicArithmetic_ShortNorms_typePrimesN
import Definitions.hex_00.hex_15.Def_Development_AutomorphicArithmetic_ShortNorms_levelPrimeN
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Theorems.hex_2e.hex_64.Thm_UpperTheory_Host_cyclic_two_power_frame_facts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_5c.hex_dd.Thm_Formalism_HC_D7_qs_le
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ca.hex_66.Thm_Formalism_HC_exists_hostAx
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_f1.Thm_HostParam_Seam_nonempty_choices
import Theorems.hex_3b.hex_29.Thm_QH_pairEx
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
import Theorems.hex_44.hex_d5.Thm_UpperTheory_T3_levelPrimeN
import Theorems.hex_2d.hex_29.Thm_UpperTheory_T3_typePrimesN
import Theorems.hex_3a.hex_56.Thm_UpperTheory_Top_admissible_ranks_of_CMDatum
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
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits GlobalTheory.EX NumberField
namespace UpperTheory.Host
theorem _root_.solution (R : Ranks) (hφ : R.toFrame = Formalism.HC.cyclicFrame R.e) (he : 2 ≤ R.e) {q d : ℕ}
    (hyp : HostHyp q d) (hbig : 4 * R.t * R.r + 1 < q ∧ 4 * R.t * R.r + 1 < d) (h3 : q ≠ 3) (B : ℕ)
    (hsp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → jacobiSym (-(d : ℤ)) p = 1) (g : Fin 2 → ℕ) (hg : ∀ i, (g i).Prime)
    (hne : g 0 ≠ g 1) (h61 : ∀ i, 61 < g i) (T Lw : ℕ) (hL : 2 ≤ Lw) (hT : Odd T) :
    ∃ H : Host R, H.q = q ∧ H.d = d ∧ H.QS = 2 ^ (R.e + 2) ∧ H.splitBound = B ∧ H.g = g ∧ H.pde = 31 ∧ H.pde' = 61 ∧
      H.levelPrimes = {g 0, g 1, 31, 61, T} ∧ H.ccK = ⊤ ∧ H.TT = Finset.univ ∧ H.T2 = {0} ∧ H.Lw = Lw := by
  obtain ⟨hinj, ho, -⟩ := cyclic_two_power_frame_facts hφ
  obtain ⟨H0, eq, ed, hQS, h2G, h15, hMu, hPS, hEx, hs⟩ := Formalism.HC.exists_hostAx R.toFrame hinj he hyp
  have hF : HostParam.Seam.FieldRows H0.toHostRaw B :=
    ⟨hPS, hs, hEx, by rw [hQS]; exact Formalism.HC.D7.qs_le R.toFrame hinj he,
      by rw [ho, one_pow]; exact Nat.one_le_two_pow, eq ▸ h3, ed ▸ hsp, fun l hl h2 hd => by
        rw [hQS] at hd
        exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow hd)) h2⟩
  obtain ⟨c⟩ := HostParam.Seam.nonempty_choices H0.toHostRaw
  obtain ⟨D, hD, hB, -⟩ := UpperTheory.Top.admissible_ranks_of_CMDatum R H0 B c hF (by rw [eq, ed]; exact hbig)
  have hS : ∀ p ∈ ({g 0, g 1, 31, 61, T} : Finset ℕ), Nat.Coprime p D.QS := fun p hp => by
    have hq : D.QS = 2 ^ (R.e + 2) := by
      show D.toHostAx.QS = _
      rw [hD, hQS]
    have hgo : ∀ i, Odd (g i) := fun i => (hg i).odd_of_ne_two (by have := h61 i; omega)
    rw [hq]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [hgo 0, hgo 1, by decide, by decide, hT]
  refine ⟨relevel D g hg hne h61 T Lw hL hS, ?_, ?_, ?_, hB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show D.toHostAx.q = q
    rw [hD, eq]
  · show D.toHostAx.d = d
    rw [hD, ed]
  · show D.toHostAx.QS = _
    rw [hD, hQS]
end UpperTheory.Host
