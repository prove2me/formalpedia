-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.poly_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:28:31.769945+00:00
-- url     : https://prove2.me/submissions/26a81a05-b2c1-46f2-b76a-d8f9612fc274

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_0e.hex_72.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_HM_coeff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] {A : Type} [CommRing A] [Algebra O A]
    (hinj : Function.Injective (algebraMap O LL)) (l : ℕ) {d : ℕ} (K0 E : ℕ) (sol : Fin d → ℕ → Fin d → LL)
    (hHH : HM sol * (HM sol)⁻¹ = 1) (a bb : ℕ → Fin d → Fin d → O)
    (ha : ∀ y < K0, ∀ k m, algebraMap O LL (a y k m) = (l : LL) ^ E * PowerSeries.coeff y ((HM sol)⁻¹ k m))
    (hb : ∀ y < K0, ∀ k m', algebraMap O LL (bb y k m') = (l : LL) ^ E * sol k y m') (Φ : A) (m m' : Fin d) :
    ∃ R0 : Polynomial O, ∑ k, (∑ y ∈ Finset.range K0, algebraMap O A (bb y k m') * Φ ^ y) *
        (∑ y ∈ Finset.range K0, algebraMap O A (a y k m) * Φ ^ y) =
      algebraMap O A (if m' = m then (l : O) ^ (2 * E) else 0) + Φ ^ K0 * Polynomial.aeval Φ R0 := by
  set Pa : Fin d → Polynomial O := fun k => ∑ y ∈ Finset.range K0, Polynomial.C (a y k m) * Polynomial.X ^ y
  set Pb : Fin d → Polynomial O := fun k => ∑ y ∈ Finset.range K0, Polynomial.C (bb y k m') * Polynomial.X ^ y
  set c : O := if m' = m then (l : O) ^ (2 * E) else 0
  set Q : Polynomial O := ∑ k, Pb k * Pa k - Polynomial.C c
  have hca : ∀ k y, y < K0 → (Pa k).coeff y = a y k m := by
    intro k y hy
    simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single y (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd (Finset.mem_range.2 hy) h)]
    simp
  have hcb : ∀ k y, y < K0 → (Pb k).coeff y = bb y k m' := by
    intro k y hy
    simp only [Pb, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single y (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd (Finset.mem_range.2 hy) h)]
    simp
  have hQ : ∀ N < K0, Q.coeff N = 0 := by
    intro N hN
    apply hinj
    rw [map_zero]
    simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_mul, Polynomial.coeff_C]
    have e1 : ∀ k, algebraMap O LL (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
        (Pb k).coeff x.1 * (Pa k).coeff x.2) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
          (l : LL) ^ E * sol k x.1 m' * ((l : LL) ^ E * PowerSeries.coeff x.2 ((HM sol)⁻¹ k m)) := by
      intro k
      rw [map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [hca k x.2 (by omega), hcb k x.1 (by omega), map_mul, ha x.2 (by omega), hb x.1 (by omega)]
    rw [map_sub, map_sum]
    simp only [e1]
    have e2 : ∑ k, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
        (l : LL) ^ E * sol k x.1 m' * ((l : LL) ^ E * PowerSeries.coeff x.2 ((HM sol)⁻¹ k m)) =
        (l : LL) ^ (2 * E) * ∑ k, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
          sol k x.1 m' * PowerSeries.coeff x.2 ((HM sol)⁻¹ k m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e2, HM_coeff sol hHH N m' m]
    by_cases h1 : N = 0 <;> by_cases h2 : m' = m <;> simp [h1, h2, c]
  obtain ⟨R0, hR0⟩ := Polynomial.X_pow_dvd_iff.2 hQ
  refine ⟨R0, ?_⟩
  have hev := congrArg (Polynomial.aeval Φ) hR0
  simp only [Q, map_sub, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Pa, Pb] at hev
  rw [← hev]
  ring
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
