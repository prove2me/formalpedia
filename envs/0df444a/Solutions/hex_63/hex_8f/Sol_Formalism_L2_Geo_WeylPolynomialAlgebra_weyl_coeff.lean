-- Prove2me | solution 1 for Formalism.L2.Geo.WeylPolynomialAlgebra.weyl_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:07.995154+00:00
-- url     : https://prove2.me/submissions/0530bd85-d9bf-4622-8d91-13035ad4a6fa

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Theorems.hex_0b.hex_79.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_add
import Theorems.hex_8e.hex_d8.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_smul
import Theorems.hex_2f.hex_f1.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_eW
import Theorems.hex_e4.hex_46.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_degFlL_C_mul
import Theorems.hex_ee.hex_c1.Thm_Formalism_DegreeFormula_flagDegFormula_statement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ca.hex_9e.Thm_Formalism_L2_Geo_degFlL_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Finset MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.L2.Geo.WeylPolynomialAlgebra
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace Formalism.L2.Geo.WeylPolynomialAlgebra
theorem _root_.solution (j : ℕ) (ν : Ψ → Fin N → ℝ) (n k : ℕ) (hD : Formalism.DegreeFormula.dimFl Ψ N = n + k)
    (hk : (idxS Ψ N j).card = k) :
    ((Formalism.DegreeFormula.dimFl Ψ N).choose n : ℝ) * degFlL Ψ N (a0Mu j ^ n * Formalism.DegreeFormula.linRoot ν ^ k) =
      ((Formalism.DegreeFormula.dimFl Ψ N).factorial : ℝ) *
        ((∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) *
          ∏ t ∈ idxC Ψ N j, 1 / ((t.2.2 : ℝ) - t.2.1)) := by
  set D := Formalism.DegreeFormula.dimFl Ψ N with hDdef
  set μ : Pol Ψ N := a0Mu j with hμ
  set L : Pol Ψ N := Formalism.DegreeFormula.linRoot ν with hL
  have hW : ∀ ε : ℝ, degFlL Ψ N ((μ + C ε * L) ^ D) =
      (D.factorial : ℝ) * Formalism.DegreeFormula.weylProd (eW Ψ N j + ε • ν) := by
    intro ε
    have h := Formalism.DegreeFormula.flagDegFormula_statement Ψ N (eW Ψ N j + ε • ν)
    unfold Formalism.DegreeFormula.flagDeg at h
    rw [linRoot_add, linRoot_smul, linRoot_eW] at h
    rw [degFlL_apply]; exact h

  set PL : Polynomial ℝ := ∑ m ∈ range (D + 1),
    Polynomial.C ((D.choose m : ℝ) * degFlL Ψ N (μ ^ m * L ^ (D - m))) * Polynomial.X ^ (D - m) with hPLdef
  have hPL : ∀ ε : ℝ, PL.eval ε = degFlL Ψ N ((μ + C ε * L) ^ D) := by
    intro ε
    rw [add_pow, map_sum, hPLdef, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e : μ ^ m * (C ε * L) ^ (D - m) * ((D.choose m : ℕ) : Pol Ψ N) =
        C (ε ^ (D - m) * (D.choose m : ℝ)) * (μ ^ m * L ^ (D - m)) := by
      rw [map_mul, map_pow, map_natCast]; ring
    rw [e, degFlL_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

  set F : Ψ × Fin N × Fin N → Polynomial ℝ := fun t =>
    if t.2.1 < t.2.2 then Polynomial.C ((eW Ψ N j t.1 t.2.1 - eW Ψ N j t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) +
      Polynomial.C ((ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) * Polynomial.X else 1 with hFdef
  set PR : Polynomial ℝ := Polynomial.C (D.factorial : ℝ) * ∏ t, F t with hPRdef
  have hPR : ∀ ε : ℝ, PR.eval ε = (D.factorial : ℝ) * Formalism.DegreeFormula.weylProd (eW Ψ N j + ε • ν) := by
    intro ε
    rw [hPRdef, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Formalism.DegreeFormula.weylProd,
      Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun b _ => ?_))
    simp only [hFdef]
    split_ifs
    · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  have hPLR : PL = PR := Polynomial.funext (fun ε => by rw [hPL, hPR, hW])

  have hcL : PL.coeff k = (D.choose n : ℝ) * degFlL Ψ N (μ ^ n * L ^ k) := by
    rw [hPLdef, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos (by omega), mul_one, show D - n = k by omega]
    · intro m hm hmn
      have := Finset.mem_range.mp hm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hsplit : ∀ t, F t = (if t ∈ idxS Ψ N j then
      Polynomial.C ((ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) * Polynomial.X else 1) *
      (if t ∈ idxC Ψ N j then Polynomial.C (1 / ((t.2.2 : ℝ) - t.2.1)) +
        Polynomial.C ((ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) * Polynomial.X else 1) := by
    intro t
    simp only [hFdef, idxS, idxC, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hab : t.2.1 < t.2.2
    · by_cases hs : (t.2.1.val < j ↔ t.2.2.val < j)
      · have he : eW Ψ N j t.1 t.2.1 = eW Ψ N j t.1 t.2.2 := by
          unfold eW
          by_cases h1 : j ≤ t.2.1.val
          · have h2 : j ≤ t.2.2.val := by omega
            simp [h1, h2]
          · have h2 : ¬ j ≤ t.2.2.val := by omega
            simp [h1, h2]
        simp only [hab, hs, and_self, if_true, not_true, and_false, if_false, mul_one, he, sub_self, zero_div,
          map_zero, zero_add]
      · have h1 : t.2.1.val < j := by
          by_contra h; apply hs; have : (t.2.1 : ℕ) < t.2.2 := hab; constructor <;> intro h' <;> omega
        have h2 : j ≤ t.2.2.val := by
          by_contra h; apply hs; constructor <;> intro _ <;> omega
        have he : eW Ψ N j t.1 t.2.1 - eW Ψ N j t.1 t.2.2 = 1 := by
          unfold eW; rw [if_neg (by omega), if_pos h2]; norm_num
        simp only [hab, hs, and_false, if_false, one_mul, not_false_eq_true, and_self, if_true, he]
    · simp [hab]
  have hcR : PR.coeff k = (D.factorial : ℝ) *
      ((∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) *
        ∏ t ∈ idxC Ψ N j, 1 / ((t.2.2 : ℝ) - t.2.1)) := by
    rw [hPRdef, Finset.prod_congr rfl (fun t _ => hsplit t), Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.prod_mul_distrib,
      Finset.prod_const, ← map_prod]
    set Q : Polynomial ℝ := ∏ t ∈ idxC Ψ N j, (Polynomial.C (1 / ((t.2.2 : ℝ) - t.2.1)) +
        Polynomial.C ((ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) * Polynomial.X) with hQ
    have hQ0 : Q.coeff 0 = ∏ t ∈ idxC Ψ N j, 1 / ((t.2.2 : ℝ) - t.2.1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_prod]
      refine Finset.prod_congr rfl (fun t _ => ?_)
      simp
    have e : Polynomial.C (D.factorial : ℝ) *
        (Polynomial.C (∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) *
          Polynomial.X ^ (idxS Ψ N j).card * Q) =
        Polynomial.C ((D.factorial : ℝ) * ∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1)) *
          (Polynomial.X ^ (idxS Ψ N j).card * Q) := by
      rw [map_mul]; ring
    rw [e, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hk.le, hk, Nat.sub_self, hQ0]
    ring
  rw [← hcL, hPLR, hcR]
end Formalism.L2.Geo.WeylPolynomialAlgebra
