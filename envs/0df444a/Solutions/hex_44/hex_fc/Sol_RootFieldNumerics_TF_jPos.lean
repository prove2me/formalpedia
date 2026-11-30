-- Prove2me | solution 1 for RootFieldNumerics.TF.jPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:54.141399+00:00
-- url     : https://prove2.me/submissions/74f79fbb-6440-4f34-b80f-83c2c623e397

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Definitions.hex_91.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TestPolynomialShiftValues
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_22.hex_c0.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_PhiL_C_mul
import Theorems.hex_ed.hex_06.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_PhiL_apply
import Theorems.hex_0e.hex_5f.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_apolL_C_mul
import Theorems.hex_af.hex_21.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_apol_pow
import Theorems.hex_91.hex_5b.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_apol_self_pos
import Theorems.hex_50.hex_b2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_dim_split
import Theorems.hex_8a.hex_38.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_eval_fib
import Theorems.hex_4f.hex_74.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_fib_homog
import Theorems.hex_72.hex_e2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_fib_ne_zero
import Theorems.hex_aa.hex_99.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_eq_smul
import Theorems.hex_77.hex_b2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_nuT
import Theorems.hex_07.hex_bb.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_linRoot_sum
import Theorems.hex_4b.hex_0a.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_polarization
import Theorems.hex_63.hex_8f.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_weyl_coeff
import Theorems.hex_98.hex_ea.Thm_Formalism_L2_Geo_mul_eq_sign_rearrange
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
open RootFieldNumerics RootFieldNumerics.TF
open Finset MvPolynomial Formalism.L2.Geo Formalism.L2.Geo.WeylPolynomialAlgebra
namespace RootFieldNumerics.TF
theorem _root_.solution (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hj : j ≤ N) :
    0 < (-1) ^ (idxS Ψ N j).card * PhiL j (a0n Ψ N j) (∏ t ∈ idxS Ψ N j, ell t) := by
  set n := a0n Ψ N j
  set k := (idxS Ψ N j).card with hkdef
  set D := Formalism.DegreeFormula.dimFl Ψ N with hDdef
  have hD : D = n + k := dim_split j hj
  set fib : Formalism.ShimuraLimitIdentity.Pol Ψ N := ∏ t ∈ idxS Ψ N j, ell t with hfib

  set K0 : ℝ := (D.factorial : ℝ) * (∏ t ∈ idxS Ψ N j, 1 / ((t.2.2 : ℝ) - t.2.1)) *
    (∏ t ∈ idxC Ψ N j, 1 / ((t.2.2 : ℝ) - t.2.1)) / (D.choose n : ℝ) with hK0
  have hpos : ∀ s : Finset (Ψ × Fin N × Fin N), (∀ t ∈ s, t.2.1 < t.2.2) →
      0 < ∏ t ∈ s, 1 / ((t.2.2 : ℝ) - t.2.1) := by
    intro s hs
    refine Finset.prod_pos (fun t ht => ?_)
    have : (t.2.1 : ℝ) < t.2.2 := by exact_mod_cast (hs t ht)
    exact one_div_pos.mpr (by linarith)
  have hK0pos : 0 < K0 := by
    have h1 := hpos (idxS Ψ N j) (fun t ht => (Finset.mem_filter.mp ht).2.1)
    have h2 := hpos (idxC Ψ N j) (fun t ht => (Finset.mem_filter.mp ht).2.1)
    have h3 : (0 : ℝ) < (D.choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have h4 : (0 : ℝ) < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
    positivity

  have hPhi : ∀ ν : Ψ → Fin N → ℝ, PhiL j n (Formalism.DegreeFormula.linRoot ν ^ k) =
      K0 * eval (fun x => ν x.1 x.2) fib := by
    intro ν
    have hw := weyl_coeff j ν n k hD hkdef.symm
    rw [PhiL_apply, eval_fib]
    have hc : (D.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have e : ∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2) / ((t.2.2 : ℝ) - t.2.1) =
        (∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2)) * ∏ t ∈ idxS Ψ N j, 1 / ((t.2.2 : ℝ) - t.2.1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl (fun t _ => ?_); ring
    rw [e] at hw
    rw [hK0]
    field_simp
    linarith [hw]

  have hApol : ∀ ν : Ψ → Fin N → ℝ, apolL fib (Formalism.DegreeFormula.linRoot ν ^ k) =
      (k.factorial : ℝ) * (-1) ^ k * eval (fun x => ν x.1 x.2) fib := by
    intro ν
    show apol fib _ = _
    rw [linRoot_eq_smul, apol_pow fib k (fib_homog j), eval_fib, eval_fib]
    have e : ∏ t ∈ idxS Ψ N j, (-ν t.1 t.2.1 - -ν t.1 t.2.2) =
        (-1) ^ k * ∏ t ∈ idxS Ψ N j, (ν t.1 t.2.1 - ν t.1 t.2.2) := by
      rw [hkdef, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun t _ => ?_); ring
    rw [e]; ring

  set c : ℝ := K0 * (-1) ^ k / (k.factorial : ℝ) with hc
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hagree : ∀ ν : Ψ → Fin N → ℝ, PhiL j n (Formalism.DegreeFormula.linRoot ν ^ k) = c * apolL fib (Formalism.DegreeFormula.linRoot ν ^ k) := by
    intro ν
    rw [hPhi, hApol, hc]
    have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    exact mul_eq_sign_rearrange K0 _ _ _ hkf h1

  have hpol := polarization (fun t => (ell t : Formalism.ShimuraLimitIdentity.Pol Ψ N)) (idxS Ψ N j)
  have hsumS : ∀ S : Finset (Ψ × Fin N × Fin N), (∑ t ∈ S, (ell t : Formalism.ShimuraLimitIdentity.Pol Ψ N)) =
      Formalism.DegreeFormula.linRoot (∑ t ∈ S, nuT t) := by
    intro S; rw [linRoot_sum]; exact Finset.sum_congr rfl (fun t _ => (linRoot_nuT t).symm)
  have hcast : ∀ S : Finset (Ψ × Fin N × Fin N), ((-1 : Formalism.ShimuraLimitIdentity.Pol Ψ N) ^ ((idxS Ψ N j).card - S.card)) =
      C ((-1 : ℝ) ^ ((idxS Ψ N j).card - S.card)) := by
    intro S; rw [map_pow, map_neg, map_one]
  rw [← hfib] at hpol
  simp only [hsumS, hcast] at hpol
  rw [show (((idxS Ψ N j).card.factorial : ℕ) : Formalism.ShimuraLimitIdentity.Pol Ψ N) = C ((k.factorial : ℕ) : ℝ) by
    rw [map_natCast]] at hpol
  have hP := congrArg (PhiL j n) hpol
  have hA := congrArg (apolL fib) hpol
  rw [PhiL_C_mul, map_sum] at hP
  rw [apolL_C_mul, map_sum] at hA
  simp only [PhiL_C_mul, apolL_C_mul, ← hkdef, hagree] at hP hA
  have hmain : PhiL j n fib = c * apolL fib fib := by
    have e1 : ∑ S ∈ (idxS Ψ N j).powerset, (-1 : ℝ) ^ ((idxS Ψ N j).card - S.card) *
        (c * apolL fib (Formalism.DegreeFormula.linRoot (∑ t ∈ S, nuT t) ^ k)) =
        c * ∑ S ∈ (idxS Ψ N j).powerset, (-1 : ℝ) ^ ((idxS Ψ N j).card - S.card) *
          apolL fib (Formalism.DegreeFormula.linRoot (∑ t ∈ S, nuT t) ^ k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => ?_); ring
    rw [e1, ← hA] at hP
    have : (k.factorial : ℝ) * PhiL j n fib = (k.factorial : ℝ) * (c * apolL fib fib) := by rw [hP]; ring
    exact mul_left_cancel₀ hkf this
  have hapos : 0 < apolL fib fib := apol_self_pos fib (fib_ne_zero j)
  rw [hmain, hc]
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have e : (-1 : ℝ) ^ k * (K0 * (-1) ^ k / (k.factorial : ℝ) * apolL fib fib) =
      ((-1 : ℝ) ^ k * (-1) ^ k) * (K0 / (k.factorial : ℝ) * apolL fib fib) := by ring
  rw [e, h1]
  positivity
end RootFieldNumerics.TF
