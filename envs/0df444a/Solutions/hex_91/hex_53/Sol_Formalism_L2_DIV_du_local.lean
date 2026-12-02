-- Prove2me | solution 1 for Formalism.L2.DIV.du_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:15:56.158879+00:00
-- url     : https://prove2.me/submissions/57249a88-1f49-4f61-bad0-7ff35219e72e

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_0a.hex_00.Thm_Formalism_L2_DIV_du_col_mem
import Theorems.hex_2c.hex_18.Thm_Formalism_L2_DIV_du_row_colLat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (M : Submodule (𝓞 K) (Fin n → K)) (hfg : M.FG)
    (B : GL (Fin n) K) (hB : IsBasisAt w M B) :
    ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • (1 : Matrix (Fin n) (Fin n) K) ∈ latticeTensorDualSpan M := by
  classical
  have hle : ∀ (L : Submodule (𝓞 K) (Fin n → K)), L ≤ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal L := fun L x hx =>
    ⟨1, w.asIdeal.primeCompl.one_mem, by simpa using hx⟩

  have h1 : ∀ j : Fin n, ∃ s ∈ w.asIdeal.primeCompl,
      s • (fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a j) ∈ M := by
    intro j
    have : (fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a j) ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal M := by
      rw [hB]; exact hle _ (du_col_mem B j)
    exact this
  choose s hs hsM using h1

  obtain ⟨S, hS⟩ := hfg
  have h2 : ∀ g ∈ S, ∃ t ∈ w.asIdeal.primeCompl, t • g ∈ colLat B := by
    intro g hg
    have : g ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (colLat B) := by
      rw [← hB]; exact hle _ (hS ▸ Submodule.subset_span hg)
    exact this
  choose! t ht htB using h2
  have htt : (∏ g ∈ S, t g) ∈ w.asIdeal.primeCompl := Submonoid.prod_mem _ fun g hg => ht g hg
  have h3 : ∀ x ∈ M, (∏ g ∈ S, t g) • x ∈ colLat B := by
    intro x hx
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      rw [← Finset.mul_prod_erase S t hg, mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (htB g hg)
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  have h4 : ∀ j : Fin n, (∏ g ∈ S, t g) •
      (fun b : Fin n => ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j b) ∈ dualFr M := by
    intro j x hx
    rw [smul_dotProduct, ← dotProduct_smul]
    exact du_row_colLat B j (h3 x hx)
  refine ⟨(∏ j, s j) * ∏ g ∈ S, t g, w.asIdeal.primeCompl.mul_mem (Submonoid.prod_mem _ fun j _ => hs j) htt, ?_⟩
  have h5 : ((∏ j, s j) * ∏ g ∈ S, t g) • (1 : Matrix (Fin n) (Fin n) K) =
      ∑ j, Matrix.vecMulVec ((∏ j, s j) • (fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a j))
        ((∏ g ∈ S, t g) • (fun b : Fin n => ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j b)) := by
    ext a b
    have h6 : (1 : Matrix (Fin n) (Fin n) K) a b =
        ∑ j, (B : Matrix (Fin n) (Fin n) K) a j * ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j b := by
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.smul_apply, h6, Matrix.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Algebra.smul_def, map_mul]
    ring
  rw [h5]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, ?_, _, h4 j, rfl⟩
  rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j), mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (hsM j)
end Formalism.L2.DIV
