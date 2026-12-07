-- Prove2me | solution 1 for GlobalTheory.NgalENM.EN_mem_Man
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:50:33.590328+00:00
-- url     : https://prove2.me/submissions/42423a26-7eba-45a4-992d-0c269530bf01

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_83.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowSmulMonodromyMemBreuilKisinStatement
import Definitions.hex_fc.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisibleStatement
import Definitions.hex_c3.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KisinModuleTensorBdRPlusEqLatticeStatement
import Definitions.hex_93.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyImageMemBdRplusLatticeStatement
import Definitions.hex_77.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyOperatorMapsIntoCompletion
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow
import Theorems.hex_f7.hex_ad.Thm_GlobalTheory_BK_PhiMod_hatTot_mem_Mhat_iff
import Theorems.hex_c7.hex_31.Thm_GlobalTheory_BK_PhiMod_mem_Mext_invE_of_mem_divE
import Theorems.hex_a7.hex_4a.Thm_GlobalTheory_BK_PhiMod_mem_Mhat
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_BK_hat_E_pow_mul
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_BK_hat_coe_Rpi
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_T_exists_eisensteinPow_smul_monodromy_mem_breuilKisin
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_T_ideal_power_membership_divisible
import Theorems.hex_39.hex_0a.Thm_GlobalTheory_T_kisinModule_tensor_bdRPlus_eq_lattice
import Theorems.hex_92.hex_ae.Thm_GlobalTheory_T_monodromy_image_mem_BdRplus_lattice
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NgalENM
namespace GlobalTheory.NgalENM
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a], l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod ↥(OL LL) ↥LL.1 l e a ι) (T : QLat LL) (I : Ident (thetaW a LL) ϖ P T) (jB : (ι → OB l ↥(OL LL)) ≃ₗ[OB l ↥(OL LL)] TW (OB l ↥(OL LL)) T) (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → IsCrisCmp I jB → IsHoriz (thetaW a LL) ϖ (sQ l) P jB → ∀ m ∈ P.M, P.EN m ∈ P.Man := by
  intro hB l _ a e _ _ ϖ LL _ _ hl ι _ _ P T I jB Pl AI hS hC hH m hm
  obtain ⟨n, hn⟩ := GlobalTheory.T.exists_eisensteinPow_smul_monodromy_mem_breuilKisin _ _ l e a ι P
  have hv := hn m hm
  obtain ⟨jD, hjD⟩ := GlobalTheory.T.kisinModule_tensor_bdRPlus_eq_lattice l a e _ _ (thetaW a LL) ϖ ι P T I
  let w : ZMod a → ι → Ahat ↥(OL LL) ↥LL.1 l e := fun τ i =>
    toHat _ _ l e ⟨(E ↥LL.1 l e ^ n • P.EN m) τ i, mem_tot.1 hv τ i⟩
  have hw : ∀ τ i, algebraMap _ (AhatE ↥(OL LL) ↥LL.1 l e) (w τ i) =
      hat ↥(OL LL) l e ((E ↥LL.1 l e ^ n • P.EN m) τ i) := fun τ i => (hat_coe_Rpi l e _).symm
  clear_value w
  have h3 := GlobalTheory.T.monodromy_image_mem_BdRplus_lattice hB l a e ϖ LL hl ι P T I jB Pl AI hS hC hH jD hjD m hm n hv w hw
  choose y hy using fun i => GlobalTheory.T.ideal_power_membership_divisible l a e _ _ (thetaW a LL) ϖ n (fun τ => w τ i) (h3 i)
  have hE : P.EN m ∈ P.Mext (RpiE ↥(OL LL) ↥LL.1 l e) := P.mem_Mext_invE_of_mem_divE hv
  rw [← P.hatTot_mem_Mhat_iff hE, P.mem_Mhat]
  intro τ i
  refine ⟨y i τ, ?_⟩
  have h1 := congrFun (hy i) τ
  have h2 := hw τ i
  have h4 := hat_E_pow_mul (O := ↥(OL LL)) l e n (mem_tot.1 hE τ i)

  have h1' : w τ i = Ehat ↥(OL LL) ↥LL.1 l e ^ n * y i τ := by rw [h1]; rfl
  have h5 : (E ↥LL.1 l e ^ n • P.EN m) τ i = E ↥LL.1 l e ^ n * P.EN m τ i := rfl
  have h7 := ((congrArg (algebraMap _ (AhatE ↥(OL LL) ↥LL.1 l e)) h1').symm.trans h2).trans
    ((congrArg (hat ↥(OL LL) l e) h5).trans h4)
  have h8 := (map_mul (algebraMap (Ahat ↥(OL LL) ↥LL.1 l e) (AhatE ↥(OL LL) ↥LL.1 l e)) _ _).symm.trans h7
  have hu : IsUnit (algebraMap (Ahat ↥(OL LL) ↥LL.1 l e) (AhatE ↥(OL LL) ↥LL.1 l e) (Ehat ↥(OL LL) ↥LL.1 l e ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (Ehat ↥(OL LL) ↥LL.1 l e)).pow n
  exact hu.mul_left_cancel h8
end GlobalTheory.NgalENM
