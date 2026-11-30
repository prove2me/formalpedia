-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.hur_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:19.611597+00:00
-- url     : https://prove2.me/submissions/999d5589-3756-4044-86a2-594cf635cf6e

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_a9.hex_eb.Thm_Formalism_L2_KerInert_Jet_fc_zero
import Theorems.hex_8c.hex_a7.Thm_Formalism_L2_KerInert_Jet_fc_coeff_pderiv
import Theorems.hex_a7.hex_25.Thm_Formalism_L2_KerInert_Jet_hur_cc
import Theorems.hex_b7.hex_37.Thm_Formalism_L2_KerInert_Jet_hur_neg
import Theorems.hex_4d.hex_65.Thm_Formalism_L2_KerInert_Jet_hur_of_int
import Theorems.hex_c7.hex_56.Thm_Formalism_L2_KerInert_Jet_hur_pderiv
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_35.hex_0c.Thm_Formalism_L2_KerInert_Jet_hur_natCast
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


section
noncomputable section
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
section Gen
variable {K : Type*} [Field K] {σ : Type*}
variable (R : Subring K)
private theorem sub_single_one_add_single_one_of_ne_zero (n : σ →₀ ℕ) (i : σ) (hi : n i ≠ 0) :
    n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
  classical
  ext k
  by_cases hk : i = k
  · subst hk
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]
    omega
  · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply, if_neg hk]
    omega
private theorem hur_of_closed_under_pderiv [DecidableEq σ] (Q : MvPowerSeries σ K → Prop)
    (h0 : ∀ f, Q f → constantCoeff f ∈ R)
    (hd : ∀ f, Q f → ∀ i, ∃ a b, Q a ∧ Q b ∧ pderiv K i f = a + b) :
    ∀ f, Q f → Hur R f := by
  suffices H : ∀ n : σ →₀ ℕ, ∀ f, Q f → fc n * coeff n f ∈ R from fun f hf n => H n f hf
  intro n
  induction' n using WellFoundedLT.induction with n ih
  intro f hf
  by_cases hn : n = 0
  · subst hn
    rw [fc_zero, one_mul]
    simpa using h0 f hf
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hn (Finsupp.ext hc)
    have hlt : n - Finsupp.single i 1 < n := by
      refine lt_of_le_of_ne tsub_le_self (fun heq => ?_)
      have e := congrArg (fun g => g i) heq
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at e
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := hd f hf i
    rw [← sub_single_one_add_single_one_of_ne_zero n i hi, ← fc_coeff_pderiv, hab, map_add, mul_add]
    exact R.add_mem (ih _ hlt a ha) (ih _ hlt b hb)
private theorem hur_one : Hur R (1 : MvPowerSeries σ K) := by
  classical
  apply hur_of_int
  intro n
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem
end Gen
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
section E
variable {K : Type*} [Field K] (R : Subring K)
end E
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Logs
variable (p : ℕ) [Fact p.Prime]
variable (K1 : Type) [Field K1] [Algebra (K0 p) K1] (R1 : Subring K1)
  (hW : ∀ x : WW p, algebraMap (K0 p) K1 (algebraMap (WW p) (K0 p) x) ∈ R1)
include hW
end Logs
section Exp
variable {p : ℕ} [Fact p.Prime]
end Exp
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Gen2
variable {K : Type*} [Field K] {σ : Type*} (R : Subring K)
end Gen2
section Simeq
variable {p : ℕ} [Fact p.Prime]
end Simeq
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Two
variable {K : Type*} [Field K] {τ : Type*} [Finite τ]
end Two
section Jets
variable {p : ℕ} [Fact p.Prime]
local notation "KK" => K0 p
end Jets
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Conj
variable {p : ℕ} [Fact p.Prime]
local notation "KK" => K0 p
end Conj
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Transfer
variable (p : ℕ) [Fact p.Prime] (K1 : Type) [Field K1] [Algebra (K0 p) K1]
end Transfer
end Formalism.L2.KerInert.Jet
namespace Formalism.L2.KerInert.Jet
end Formalism.L2.KerInert.Jet
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {K : Type*} [Field K] {σ : Type*} (R : Subring K)
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution [DecidableEq σ] {E : MvPowerSeries σ K} (hE : Hur R E) (h1 : constantCoeff E = 1) :
    Hur R E⁻¹ := by
  have hEi : E * E⁻¹ = 1 := MvPowerSeries.mul_inv_cancel E (by rw [h1]; exact one_ne_zero)
  have hiE : E⁻¹ * E = 1 := MvPowerSeries.inv_mul_cancel E (by rw [h1]; exact one_ne_zero)
  have hD : ∀ i, pderiv K i E⁻¹ = -(E⁻¹ ^ 2 * pderiv K i E) := by
    intro i
    have e := congrArg (pderiv K i) hEi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
    calc pderiv K i E⁻¹ = (E⁻¹ * E) * pderiv K i E⁻¹ := by rw [hiE, one_mul]
      _ = E⁻¹ * (E * pderiv K i E⁻¹) := by ring
      _ = E⁻¹ * (-(E⁻¹ * pderiv K i E)) := by rw [eq_neg_of_add_eq_zero_left e]
      _ = -(E⁻¹ ^ 2 * pderiv K i E) := by ring
  have hc1 : constantCoeff E⁻¹ = 1 := by rw [MvPowerSeries.constantCoeff_inv, h1, inv_one]
  have := hur_of_closed_under_pderiv R (fun h => ∃ (j : ℕ) (g : MvPowerSeries σ K), Hur R g ∧ h = E⁻¹ ^ j * g) ?_ ?_ E⁻¹
    ⟨1, 1, hur_one R, by rw [pow_one, mul_one]⟩
  · exact this
  · rintro h ⟨j, g, hg, rfl⟩
    rw [map_mul, map_pow, hc1, one_pow, one_mul]
    exact hur_cc R hg
  · rintro h ⟨j, g, hg, rfl⟩ i
    refine ⟨E⁻¹ ^ j * pderiv K i g, E⁻¹ ^ (j + 1) * (-((j : MvPowerSeries σ K) * (pderiv K i E * g))),
      ⟨j, _, hur_pderiv R hg i, rfl⟩,
      ⟨j + 1, _, hur_neg R (hur_mul R (hur_natCast R j) (hur_mul R (hur_pderiv R hE i) hg)), rfl⟩, ?_⟩
    rw [Derivation.leibniz, Derivation.leibniz_pow, hD]
    simp only [smul_eq_mul, nsmul_eq_mul]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
end Formalism.L2.KerInert.Jet
