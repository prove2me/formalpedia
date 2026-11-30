-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corank__bb76b52580e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:20.110323+00:00
-- url     : https://prove2.me/submissions/393877c6-5562-4ad8-bf56-1007d34c6a4b

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Theorems.hex_c4.hex_c4.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumps__f42f61c5043e
import Theorems.hex_44.hex_53.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e4.hex_29.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_DcrisL_map
import Theorems.hex_55.hex_94.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_fildR_lo
import Theorems.hex_07.hex_bc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_lift
import Theorems.hex_35.hex_ba.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_of_not_jump
import Theorems.hex_98.hex_f7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_sum_multV
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_b7.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_inj_6bf9b1f06651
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hS : Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m) (i : ZMod n)
    (hi : (i.val + d) % 2 = 1) :
    (finrank LL ↥(DcrisL PD T₂.ρ (W.emb i)) : ℤ) -
      finrank LL ↥(FilCris PD T₂.ρ (b i : ℤ) ⊓ DcrisL PD T₂.ρ (W.emb i)) ≤ m := by
  classical
  have hK := hS.1.1
  have h2 := hS.2.2.2.2.2.1.2.1
  obtain ⟨τ, hτ⟩ := rk_lift hK (W.emb i)
  have hwin := rk_jumps₂ W hE hC hQ hS i τ hτ
  have hsum := hS.2.2.2.2.2.2.2.1 i τ hτ
  obtain ⟨-, hτ'⟩ := hQ hK T₂.V T₂.ρ h2
  obtain ⟨hfd, -, hF⟩ := hτ' τ
  haveI := hfd
  have hrk : ∀ a : ℤ, finrank LL ↥(FilCris PD T₂.ρ a ⊓ DcrisL PD T₂.ρ (W.emb i)) =
      finrank LL ↥(FildR PD T₂.ρ τ a) := fun a => by
    rw [hF a, hτ]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rk_ιV_inj PD) _)
  have hD : finrank LL ↥(DcrisL PD T₂.ρ (W.emb i)) = finrank LL ↥(DdRE PD T₂.ρ τ) := by
    rw [← rk_DcrisL_map W hK hQ T₂ h2 τ, hτ]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rk_ιV_inj PD) _)
  obtain ⟨lo, hlo⟩ := rk_fildR_lo PD T₂.ρ τ
  have hlo' : min lo (min (-(η : ℤ)) (b i : ℤ)) ≤ (b i : ℤ) := by omega
  have htel := rk_sum_multV PD T₂.ρ τ (min lo (min (-(η : ℤ)) (b i : ℤ))) (b i : ℤ) hlo'
  rw [hlo _ (min_le_left _ _)] at htel
  rw [hD, hrk, ← htel]
  have hodd : ¬ ((i.val + d) % 2 = 0) := by omega
  calc ∑ a ∈ Finset.Ico (min lo (min (-(η : ℤ)) (b i : ℤ))) (b i : ℤ), multV PD T₂.ρ τ a
      = ∑ a ∈ (Finset.Ico (min lo (min (-(η : ℤ)) (b i : ℤ))) (b i : ℤ)).filter
          (fun a => a ∈ Finset.Icc (-(η : ℤ)) η), multV PD T₂.ρ τ a := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a ha hna
        apply rk_multV_of_not_jump
        intro hj
        have hw := hwin a hj
        simp only [Formalism.MainNotions.RamifiedCoefficientChains.JumpWinS, hodd, if_false, Set.mem_union, Set.mem_Icc] at hw
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, not_and] at ha hna
        omega
    _ ≤ ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD T₂.ρ τ a :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.1 ha).2)
          (fun a _ _ => rk_multV_nonneg T₂ τ a)
    _ ≤ m := hsum
end Formalism.MainNotions.N.Pv.LocalLengthBound
