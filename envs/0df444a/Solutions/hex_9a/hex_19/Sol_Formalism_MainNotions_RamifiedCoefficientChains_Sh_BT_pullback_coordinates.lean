-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT.pullback_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:14.582624+00:00
-- url     : https://prove2.me/submissions/d265b695-ef7b-4cfb-a6c3-12f346942a3e

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_f2.hex_11.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_letE_mul_self__7565c717e118
import Theorems.hex_a8.hex_d5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_eq_homomorphism
import Theorems.hex_2f.hex_70.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_mem_invariants
import Theorems.hex_b9.hex_04.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_letter_injective
import Theorems.hex_af.hex_6b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_invariant_letter_eq_evaluation
import Theorems.hex_f4.hex_3f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_q_unit
import Theorems.hex_8c.hex_6c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_E_phi
import Theorems.hex_17.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_isBas_letter
import Theorems.hex_46.hex_a6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_transfer
import Theorems.hex_bd.hex_99.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_exist_bL
import Theorems.hex_4c.hex_c8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_single_sum
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_8f.hex_6e.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_single
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_f9.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_coeff_eq
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_42.hex_d0.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_2c.hex_b1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW__D_pow_smulA_9f0a2c21df9e
import Theorems.hex_6a.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
theorem _root_.solution (hR : Ring9 W) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hs : W.s = 1) {R : ℕ}
    (b : Fin R → W.DD T) (hb : ∀ m, b m ∈ W.NΔ T)
    (huniq : ∀ x ∈ W.N T, ∃! a : Fin R → LetA O n, x = ∑ j, a j • b j)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin R → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j) (i : ZMod n)
    {r : ℕ} (e : Fin r → W.DD T) (he : IsBas W T i e) (j : ℕ) :
    ∀ x ∈ pullJ W T i j, DL W T (i + (j : ZMod n)) x →
      ∃! a : Fin r → PowerSeries O, x = ∑ k, at0 W (a k) • ((W.φD T) ^ j) (e k) := by
  intro x hx hxD
  have hb' := isBas_letter W hR T b hb huniq hΔ i
  have hli := Formalism.MainNotions.UnusedSlot80.SatPW.linInd_φ_pow W T hT hs b hb huniq (q_unit W hR) j
  set b' : Fin R → W.DD T := fun k => (letE i : LetA O n) • b k with hb'def
  choose C hC hCu using fun k => hb'.2 (e k) (he.1 k).1 (he.1 k).2
  choose D hD hDu using fun m => he.2 (b' m) (hb'.1 m).1 (hb'.1 m).2
  have hvD : ∀ m, ((W.φD T) ^ j) (b' m) =
      ∑ k, (W.φA ^ j) (at0 W (D m k)) • ((W.φD T) ^ j) (e k) := by
    intro m
    conv_lhs => rw [hD m]
    rw [map_sum]
    simp only [Formalism.MainNotions.UnusedSlot80.SatPW.φD_pow_smulA]
  have hvC : ∀ k, ((W.φD T) ^ j) (e k) =
      ∑ m, (W.φA ^ j) (at0 W (C k m)) • ((W.φD T) ^ j) (b' m) := by
    intro k
    conv_lhs => rw [hC k]
    rw [map_sum]
    simp only [Formalism.MainNotions.UnusedSlot80.SatPW.φD_pow_smulA]
  choose ψD hψD using fun m k => invariant_letter_eq_evaluation W hR
    (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W (evaluation_mem_invariants W hR (D m k)) j) (i + (j : ZMod n))
  choose ψC hψC using fun k m => invariant_letter_eq_evaluation W hR
    (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W (evaluation_mem_invariants W hR (C k m)) j) (i + (j : ZMod n))
  have huE : ∀ k, (letE (i + (j : ZMod n)) : LetA O n) • ((W.φD T) ^ j) (e k) = ((W.φD T) ^ j) (e k) :=
    fun k => E_phi W T (he.1 k).2.1 j
  have hvE : ∀ m, (letE (i + (j : ZMod n)) : LetA O n) • ((W.φD T) ^ j) (b' m) = ((W.φD T) ^ j) (b' m) :=
    fun m => E_phi W T (hb'.1 m).2.1 j

  have hstar : ∀ k k', ∑ m, C k m * D m k' = (Pi.single k (1 : PowerSeries O) : Fin r → PowerSeries O) k' := by
    intro k
    have h1 : e k = ∑ k', at0 W (∑ m, C k m * D m k') • e k' := by
      conv_lhs => rw [hC k]
      exact transfer W hR T i e (fun k => (he.1 k).2.1) b' (fun m k => at0 W (D m k)) hD D
        (fun _ _ => rfl) (C k)
    obtain ⟨a0, -, ha0⟩ := he.2 (e k) (he.1 k).1 (he.1 k).2
    have e1 := ha0 _ h1
    have e2 := ha0 (Pi.single k 1) (evaluation_single_sum W hR T k e).symm
    intro k'
    exact congrFun (e1.trans e2.symm) k'

  have hstar2 : ∀ k k', ∑ m, ψC k m * ψD m k' =
      (Pi.single k (1 : PowerSeries O) : Fin r → PowerSeries O) k' := by
    intro k k'
    apply evaluation_letter_injective W hR (i + (j : ZMod n))
    have hE2 := letE_mul_self' (O := O) (i + (j : ZMod n))
    calc at0 W (∑ m, ψC k m * ψD m k') * letE (i + (j : ZMod n))
        = ∑ m, (at0 W (ψC k m) * letE (i + (j : ZMod n))) * (at0 W (ψD m k') * letE (i + (j : ZMod n))) := by
          simp only [evaluation_eq_homomorphism W hR, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          conv_rhs => rw [show ∀ a b c : LetA O n, a * c * (b * c) = a * b * (c * c) from
            fun a b c => by ring]
          rw [hE2]
      _ = ∑ m, ((W.φA ^ j) (at0 W (C k m)) * letE (i + (j : ZMod n))) *
            ((W.φA ^ j) (at0 W (D m k')) * letE (i + (j : ZMod n))) := by
          simp_rw [hψC, hψD]
      _ = (W.φA ^ j) (at0 W (∑ m, C k m * D m k')) * letE (i + (j : ZMod n)) := by
          simp only [evaluation_eq_homomorphism W hR, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          calc _ = (W.φA ^ j) (at0H W hR (C k m)) * (W.φA ^ j) (at0H W hR (D m k')) *
                (letE (i + (j : ZMod n)) * letE (i + (j : ZMod n))) := by ring
            _ = _ := by rw [hE2]
      _ = at0 W ((Pi.single k (1 : PowerSeries O) : Fin r → PowerSeries O) k') * letE (i + (j : ZMod n)) := by
          rw [hstar k k']
          by_cases hk : k' = k
          · subst hk; simp [evaluation_eq_homomorphism W hR]
          · simp [evaluation_eq_homomorphism W hR, Pi.single_apply, hk]

  obtain ⟨f, hf⟩ := exist_bL W hR T b hb i hb' j hli hx hxD
  have hex : x = ∑ k, at0 W (∑ m, f m * ψD m k) • ((W.φD T) ^ j) (e k) := by
    rw [hf]
    exact transfer W hR T (i + (j : ZMod n)) (fun k => ((W.φD T) ^ j) (e k)) huE
      (fun m => ((W.φD T) ^ j) (b' m)) _ hvD ψD hψD f
  refine ⟨_, hex, fun a ha => ?_⟩

  have hto : ∀ g : Fin r → PowerSeries O, ∑ k, at0 W (g k) • ((W.φD T) ^ j) (e k) =
      ∑ m, at0 W (∑ k, g k * ψC k m) • ((W.φD T) ^ j) (b' m) := fun g =>
    transfer W hR T (i + (j : ZMod n)) (fun m => ((W.φD T) ^ j) (b' m)) hvE
      (fun k => ((W.φD T) ^ j) (e k)) _ hvC ψC hψC g
  have hcmp : ∀ m, ∑ k, a k * ψC k m = ∑ k, (∑ m', f m' * ψD m' k) * ψC k m := by
    intro m
    have h1 := Formalism.MainNotions.UnusedSlot80.SatPW.coeff_eq W T b i j hli
      (fun m => at0 W (∑ k, a k * ψC k m)) (fun m => at0 W (∑ k, (∑ m', f m' * ψD m' k) * ψC k m))
      (by rw [← hto, ← hto, ← ha, ← hex]) m
    exact evaluation_letter_injective W hR _ h1
  have hrec : ∀ g : Fin r → PowerSeries O, ∀ k', g k' = ∑ m, (∑ k, g k * ψC k m) * ψD m k' := by
    intro g k'
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hstar2]
    simp [Pi.single_apply]
  funext k'
  rw [hrec a k', hrec (fun k => ∑ m', f m' * ψD m' k) k']
  simp_rw [hcmp]
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.BT
