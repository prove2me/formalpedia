-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.abs_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:08:29.06127+00:00
-- url     : https://prove2.me/submissions/02b61491-8e06-48bc-a095-074a840455cc

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_a5.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecompositionStatement
import Definitions.hex_5d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreasesStatement
import Definitions.hex_2e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorizationStatement
import Definitions.hex_a1.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriIndexFiniteStatement
import Definitions.hex_96.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantConjugateUnipotentMemStatement
import Definitions.hex_b9.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetRepsOfFactorizationStatement
import Definitions.hex_f0.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalZeroOfInjectivePowerStatement
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckePowerCosetFormulaStatement
import Definitions.hex_33.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakePowerNonvanishing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_4f.hex_83.Thm_GlobalTheory_T_functional_zero_of_injective_power
import Theorems.hex_c7.hex_75.Thm_GlobalTheory_T_hecke_power_coset_formula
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow
namespace GlobalTheory.CompanionTheory.SatPow
theorem _root_.solution {G : Type} [Group G] (K I : Subgroup G) (hIK : I ≤ K) (hfin : Finite (K ⧸ I.subgroupOf K)) (t : G)
    (R : Finset G) (h1R : (1 : G) ∈ R) (hRI : ∀ r ∈ R, r ∈ I) (hRt : ∀ r ∈ R, ∀ k : ℕ, t ^ k * r * (t ^ k)⁻¹ ∈ K)
    (hR : ∀ i ∈ I, ∃! r, r ∈ R ∧ t⁻¹ * (r⁻¹ * i) * t ∈ I)
    (Wsp : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ Wsp]
    (hWA : ∀ φ ∈ Wsp, aOp R t φ ∈ Wsp) (hinj : ∀ φ ∈ Wsp, aOp R t φ = 0 → φ = 0)
    (φ₀ : G → ℂ) (hφ₀ : φ₀ ∈ Wsp) (hK : ∀ g, ∀ k ∈ K, φ₀ (g * k) = φ₀ g) (h1 : φ₀ 1 = 1)
    (lam : ℕ → ℂ) (hlam : ∀ j, hAct K (dosetInd ℂ K (t ^ j)) φ₀ 1 = lam j) (j₀ : ℕ) : ∃ j ≥ j₀, lam j ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  haveI := Fintype.ofFinite (K ⧸ I.subgroupOf K)
  let A : Wsp →ₗ[ℂ] Wsp :=
    { toFun := fun φ => ⟨aOp R t φ, hWA φ φ.2⟩
      map_add' := fun a b => Subtype.ext (by
        funext g; simp [aOp, Finset.sum_add_distrib])
      map_smul' := fun c a => Subtype.ext (by
        funext g; simp [aOp, Finset.mul_sum]) }
  let l : Wsp →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∑ c : K ⧸ I.subgroupOf K, (φ : G → ℂ) ((c.out : K) : G)
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum] }
  let v : Wsp := ⟨φ₀, hφ₀⟩
  have hAj : ∀ j, (((A ^ j) v : Wsp) : G → ℂ) = (aOp R t)^[j] φ₀ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
      show aOp R t (((A ^ j) v : Wsp) : G → ℂ) = _
      rw [ih]
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact Subtype.ext (hinj a a.2 (congrArg Subtype.val ha))
  have hl0 : l v = 0 := by
    refine GlobalTheory.T.functional_zero_of_injective_power _ A hAinj l v j₀ fun j hj => ?_
    obtain ⟨m, -, hm⟩ := GlobalTheory.T.hecke_power_coset_formula G K I hIK hfin t R h1R hRI hRt hR j
    have := hm φ₀ hK
    rw [hlam, hcon j hj, mul_zero, finsum_eq_sum_of_fintype] at this
    show ∑ c : K ⧸ I.subgroupOf K, (((A ^ j) v : Wsp) : G → ℂ) ((c.out : K) : G) = 0
    rw [hAj, this]
  have hl1 : l v = (Fintype.card (K ⧸ I.subgroupOf K) : ℂ) := by
    show ∑ c : K ⧸ I.subgroupOf K, φ₀ ((c.out : K) : G) = _
    have : ∀ c : K ⧸ I.subgroupOf K, φ₀ ((c.out : K) : G) = 1 := fun c => by
      have := hK 1 _ (c.out : K).2
      rwa [one_mul, h1] at this
    simp [this]
  rw [hl1] at hl0
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 hl0)
end GlobalTheory.CompanionTheory.SatPow
