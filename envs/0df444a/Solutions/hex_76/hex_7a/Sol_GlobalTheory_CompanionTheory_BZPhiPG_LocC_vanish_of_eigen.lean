-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.vanish_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:55:36.199988+00:00
-- url     : https://prove2.me/submissions/54d29012-b95a-4978-a8af-cc4a51679485

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Theorems.hex_e5.hex_d3.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_dEmb_eq
import Theorems.hex_a8.hex_69.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_uEl_mul
import Theorems.hex_48.hex_c0.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_isSmooth_rU
import Theorems.hex_26.hex_99.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_evX_left
import Theorems.hex_96.hex_ce.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_eq_zero_of_fixed_twKer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_a7.Thm_GlobalTheory_CompanionTheory_MirFourier_isCompact_polyBall
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_CompanionTheory_MirFourier_isOpen_polyBall
import Theorems.hex_95.hex_9b.Thm_GlobalTheory_CompanionTheory_Rodier_SmIntEl_smInt_indicator
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] instMSpi instBSpi
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution (ψ : AddChar k Circle) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) (s : kˣ) (g : XS τ σ)
    (hev : ∀ (c : Fin (i + 1) → k) (d : Fin (t + 1) → k), Multiplicative.ofAdd c ∈ polyBall (i + 1) s →
      Multiplicative.ofAdd d ∈ polyBall (t + 1) s → ∀ x : Mir k ((i + 1) + t + 1),
        evX g (x * uEl k i t c d) = ((Circle.toUnits (ψ (d (Fin.last t))) : ℂˣ) : ℂ) • evX g x)
    (hsupp : ∀ d : Fin (t + 1) → k, evX g (dEmb k i t d * 1) ≠ 0 → Multiplicative.ofAdd d ∈ polyBall (t + 1) s)
    (hk : iF ψ g ∈ twKer (rU τ σ) (polyBall (i + 1) s) 1) (c : Fin (i + 1) → k) (d : Fin (t + 1) → k) :
    evX g (uEl k i t c d) = 0 := by
  have zc : Multiplicative.ofAdd (0 : Fin (i + 1) → k) ∈ polyBall (i + 1) s := (polyBall (i + 1) s).one_mem
  have zd : Multiplicative.ofAdd (0 : Fin (t + 1) → k) ∈ polyBall (t + 1) s := (polyBall (t + 1) s).one_mem
  have h1 : ∀ d : Fin (t + 1) → k, Multiplicative.ofAdd d ∈ polyBall (t + 1) s →
      evX g (dEmb k i t d * 1) = ((Circle.toUnits (ψ (d (Fin.last t))) : ℂˣ) : ℂ) • evX g 1 := by
    intro d hd
    have := hev 0 d zc hd 1
    rwa [one_mul, ← dEmb_eq, ← mul_one (dEmb k i t d)] at this
  let D : Set (Fin (t + 1) → k) := {d | Multiplicative.ofAdd d ∈ polyBall (t + 1) s}
  have hphi : phi ψ g = D.indicator fun _ => evX g 1 := by
    funext d
    by_cases hd : d ∈ D
    · rw [Set.indicator_of_mem hd]
      simp only [phi]
      rw [h1 d hd, smul_smul]
      have : chi ψ d * ((Circle.toUnits (ψ (d (Fin.last t))) : ℂˣ) : ℂ) = 1 := by
        simp only [chi]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [this, one_smul]
    · rw [Set.indicator_of_notMem hd]
      simp only [phi]
      have : evX g (dEmb k i t d * 1) = 0 := by
        by_contra h
        exact hd (hsupp d h)
      rw [this, smul_zero]
  have hI : iF ψ g = (((muD k (t + 1) D).toReal : ℝ) : ℂ) • evX g 1 := by
    unfold iF
    rw [hphi]
    exact smInt_indicator _ _ _
  have hDo : IsOpen D := (isOpen_polyBall (t + 1) s).preimage continuous_ofAdd
  have hDc : IsCompact D := by
    have := (isCompact_polyBall (k := k) (t + 1) s).image continuous_toAdd
    convert this using 1
    ext x
    constructor
    · intro hx
      exact ⟨Multiplicative.ofAdd x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hvol : (((muD k (t + 1) D).toReal : ℝ) : ℂ) ≠ 0 := by
    have h3 : (muD k (t + 1) D).toReal ≠ 0 := ENNReal.toReal_ne_zero.2
      ⟨(hDo.measure_pos _ ⟨0, zd⟩).ne', hDc.measure_lt_top.ne⟩
    exact_mod_cast h3
  have hg1 : evX g 1 ∈ twKer (rU τ σ) (polyBall (i + 1) s) 1 := by
    rw [hI] at hk
    exact (Submodule.smul_mem_iff _ hvol).1 hk
  have hfix : ∀ l ∈ polyBall (i + 1) s, rU τ σ l (evX g 1) = evX g 1 := by
    intro l hl
    have e1 := evX_left g (Multiplicative.toAdd l) 1
    have e2 := hev (Multiplicative.toAdd l) 0 hl zd 1
    rw [mul_one] at e1
    rw [one_mul] at e2
    have e3 : rU τ σ l (evX g 1) = evX g (uEl k i t (Multiplicative.toAdd l) 0) := e1.symm
    rw [e3, e2]
    simp
  have hzero : evX g 1 = 0 :=
    eq_zero_of_fixed_twKer (rU τ σ) (isSmooth_rU τ σ hτ hσ) _ (isCompact_polyBall (i + 1) s) hg1 hfix
  have hD : ∀ d : Fin (t + 1) → k, evX g (dEmb k i t d * 1) = 0 := by
    intro d
    by_cases hd : Multiplicative.ofAdd d ∈ polyBall (t + 1) s
    · rw [h1 d hd, hzero, smul_zero]
    · by_contra h
      exact hd (hsupp d h)
  have e : uEl k i t c d = uEl k i t c 0 * (dEmb k i t d * 1) := by
    simp only [mul_one, dEmb_eq, uEl_mul, zero_add, add_zero]
  rw [e, evX_left, hD, map_zero]
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
