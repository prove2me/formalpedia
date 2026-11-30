-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocO.avgVanish_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:20.160547+00:00
-- url     : https://prove2.me/submissions/f3bfebab-eb12-4fc4-b74f-474d3b33d764

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_d4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCell
import Theorems.hex_4b.hex_c5.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_vEl_ap
import Theorems.hex_09.hex_cc.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_vEl_mem
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_exists_vEl
import Theorems.hex_bd.hex_27.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_sigX_cEl
import Theorems.hex_a2.hex_49.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_levi_conj_vEl
import Theorems.hex_85.hex_49.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_wEl_mul_sEmb
import Theorems.hex_a2.hex_85.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_mirChar_conj
import Theorems.hex_11.hex_97.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_isSmooth_rho1
import Theorems.hex_01.hex_46.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_mem_twKer_of_qO
import Theorems.hex_a5.hex_db.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_continuous_psiHom
import Theorems.hex_77.hex_e5.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_resChr_last
import Theorems.hex_7e.hex_b2.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_isOpen_resChr_ker
import Theorems.hex_a7.hex_f5.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocO_exists_polyBall_of_isCompact
import Theorems.hex_31.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_LocO_avgVanish_of_fibre__b3dc16ef9769
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_35.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Fib_dEmb_add
import Theorems.hex_33.hex_64.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Fib_fibre_isLocallyConstant_hasCompactSupport
import Theorems.hex_38.hex_84.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mirChar_ker_open
import Theorems.hex_9d.hex_67.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Grp_mirUin_normal
import Theorems.hex_cf.hex_da.Thm_GlobalTheory_CompanionTheory_MirFourier_exists_mem_twKer_polyBall
import Theorems.hex_0c.hex_a7.Thm_GlobalTheory_CompanionTheory_MirFourier_isCompact_polyBall
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_CompanionTheory_MirFourier_isOpen_polyBall
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.MirFourier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocO
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocO
theorem _root_.solution {i t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
    (hτ : IsSmooth τ.ρ) (f : XS τ σ) (m : Mir k ((i + 1) + t)) (y : Mir k ((i + 1) + t + 1))
    (hy : y = wEl k i t * sEmb k ((i + 1) + t) m) (hq : qO τ σ ψ (intO f y) = 0) :
    AvgVanish (HPG k (i + 1) (t + 1)) (sigX τ σ) (MirUin k ((i + 1) + t + 1)) (mirChar k ψ ((i + 1) + t)) f y := by
  letI : MeasurableSpace (Fin (t + 1) → k) := borel _
  haveI : BorelSpace (Fin (t + 1) → k) := ⟨rfl⟩
  haveI : (muD k (t + 1)).IsAddHaarMeasure := by
    unfold muD
    infer_instance
  have hnorm := Grp.mirUin_normal (k := k) ((i + 1) + t + 1)
  obtain ⟨s₁, hs₁⟩ := exists_mem_twKer_polyBall ψ (rho1 τ σ.V) _ _ (mem_twKer_of_qO ψ τ σ _ hq)
  have hfib := fun f' : XS τ σ => Fib.fibre_isLocallyConstant_hasCompactSupport k i t τ σ f' y
  obtain ⟨s₂, hs₂⟩ := exists_polyBall_of_isCompact (t + 1) (hfib f).2
  obtain ⟨L, hL⟩ : ∃ L : Subgroup (Mir k ((i + 1) + t + 1)), L = ((polyBall (k := k) (i + 1) s₁).prod (polyBall (k := k) (t + 1) s₂)).map (psiHom i t y) := ⟨_, rfl⟩
  have hLU : L ≤ MirUin k ((i + 1) + t + 1) := by
    rw [hL]
    rintro _ ⟨p, -, rfl⟩
    exact hnorm.conj_mem' _ (vEl_mem i t _) y
  have hLc : IsCompact (L : Set (Mir k ((i + 1) + t + 1))) := by
    rw [hL, Subgroup.coe_map, Subgroup.coe_prod]
    exact ((isCompact_polyBall _ _).prod (isCompact_polyBall _ _)).image (continuous_psiHom i t y)
  have hθ : IsOpen (((mirChar k ψ ((i + 1) + t)).comp (Subgroup.inclusion hLU)).ker : Set L) := by
    have h1 := Grp.mirChar_ker_open (k := k) ψ hψ ((i + 1) + t)
    exact h1.preimage (Continuous.subtype_mk continuous_subtype_val _)
  have hmem : ∀ l ∈ L, ∃ p ∈ (polyBall (k := k) (i + 1) s₁).prod (polyBall (k := k) (t + 1) s₂), psiHom i t y p = l := by
    rw [hL]
    exact fun l hl => hl
  have hmem' : ∀ p ∈ (polyBall (k := k) (i + 1) s₁).prod (polyBall (k := k) (t + 1) s₂), psiHom i t y p ∈ L := by
    rw [hL]
    exact fun p hp => ⟨p, hp, rfl⟩
  have hcj : ∀ W : Mir k ((i + 1) + t + 1), y * (y⁻¹ * W * y) * y⁻¹ = W := fun W => by group
  have hch : ∀ (p : Multiplicative (Fin (i + 1) → k) × Multiplicative (Fin (t + 1) → k)) (hp : psiHom i t y p ∈ L),
      mirChar k ψ ((i + 1) + t) (Subgroup.inclusion hLU ⟨psiHom i t y p, hp⟩) = Circle.toUnits (ψ (p.1.toAdd (Fin.last i))) := by
    intro p hp
    refine mirChar_conj ψ i t m _ p.2.toAdd _ ?_
    rw [← hy]
    rfl
  have hce : ∀ (b : polyBall (k := k) (i + 1) s₁) (a : Fin (t + 1) → k),
      cEl k i t (b : Multiplicative (Fin (i + 1) → k)).toAdd * dEmb k i t a =
        dEmb k i t a * cEl k i t (b : Multiplicative (Fin (i + 1) → k)).toAdd := fun b a =>
    Grp.mirUin_comm (vEl_mem i t _) (vEl_mem i t _)
  have hL1 : ∀ l : L, ∃ (b : polyBall (k := k) (i + 1) s₁) (a : Fin (t + 1) → k), a ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} ∧
      y * (l : Mir k ((i + 1) + t + 1)) * y⁻¹ = cEl k i t (b : Multiplicative (Fin (i + 1) → k)).toAdd * dEmb k i t a ∧
      mirChar k ψ ((i + 1) + t) (Subgroup.inclusion hLU l) = resChr ψ (Pi.single (Fin.last i) 1) (polyBall (k := k) (i + 1) s₁) b := by
    rintro ⟨l, hl⟩
    obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hmem l hl
    refine ⟨⟨p.1, hp1⟩, p.2.toAdd, hp2, ?_, ?_⟩
    · rw [← vEl_ap]
      exact hcj _
    · rw [resChr_last]
      exact hch p hl
  have hL2 : ∀ b : polyBall (k := k) (i + 1) s₁, ∃ l : L, y * (l : Mir k ((i + 1) + t + 1)) * y⁻¹ = cEl k i t (b : Multiplicative (Fin (i + 1) → k)).toAdd ∧
      mirChar k ψ ((i + 1) + t) (Subgroup.inclusion hLU l) = resChr ψ (Pi.single (Fin.last i) 1) (polyBall (k := k) (i + 1) s₁) b := by
    intro b
    have hp := hmem' ((b : Multiplicative (Fin (i + 1) → k)), 1) ⟨b.2, Subgroup.one_mem _⟩
    refine ⟨⟨_, hp⟩, hcj _, ?_⟩
    rw [resChr_last]
    exact hch _ hp
  have hL3 : ∀ a ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂}, ∃ l : L, y * (l : Mir k ((i + 1) + t + 1)) * y⁻¹ = dEmb k i t a ∧
      mirChar k ψ ((i + 1) + t) (Subgroup.inclusion hLU l) = 1 := by
    intro a ha
    have hp := hmem' (1, Multiplicative.ofAdd a) ⟨Subgroup.one_mem _, ha⟩
    refine ⟨⟨_, hp⟩, hcj _, ?_⟩
    rw [hch _ hp]
    simp

  have hU : ∀ u ∈ MirUin k ((i + 1) + t + 1), ∃ h ∈ HPG k (i + 1) (t + 1), ∃ a : Fin (t + 1) → k, y * u * y⁻¹ = h * dEmb k i t a := by
    intro u hu
    obtain ⟨v, rfl⟩ := exists_vEl i t u hu
    rw [hy, wEl_mul_sEmb, levi_conj_vEl]
    obtain ⟨w, hw⟩ : ∃ w : Fin ((i + 1) + t + 1) → k, w = ((wGL k i t * (m : GL (Fin ((i + 1) + t + 1)) k) : GL (Fin ((i + 1) + t + 1)) k) :
      Matrix (Fin ((i + 1) + t + 1)) (Fin ((i + 1) + t + 1)) k).mulVec v := ⟨_, rfl⟩
    rw [← hw]
    refine ⟨cEl k i t fun j => w (Fin.castAdd (t + 1) j), cEl_mem i t _, fun j => w (Fin.natAdd (i + 1) j), ?_⟩
    rw [← vEl_ap]
    congr 1
    exact (Fin.append_castAdd_natAdd (m := i + 1) (n := t + 1)).symm
  have hsupp : ∀ a, evX f (dEmb k i t a * y) ≠ 0 → a ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} :=
    fun a ha => hs₂ a (subset_tsupport _ ha)
  have hD0 : (0 : Fin (t + 1) → k) ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} := (polyBall (k := k) (t + 1) s₂).one_mem
  have hDs : ∀ a a', a ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} → a' ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} → a - a' ∈ {a | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} :=
    fun a a' h h' => (polyBall (k := k) (t + 1) s₂).div_mem h h'
  have hDc : IsCompact {a : Fin (t + 1) → k | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} :=
    by
      have h : {a : Fin (t + 1) → k | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} =
          Multiplicative.toAdd '' (polyBall (k := k) (t + 1) s₂ : Set (Multiplicative (Fin (t + 1) → k))) := by
        ext a
        exact ⟨fun h => ⟨Multiplicative.ofAdd a, h, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
      rw [h]
      exact (isCompact_polyBall (t + 1) s₂).image continuous_toAdd
  have hDo : IsOpen {a : Fin (t + 1) → k | Multiplicative.ofAdd a ∈ polyBall (k := k) (t + 1) s₂} :=
    (isOpen_polyBall (t + 1) s₂).preimage continuous_ofAdd
  exact avgVanish_of_fibre' (muD k (t + 1)) (HPG k (i + 1) (t + 1)) (sigX τ σ) _ _ (rho1 τ σ.V) (isSmooth_rho1 τ hτ σ.V) (polyBall (k := k) (i + 1) s₁) (isCompact_polyBall _ _)
    (resChr ψ _ (polyBall (k := k) (i + 1) s₁)) (isOpen_resChr_ker ψ hψ i _) (fun b => ⟨cEl k i t (b : Multiplicative (Fin (i + 1) → k)).toAdd, cEl_mem i t _⟩)
    (fun b w => sigX_cEl τ σ _ w) (dEmb k i t) (Fib.dEmb_add i t) hce y _ hD0 hDs hDc hDo L hLU hLc hθ
    hL1 hL2 hL3 hU hfib f hsupp hs₁
end GlobalTheory.CompanionTheory.BZPhiPG.LocO
