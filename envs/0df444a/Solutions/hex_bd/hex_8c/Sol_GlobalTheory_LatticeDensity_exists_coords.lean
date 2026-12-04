-- Prove2me | solution 1 for GlobalTheory.LatticeDensity.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:37:45.212831+00:00
-- url     : https://prove2.me/submissions/3efcecb8-6ef0-4147-9b5e-bfbab5d70cdc

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Theorems.hex_3b.hex_03.Thm_GlobalTheory_LatticeDensity_sigR_algebraMap
import Theorems.hex_59.hex_84.Thm_GlobalTheory_LatticeDensity_algebraMap_inj
import Theorems.hex_64.hex_c6.Thm_GlobalTheory_LatticeDensity_algebraMap_mem_iff
import Theorems.hex_3a.hex_04.Thm_GlobalTheory_LatticeDensity_trace_mem
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_LatticeDensity_exists_dual
import Theorems.hex_49.hex_da.Thm_GlobalTheory_LatticeDensity_exists_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_c7.hex_1e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeActions_sigR_mem
import Theorems.hex_2b.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryLatticeOrthogonal_sigR_mem
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_LocalDensityCompare_modTop
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_LocalDensityCompare_topRing
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_9c.hex_0c.Thm_GlobalTheory_SelfDualLatticeCompare_hR_self
import Theorems.hex_41.hex_aa.Thm_GlobalTheory_SelfDualLatticeCompare_sigR_sigR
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F)) {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.LatticeDensity
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J)
    {w : Fv F v ⊗[F] E} {t n : v.adicCompletionIntegers F}
    (hw : w ∈ SelfDualLatticeActions.OEv E v) (hD : IsUnit (t ^ 2 - 4 * n))
    (ht : w + sigR (Fv F v) σ w = algebraMap (Fv F v) (Fv F v ⊗[F] E) t)
    (hn : w * sigR (Fv F v) σ w = algebraMap (Fv F v) (Fv F v ⊗[F] E) n)
    {L : Submodule (SelfDualLatticeActions.OEv E v) (SelfDualLatticeActions.Wv E v M)}
    (hL : SelfDualLatticeActions.IsSelfDualLat v σ J L) (hb : SelfDualLatticeActions.HasOrthonormalBasis v σ J L)
    {ψ : AddChar (Fv F v) ℂ} {m : ℤ} (hm : SelfDualUnramifiedPlaces.DualExponent v ψ m) :
    ∃ e : (Fin 1 → Fin M → Fv F v ⊗[F] E) ≃L[Fv F v] (Fin M × Fin 2 → Fv F v),
      (∀ X, X 0 ∈ L ↔ ∀ i, e X i ∈ v.adicCompletionIntegers F) ∧
      (∀ X, qR (Fv F v) σ J (X 0) = ∑ i : Fin M,
        (e X (i, 0) ^ 2 + t * e X (i, 0) * e X (i, 1) + n * e X (i, 1) ^ 2)) ∧
      ∀ Y, (∀ i, Valued.v (e Y i) ≤ WithZero.exp m) ↔
        ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, X 0 ∈ L → ψ (BR (Fv F v) σ J X Y) = 1 := by
  haveI := GlobalTheory.LocalDensityCompare.modTop (E := E) v
  haveI := GlobalTheory.LocalDensityCompare.topRing (E := E) v
  obtain ⟨c, hc, h1, h2⟩ := exists_dual v hσ hw hD ht hn
  obtain ⟨g, hg, hh⟩ := exists_frame v hL hb
  let e : (Fin 1 → Fin M → Fv F v ⊗[F] E) ≃ₗ[Fv F v] (Fin M × Fin 2 → Fv F v) :=
    { toFun := fun X p => Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (c p.2 * g (X 0) p.1)
      invFun := fun x _ => g.symm fun i =>
        algebraMap (Fv F v) _ (x (i, 0)) + algebraMap (Fv F v) _ (x (i, 1)) * w
      map_add' := fun X Y => by
        funext p
        simp [mul_add]
      map_smul' := fun a X => by
        funext p
        have : g ((a • X) 0) = a • g (X 0) := (g.restrictScalars (Fv F v)).map_smul a (X 0)
        change Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (c p.2 * g ((a • X) 0) p.1) =
          a • Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (c p.2 * g (X 0) p.1)
        rw [this, Pi.smul_apply, mul_smul_comm, map_smul]
      left_inv := fun X => by
        funext a
        rw [Subsingleton.elim a 0, LinearEquiv.symm_apply_eq]
        funext i
        exact (h1 _).symm
      right_inv := fun x => by
        funext ⟨i, j⟩
        simp only [LinearEquiv.apply_symm_apply]
        fin_cases j
        · exact (h2 _ _).1
        · exact (h2 _ _).2 }
  have he : ∀ X p, e X p = Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (c p.2 * g (X 0) p.1) :=
    fun _ _ => rfl
  have hg' : ∀ (X : Fin 1 → Fin M → Fv F v ⊗[F] E) i, g (X 0) i =
      algebraMap (Fv F v) _ (e X (i, 0)) + algebraMap (Fv F v) _ (e X (i, 1)) * w :=
    fun X i => h1 _
  refine ⟨{ e with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap },
    fun X => ?_, fun X => ?_, fun Y => ?_⟩
  · rw [hg]
    constructor
    · intro h p
      exact trace_mem v hσ (mul_mem (hc _) (h _))
    · intro h i
      rw [hg']
      exact add_mem ((algebraMap_mem_iff v _).2 (h _))
        (mul_mem ((algebraMap_mem_iff v _).2 (h _)) hw)
  · apply algebraMap_inj (E := E) v
    rw [← hR_self _ hσ hJ, hh, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = algebraMap (Fv F v) _
      (e X (i, 0) ^ 2 + t * e X (i, 0) * e X (i, 1) + n * e X (i, 1) ^ 2)
    rw [hg']
    simp only [map_add, map_mul, map_pow, sigR_algebraMap, ← ht, ← hn]
    ring
  · change (∀ i, Valued.v (e Y i) ≤ WithZero.exp m) ↔ _
    have hB : ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, BR (Fv F v) σ J X Y =
        ∑ i, Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (sigR (Fv F v) σ (g (X 0) i) * g (Y 0) i) := by
      intro X
      rw [BR, Fin.sum_univ_one, hh, map_sum]
    constructor
    · intro h X hX
      have hX' := fun i => SelfDualLatticeActions.sigR_mem v σ ((hg _).1 hX i)
      have : Valued.v (BR (Fv F v) σ J X Y) ≤ WithZero.exp m := by
        rw [hB]
        refine Valuation.map_sum_le _ fun i _ => ?_
        rw [hg' Y, mul_add, ← mul_assoc, mul_comm _ (algebraMap (Fv F v) _ (e Y (i, 0))),
          mul_comm _ (algebraMap (Fv F v) _ (e Y (i, 1))), mul_assoc, ← Algebra.smul_def,
          ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        refine Valuation.map_add_le _ ?_ ?_
        · rw [map_mul]
          exact mul_le_of_le_of_le_one (h _) (trace_mem v hσ (hX' i))
        · rw [map_mul]
          exact mul_le_of_le_of_le_one (h _) (trace_mem v hσ (mul_mem (hX' i) hw))
      simpa using (hm _).2 this 1 (one_mem _)
    · intro h ⟨i, j⟩
      refine (hm _).1 fun s hs => ?_
      have := h (fun _ => g.symm (Pi.single i (algebraMap (Fv F v) _ s * sigR (Fv F v) σ (c j)))) (by
        rw [hg, LinearEquiv.apply_symm_apply]
        intro k
        rw [Pi.single_apply]
        split_ifs
        · exact mul_mem ((algebraMap_mem_iff v _).2 hs) (SelfDualLatticeActions.sigR_mem v σ (hc j))
        · exact zero_mem _)
      rw [hB, LinearEquiv.apply_symm_apply, Finset.sum_eq_single i
        (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp), Pi.single_eq_same,
        map_mul (sigR (Fv F v) σ), sigR_algebraMap, sigR_sigR _ hσ, mul_assoc, ← Algebra.smul_def,
        map_smul, smul_eq_mul, mul_comm] at this
      exact this
end GlobalTheory.LatticeDensity
