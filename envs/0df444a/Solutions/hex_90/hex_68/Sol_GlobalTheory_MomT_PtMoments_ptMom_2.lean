-- Prove2me | solution 2 for GlobalTheory.MomT.PtMoments.ptMom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:19.805911+00:00
-- url     : https://prove2.me/submissions/2332dd23-f519-4fc6-bcac-a21cbf5d0349

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_93.hex_cf.Thm_GlobalTheory_MomT_PtMoments_clo_push
import Theorems.hex_37.hex_53.Thm_GlobalTheory_MomT_PtMoments_exists_cont
import Theorems.hex_e5.hex_93.Thm_GlobalTheory_MomT_PtMoments_lamC_mul
import Theorems.hex_df.hex_49.Thm_GlobalTheory_MomT_PtMoments_norm_sq_le
import Theorems.hex_76.hex_58.Thm_GlobalTheory_MomT_PtMoments_coc_int
import Theorems.hex_de.hex_96.Thm_GlobalTheory_MomT_PtMoments_al_unit
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_MomT_PtMoments_brk_per
import Theorems.hex_6f.hex_7e.Thm_GlobalTheory_MomT_PtMoments_mat_sum
import Theorems.hex_0e.hex_a1.Thm_GlobalTheory_MomT_PtMoments_pu_emb
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_MomT_PtMoments_Hf_pu
import Theorems.hex_51.hex_63.Thm_GlobalTheory_MomT_PtMoments_pu_mem
import Theorems.hex_62.hex_dd.Thm_GlobalTheory_MomT_PtMoments_exists_pt
import Theorems.hex_2b.hex_d7.Thm_GlobalTheory_MomT_PtMoments_pu_emb_smul
import Theorems.hex_80.hex_91.Thm_GlobalTheory_MomT_PtMoments_Wx_Wx
import Theorems.hex_6c.hex_31.Thm_GlobalTheory_MomT_PtMoments_jetC_pu
import Theorems.hex_f4.hex_a8.Thm_GlobalTheory_MomT_PtMoments_pairN_nat
import Theorems.hex_cc.hex_24.Thm_GlobalTheory_MomT_PtMoments_continuous_pairN
import Theorems.hex_3e.hex_c1.Thm_GlobalTheory_MomT_PtMoments_lamC_prod
import Theorems.hex_cc.hex_28.Thm_GlobalTheory_MomT_PtMoments_lamC_fact
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_MomT_PtMoments_ren_inj
import Theorems.hex_0c.hex_c4.Thm_GlobalTheory_MomT_PtMoments_ptTab_eq
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_0e.hex_95.Thm_Formalism_DivisionValues_NormSquareReduction_norm_sq_le
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_8c.hex_b4.Thm_GlobalTheory_InducedType_restrict_K
import Theorems.hex_6d.hex_09.Thm_GlobalTheory_MomT_CocInt_coc_int
import Theorems.hex_9c.hex_bf.Thm_GlobalTheory_MomT_CocInt_cocycle_integral
import Theorems.hex_72.hex_80.Thm_GlobalTheory_MomT_Heis_Wx_Wx
import Theorems.hex_de.hex_10.Thm_GlobalTheory_MomT_Heis_calculus
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_MomT_Riemann_riemann_sums
import Theorems.hex_09.hex_fb.Thm_GlobalTheory_MomT_SplitK_splitk
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_MomT_clo_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_MomT_clo_mul
import Theorems.hex_13.hex_f6.Thm_GlobalTheory_MonoJet_monomial_eq_sum_jet
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_T_admissible_lattice_basis_exists
import Theorems.hex_80.hex_47.Thm_GlobalTheory_T_fieldIso_lattices_form_taylor_correspond
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
variable {D : D7} {X : Fields} {s : Seam D X} {a b : ℕ}
namespace GlobalTheory.MomT.PtMoments
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (p : ℕ) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : X.K →+* ℂ_[p]) (Ω : ℂ_[p]) (ϖ : 𝓞 X.E) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → p ≠ 2 → Nat.Coprime (Ideal.absNorm cc) p → (∀ k, TaylorLogMetric.lamC lam (s.σ₀ k) = ι k) → (∀ τ, cD τ ∈ TaylorLogMetric.Qbar) → (ϖ : X.E) ∈ X.Kq → ϖ * X.conjO ϖ = (p : 𝓞 X.E) → IsCoprime ϖ (X.conjO ϖ) → (∀ τ, ‖ι (X.emb τ (ϖ : X.E))‖ < 1) → Even a → Even b → (ambOf s B χ cD).LaHyp a b ∅ → (ambOf s B χ cD).ESmooth a b → MomentsAt D cc δ (B.eNat χ) lam Ω → PtMom (ambOf s B χ cD) a b lam ι (fun τ => TaylorLogMetric.lamC lam (cD (s.iT τ)) / Ω) (star (ϖ : X.E) / (ϖ : X.E)) := by
  intro D X s cc δ B χ cD p _ lam ι Ω ϖ a b hX hs _ hp2 hcc hι hcD hϖ hN hco hsm ha hb hLa hE hM N N' hN1 hN2 t ⟨n, hn, ht⟩
  have hp : p.Prime := Fact.out
  obtain ⟨hδ, ⟨τ₀⟩, -, -, -, hLa⟩ := hLa
  have hL := (hLa N N' hN1 hN2).2
  have hadm := (GlobalTheory.T.fieldIso_lattices_form_taylor_correspond D X s cc δ B χ cD a b hs).2.1 N N' ha hb hN1 hN2
  have hn0 : n ≠ 0 := by rintro rfl; exact hp.ne_one (by simpa using hn)
  obtain ⟨N₀, hN₀, hM⟩ := hM a b _ _ hadm (pu s (emb (ambOf s B χ cD) t)) ⟨n, Nat.pos_of_ne_zero hn0, hn, by
    have := pu_mem B χ cD hs ht
    rwa [Nat.cast_smul_eq_nsmul, emb, map_nsmul] at this⟩
  obtain ⟨r, bb, hbb⟩ := GlobalTheory.T.admissible_lattice_basis_exists D cc δ p a b _ _ hp hcc hadm
  obtain ⟨μ, hμ, hM⟩ := hM r bb hbb
  choose β hβ hβm using fun i => exists_pt B χ cD hs hδ τ₀ (hbb.2 i)
  obtain ⟨hα, hα1⟩ := al_unit (ambOf s B χ cD) hX hδ hL lam ι hn0 ht
  set α := alV (ambOf s B χ cD).d (ambOf s B χ cD).sc (emb (ambOf s B χ cD) t) with hαd
  have hα0 : α ≠ 0 := Complex.exp_ne_zero _
  have hcj : ((X.conjO ϖ : 𝓞 X.E) : X.E) = star (ϖ : X.E) := rfl
  have hNE : (ϖ : X.E) * star (ϖ : X.E) = p := by
    have := congrArg (fun z : 𝓞 X.E => (z : X.E)) hN
    simpa [← hcj] using this
  have hpE : (p : X.E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hϖ0 : (ϖ : X.E) ≠ 0 := left_ne_zero_of_mul (hNE ▸ hpE)
  have hϖ1 : star (ϖ : X.E) ≠ 0 := right_ne_zero_of_mul (hNE ▸ hpE)
  set v : X.E := (N₀ : X.E) * (star (ϖ : X.E) / (ϖ : X.E)) with hv
  have hpv : (p : X.E) * v = ((N₀ * X.conjO ϖ ^ 2 : 𝓞 X.E) : X.E) := by
    push_cast
    change _ = _ * star (ϖ : X.E) ^ 2
    rw [hv, ← hNE]; field_simp
  have hvv : star v * v = ((N₀ ^ 2 : 𝓞 X.E) : X.E) := by
    push_cast
    rw [hv, star_mul, star_div₀, star_star, star_natCast]; field_simp
  obtain ⟨κ, hκ⟩ := (SplitK.splitk D X s (X.conjO ϖ) p hs fun τ τ' => by rw [hcj, hX.emb_star, hX.emb_star, hϖ τ τ']).1
  obtain ⟨κ', hκ'⟩ := (SplitK.splitk D X s ϖ p hs hϖ).1
  have hgood : ∀ y ∈ per (ambOf s B χ cD) N N', pu s (emb (ambOf s B χ cD) (v • y)) ∈
      goodLifts D (TaylorLogMetric.tor0 D cc δ) lam N₀ 1 (s.lat N) (s.lat N') := fun y hy => by
    refine AddSubgroup.subset_closure ⟨κ ^ 2, ?_, _, pu_mem B χ cD hs hy, ?_⟩
    · have h1 : D.host.conj (((κ ^ 2 : 𝓞 D.host.K) : D.host.K) : D.host.E) = ((((κ' : D.host.K)) ^ 2 : D.host.K) : D.host.E) := by
        push_cast
        rw [map_pow, hκ, hκ', ← hs.2, hcj, star_star]
      rw [h1, ← GlobalTheory.InducedType.restrict_K D (s.iT τ₀)]
      push_cast
      rw [hκ', ← map_pow, ← hs.1, hι]
      exact norm_sq_le (ι.comp (X.emb τ₀)) ϖ _ hN hco (hsm τ₀)
    · rw [pu_emb_smul B χ cD hs (κ := (κ : D.host.K) ^ 2 * N₀ / p)]
      · push_cast
        simp
      · push_cast
        rw [hκ, hcj, ← map_natCast s.iE N₀, ← map_natCast s.iE p, ← map_pow, ← map_mul, ← map_div₀, hv, ← hNE]
        congr 1; field_simp
  have key : ∀ k : HomE X.E a b × (DVar X.Tau a b →₀ ℕ), ∃ g : C(Fin r → ℤ_[p], ℂ_[p]), k.1 ∈ per (ambOf s B χ cD) N N' →
      jetC (ambOf s B χ cD).cD (Wx (ambOf s B χ cD) (v • k.1) (Wx (ambOf s B χ cD) t ((ambOf s B χ cD).e a b N N'))) k.2
        ∈ TaylorLogMetric.Qbar ∧
      TaylorLogMetric.lamC lam (jetC (ambOf s B χ cD).cD
        (Wx (ambOf s B χ cD) (v • k.1) (Wx (ambOf s B χ cD) t ((ambOf s B χ cD).e a b N N'))) k.2) = TaylorLogMetric.lamC lam α * μ g ∧
      ∀ c : Fin r → ℕ, g (fun i => (c i : ℤ_[p])) =
        TaylorLogMetric.lamC lam (brkE (ambOf s B χ cD) (v • k.1) (∑ i, (c i : X.E) • β i)) *
          ptTab ι (fun τ => TaylorLogMetric.lamC lam (cD (s.iT τ)) / Ω) (∑ i, (c i : X.E) • β i) k.2 := by
    rintro ⟨y, m⟩
    by_cases hy : y ∈ per (ambOf s B χ cD) N N'
    swap
    · exact ⟨0, fun h => absurd h hy⟩
    obtain ⟨hC, hJ⟩ := hM 1 _ (hgood y hy)
    obtain ⟨q, hq⟩ : ∃ q : ℤ, coc (ambOf s B χ cD) (v • y) (v • y) = q := by
      rw [((CocInt.cocycle_integral X _ a b N N' hX hδ hL).1 _ _ _).1, smul_smul, hvv]
      exact coc_int _ hX hδ hL hy (Submodule.smul_mem _ _ hy)
    have h7 := (Heis.calculus X (ambOf s B χ cD) a b).2.2.2.2.2.2.1
    have hjet := jetC_pu B χ cD hs α hα0 _ _ (h7 _ _ (h7 _ _ (hE N N' hN1 hN2))) (Wx_Wx B χ cD hs hp2 N N' (v • y) t q hq) m
    obtain ⟨g₀, hg₀⟩ := exists_cont (p := p)
      (fun c : Fin r → ℕ => TaylorLogMetric.lamC lam (brkE (ambOf s B χ cD) (v • y) (∑ i, (c i : X.E) • β i))) fun c c' => by
        have h1 : ∑ i, ((c i + p * c' i : ℕ) : X.E) • β i = ∑ i, (c i : X.E) • β i + (p : X.E) • ∑ i, (c' i : X.E) • β i := by
          simp only [Nat.cast_add, Nat.cast_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        rw [h1, brk_per _ hX hδ hL]
        · rw [smul_smul, hpv]; exact Submodule.smul_mem _ _ hy
        · exact Submodule.sum_mem _ fun i _ => by
            rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (hβ i) _
    obtain ⟨l, γ, yy, hγ1, hγ2⟩ := GlobalTheory.MonoJet.monomial_eq_sum_jet D p a b lam (m.mapDomain fun v => (s.iT v.1, v.2))
    let G : Fin l → C(Fin r → ℤ_[p], ℂ_[p]) := fun i =>
      g₀ * ⟨fun c => ∏ j, TaylorLogMetric.pairN D lam Ω bb (yy i j) c, continuous_finset_prod _ fun j _ => continuous_pairN lam Ω bb _⟩
    have hG := fun i => hJ _ (yy i) (G i) fun c => by
      change g₀ _ * _ = _
      rw [hg₀]
      congr 2
      rw [← funext hβm, ← mat_sum, ← pu_emb B χ cD hs, TaylorLogMetric.kap, Hf_pu B χ cD hs, brkE, brk, altE, neg_mul]
    obtain ⟨c1, c2⟩ := lamC_prod lam m (fun k => cD (s.iT k.1)) fun k => hcD _
    obtain ⟨f1, f2⟩ := lamC_fact lam m
    refine ⟨(m.prod fun k n => TaylorLogMetric.lamC lam (cD (s.iT k.1)) ^ n) • ∑ i, γ i • G i, fun _ => ⟨?_, ?_, fun c => ?_⟩⟩
    · rw [hjet]; exact mul_mem hα (mul_mem c1 (mul_mem f1 (hC _)))
    · rw [hjet, lamC_mul lam hα (mul_mem c1 (mul_mem f1 (hC _))), lamC_mul lam c1 (mul_mem f1 (hC _)), lamC_mul lam f1 (hC _),
        c2, f2]
      simp only [map_smul, map_sum, smul_eq_mul, ← hG, ← hγ1, Finsupp.prod_mapDomain_index_inj ren_inj]
      rfl
    · rw [ptTab_eq lam hs hι, hγ2, mat_sum]
      simp only [G, hβm, ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk, hg₀,
        pairN_nat, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  choose g hg using key
  refine ⟨N₀, hN₀, fun y hy m => (hg (y, m) hy).1, ?_⟩
  refine clo_congr (clo_mul (J := fun k => μ (g k)) ?_ (TaylorLogMetric.lamC lam α) hα1.le) subset_rfl subset_rfl fun k hk => (hg k hk).2.1
  refine clo_push (Riemann.riemann_sums p r μ _ g hμ) (fun c => ∑ i, (c i : X.E) • β i) (fun c => ?_)
    (fun c k hk => (hg k hk).2.2 c) fun _ _ => rfl
  exact Submodule.sum_mem _ fun i _ => by
    rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (hβ i) _
end GlobalTheory.MomT.PtMoments
