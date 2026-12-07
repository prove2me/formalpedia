-- Prove2me | solution 2 for GlobalTheory.KerLaw.thC_left_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:52.450376+00:00
-- url     : https://prove2.me/submissions/74c38806-08a1-40ba-9f1c-ec0fcea70caa

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepsEquiv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLaws
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgree
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_00.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThCLeftStab
import Theorems.hex_4f.hex_c0.Thm_GlobalTheory_KerLaw_core
import Theorems.hex_66.hex_4b.Thm_GlobalTheory_KerLaw_eNat_mem
import Theorems.hex_99.hex_0e.Thm_GlobalTheory_KerLaw_aa_le
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_KerLaw_vac_leftE
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_af.hex_3c.Thm_GlobalTheory_FinWeil_AdelicChar_embT_conj
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_FourthRootStd_delta_ne_zero
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_2d.hex_ab.Thm_GlobalTheory_InertSign_delta_ne_zero
import Theorems.hex_bb.hex_4c.Thm_GlobalTheory_InertSign_embT_conj
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_73.hex_15.Thm_GlobalTheory_Mem_NatEqui_eqP
import Theorems.hex_a0.hex_24.Thm_GlobalTheory_OnCoord_embT_conj
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PeriodTransport_seam_lattices
import Theorems.hex_f5.hex_8c.Thm_GlobalTheory_RatEqui_embT_conj
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_24.hex_51.Thm_GlobalTheory_ThetaInter_klat_facts
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_68.hex_37.Thm_GlobalTheory_ThetaMove_Moved_isHerm_formV
import Theorems.hex_ac.hex_24.Thm_GlobalTheory_ThetaMove_SeamMoves_alV_eq
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_ThetaMove_SeamMoves_delta_ne_zero
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_ThetaMove_SeamMoves_form_reidx
import Theorems.hex_c4.hex_2b.Thm_GlobalTheory_ThetaMove_SeamMoves_isHerm_formV
import Theorems.hex_a6.hex_61.Thm_GlobalTheory_ThetaMove_Transport_inter_transport
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H NumberField IsDedekindDomain Classical
open GlobalTheory.MomT GlobalTheory.MomT.CocInt GlobalTheory.ThetaMove
noncomputable section
open GlobalTheory GlobalTheory.KerLaw
open GlobalTheory.ThetaMove.SeamMoves
namespace GlobalTheory.KerLaw
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ), s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → TaylorLogMetric.IsChi D χ → ∀ (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), TaylorLogMetric.admitted D a b (s.lat N) (s.lat N') → ∀ (SS : Finset (HeightOneSpectrum (𝓞 X.E))) (c : ℕ) (Ξ : HomE X.E a b → ℂ), 0 < c → (∀ P ∈ SS, conjPrime₂ P ∉ SS) → (∀ P ∈ SS, ((D.host.QS : ℕ) : 𝓞 X.E) ∉ P.asIdeal ∧ ((D.host.q : ℕ) : 𝓞 X.E) ∉ P.asIdeal) → (∀ x, ∀ z ∈ mulLat c (homAt SS N N'), Ξ (x + z) = Ξ x) → ∀ (γ : UF X.E b), gmap γ.1 N' = N' → ∀ k : ℂ, (∀ x, Ξ (γ.1.toLinearMap ∘ₗ x) = k * Ξ x) → ∀ z : VCx X.Tau a b, thC (X.embC (ambOf s B χ cD : Amb X).σ₀) (ambOf s B χ cD : Amb X).δ (ambOf s B χ cD : Amb X).d (ambOf s B χ cD : Amb X).sc (ambOf s B χ cD : Amb X).AA SS N N' c Ξ ((ambOf s B χ cD : Amb X).e a b N N') (fun τ => (((LinearMap.toMatrix' γ.1.toLinearMap).map (X.embC (ambOf s B χ cD : Amb X).σ₀ τ)) * Matrix.of (z τ) : Matrix _ _ ℂ)) = k * thC (X.embC (ambOf s B χ cD : Amb X).σ₀) (ambOf s B χ cD : Amb X).δ (ambOf s B χ cD : Amb X).d (ambOf s B χ cD : Amb X).sc (ambOf s B χ cD : Amb X).AA SS N N' c Ξ ((ambOf s B χ cD : Amb X).e a b N N') z := by
  intro D X s cc δ B χ cD hok hcc hδ hχ a b N N' hA SS c Ξ hc hSS h2q hΞ γ hγ k hk z
  have hC : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hT : Nonempty X.Tau := (⟨D.eTau.symm (Classical.arbitrary _)⟩ : Nonempty D.what₂.Tau).map s.iT.symm
  have hK : StandardLatticesGL3.KLat D (TaylorLogMetric.tor0 D cc δ) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (s.lat N) (s.lat N')) :=
    Or.inr ⟨_, _, hA.2.2.1, hA.2.2.2, rfl⟩
  obtain ⟨f1, -, f3, f4⟩ := GlobalTheory.ThetaInter.klat_facts hC hK
  have hq := (GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ hC a b _ hK).2.2.2.2.2.2
  have hlam := (GlobalTheory.PeriodTransport.seam_lattices X D s cc δ B χ cD hok).2 a b N N'
  obtain ⟨-, h2, h3⟩ := (Transport.inter_transport _ _ (reidx s a b) (Formalism.L2.Ker.HV (ambOf s B χ cD).sc)
    (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau a b) (alV (ambOf s B χ cD).d (ambOf s B χ cD).sc) (TaylorLogMetric.al D B.tor)
    (lam (ambOf s B χ cD) N N') (lam (ambOf s B χ cD) N N') (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N'))
    (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N')) 0 (form_reidx s _ a b) hlam hlam
    (fun x hx => by
      obtain ⟨m, hm⟩ := hq (reidx s a b x) ((hlam x).1 hx)
      exact alV_eq s B x hm)
    (isHerm_formV _ _ _ _) f3 f4).1
  have hfg : (lam (ambOf s B χ cD) N N').FG := by
    have e : lam (ambOf s B χ cD) N N' =
        (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N')).map (reidx s a b).symm.toLinearMap.toAddMonoidHom := by
      ext x
      rw [hlam]
      refine ⟨fun h => ⟨_, h, (reidx s a b).symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      change reidx s a b ((reidx s a b).symm y) ∈ _
      rwa [LinearEquiv.apply_symm_apply]
    rw [e]
    obtain ⟨S, hS⟩ := f1
    exact ⟨S.image _, by rw [Finset.coe_image, ← AddMonoidHom.map_closure, hS]⟩
  exact core (ambOf s B χ cD) (fun τ x => by
      change s.σ₀ (X.emb τ (star x)) = starRingEnd ℂ (s.σ₀ (X.emb τ x))
      rw [hok.1, hok.1, hok.2, GlobalTheory.InertSign.embT_conj]) (delta_ne_zero B) hc hSS
    (fun P hP => aa_le s B χ cD (h2q P hP).1 (h2q P hP).2) h2 hfg (h3 _ (eNat_mem B χ hC hA.2.2.1 hA.2.2.2)) hΞ γ hγ
    (vac_leftE s B χ cD hok (GlobalTheory.Mem.NatEqui.eqP D cc δ B χ hcc hδ hχ) hA γ hγ) hk z
end GlobalTheory.KerLaw
