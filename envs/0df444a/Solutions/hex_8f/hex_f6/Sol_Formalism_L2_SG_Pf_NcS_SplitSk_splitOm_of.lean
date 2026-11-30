-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.SplitSk.splitOm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:22.533504+00:00
-- url     : https://prove2.me/submissions/b0fa2cd3-f8df-480a-973c-0e5e756b3458

import Mathlib
import Definitions.hex_f0.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplitS
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
import Theorems.hex_9c.hex_25.Thm_Formalism_L2_SG_Pf_NcS_SplitSk_SplitSk_ident
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcS.SplitSk
theorem _root_.solution (h0 : AdTup) (h1 : OmDecomp) (h2 : OmFinVol) : Formalism.L2.SG.Pf.NcSplitS.SplitOm := by
  intro F E _ _ _ _ _ σ n J ψ r P MG MW hT νH Λ hStd hLat hdet hn hSWa hSWc hG hW hOm hC hK0 hKt
  classical
  obtain ⟨hsplit, hsurj, hproj, hrat, hinj, hmulI, hmulF, hsfI, hsfF, hsfHI, hsfHF, hKm, hKH⟩ :=
    h0 F E σ n J hStd.1 hStd.2.1
  have : SFinite MG.μGinf := hsfI _ hG.2.1
  have : SFinite MG.μGf := hsfF _ hG.2.2.1
  have : SFinite (amb MW.μHinf) := hsfHI r P _ hW.2.1
  have : SFinite (amb MW.μHf) := hsfHF r P _ hW.2.2.1
  obtain ⟨hc0, hcT⟩ := hKH Λ MG.μGf hLat hG.2.2.1 hK0 hKt r P MW.μHf hW.2.2.1
  obtain ⟨hKYm, hfin⟩ := h2 F E σ n J ψ (r + 1 + r) (tupH P) hT νH Λ MG.μGf hStd hdet (by omega) hn hSWa hSWc
    hLat hOm hG.2.2.1 hK0 hKt
  obtain ⟨Pv, hPv⟩ : ∃ Pv : ℝ, Pv = ∏' v : HeightOneSpectrum (𝓞 F),
      (omAt σ J ψ v ((gramE σ J (tupH P)).map (inclR (Fv F v)))
        {X | ∃ k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v, X = k • ratTup (Fv F v) (tupH P)}).toReal := ⟨_, rfl⟩
  rw [← hPv]
  simp only [← hPv] at hfin
  let s0 : (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E) → HA (Ainf F) σ J := fun y =>
    if h : ∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) (tupH P) = y then h.choose else 1
  have hs0 : ∀ y, (∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) (tupH P) = y) →
      s0 y • ratTup (F := F) (Ainf F) (tupH P) = y := by
    intro y hy
    simp only [s0, dif_pos hy]
    exact hy.choose_spec
  have hpos1 : (∫⁻ _ : HA (Ainf F) σ J, (1 : ENNReal) ∂MG.μGinf) * MG.μGf (Kf σ J Λ) ≠ 0 := by
    have := hG.2.1
    rw [lintegral_one]
    exact mul_ne_zero (IsOpen.measure_pos MG.μGinf isOpen_univ ⟨1, trivial⟩).ne' hK0.ne'
  have core : ∀ (μinf : Measure (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E))
      (νinf : Measure (HermR (Ainf F) σ (r + 1 + r)))
      (fibInf : HermR (Ainf F) σ (r + 1 + r) → Measure (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E)),
      SdW F E σ n J (Ainf F) (psiInf F ψ) (r + 1 + r) μinf →
      SdHerm F E σ (Ainf F) (psiInf F ψ) (r + 1 + r) νinf →
      IsFibreFamily μinf (gramR (Ainf F) σ J) Subtype.val
        {X | LinearIndependent (Ainf F ⊗[F] E) X} νinf Set.univ fibInf →
      ∀ f : HA (Ainf F) σ J → ENNReal, Measurable f →
      ∀ s : (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E) → HA (Ainf F) σ J,
        (∀ y, (∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) (tupH P) = y) →
          s y • ratTup (F := F) (Ainf F) (tupH P) = y) →
        (∫⁻ g, f g ∂MG.μGinf) * MG.μGf (Kf σ J Λ) =
          MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
            (ENNReal.ofReal Pv * ∫⁻ y, ∫⁻ h', f (s y * (h' : HA (Ainf F) σ J)) ∂MW.μHinf
              ∂(fibInf (hermOf (Ainf F) σ (gramE σ J (tupH P)) hT))) := by
    intro μinf νinf fibInf hμ hν hfib
    obtain ⟨ωf, hdec⟩ := h1 F E σ n J ψ (r + 1 + r) (tupH P) hT νH hStd hdet (by omega) hn hSWa hSWc hOm
      μinf νinf fibInf hμ hν hfib
    have hI := fun f hf s hs => SplitSk_ident MG MW νH Λ hsplit hsurj (hproj (r + 1 + r)) (hrat (r + 1 + r) (tupH P))
      (hinj (r + 1 + r)) hmulF hmulI (hKm Λ hLat) hG hW hC (fibInf (hermOf (Ainf F) σ (gramE σ J (tupH P)) hT))
      (ωf {X | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}) (fun A => hdec A _ hKYm) hcT.ne f hf s hs
    have hne : fibInf (hermOf (Ainf F) σ (gramE σ J (tupH P)) hT) ≠ 0 := by
      intro hz
      have h3 := hI (fun _ => 1) measurable_const s0 hs0
      rw [hz, lintegral_zero_measure, mul_zero, mul_zero] at h3
      exact hpos1 h3
    rw [← hfin μinf νinf fibInf hμ hν hfib hne ωf hdec]
    exact hI
  obtain ⟨μ0, hμ0⟩ := hOm.2.1
  obtain ⟨ν0, hν0⟩ := (hOm.2.2 μ0 hμ0).1
  obtain ⟨⟨μv, hμv⟩, hX⟩ := (hOm.2.2 μ0 hμ0).2 ν0 hν0
  obtain ⟨⟨νv, hνv⟩, hY⟩ := hX μv hμv
  obtain ⟨fib0, hfib0⟩ := (hY νv hνv).1
  have hPpos : 0 < Pv := by
    have h := core μ0 ν0 fib0 hμ0 hν0 hfib0 (fun _ => 1) measurable_const s0 hs0
    have h' : MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        (ENNReal.ofReal Pv * ∫⁻ y, ∫⁻ h', (fun _ : HA (Ainf F) σ J => (1 : ENNReal)) (s0 y * (h' : HA (Ainf F) σ J))
          ∂MW.μHinf ∂(fib0 (hermOf (Ainf F) σ (gramE σ J (tupH P)) hT))) ≠ 0 := h ▸ hpos1
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h').2).1)
  have hm0 : MG.μGf (Kf σ J Λ) ≠ 0 := hK0.ne'
  have hmT : MG.μGf (Kf σ J Λ) ≠ ⊤ := hKt.ne
  have hmR : 0 < (MG.μGf (Kf σ J Λ)).toReal := ENNReal.toReal_pos hm0 hmT
  have hcR : 0 < (MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal :=
    ENNReal.toReal_pos hc0.ne' hcT.ne
  have ha' : 0 < (MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal * Pv /
      (MG.μGf (Kf σ J Λ)).toReal := div_pos (mul_pos hcR hPpos) hmR
  refine ⟨(MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal * Pv / (MG.μGf (Kf σ J Λ)).toReal,
    ha', ⟨hOm.2.1, fun μinf hμ => ⟨(hOm.2.2 μinf hμ).1, fun νinf hν => ⟨?_, fun fibInf hfib f hf s hs => ?_⟩⟩⟩, ?_⟩
  · obtain ⟨⟨μv', hμv'⟩, hX'⟩ := (hOm.2.2 μinf hμ).2 νinf hν
    obtain ⟨⟨νv', hνv'⟩, hY'⟩ := hX' μv' hμv'
    exact (hY' νv' hνv').1
  · have h := core μinf νinf fibInf hμ hν hfib f hf s hs
    have hA : ENNReal.ofReal ((MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal * Pv /
        (MG.μGf (Kf σ J Λ)).toReal) * MG.μGf (Kf σ J Λ) =
        MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) * ENNReal.ofReal Pv := by
      calc _ = ENNReal.ofReal ((MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal * Pv /
            (MG.μGf (Kf σ J Λ)).toReal) * ENNReal.ofReal (MG.μGf (Kf σ J Λ)).toReal := by
            rw [ENNReal.ofReal_toReal hmT]
        _ = ENNReal.ofReal ((MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal * Pv /
            (MG.μGf (Kf σ J Λ)).toReal * (MG.μGf (Kf σ J Λ)).toReal) := (ENNReal.ofReal_mul ha'.le).symm
        _ = ENNReal.ofReal ((MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal * Pv) := by
            rw [div_mul_cancel₀ _ hmR.ne']
        _ = ENNReal.ofReal (MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J)))).toReal *
            ENNReal.ofReal Pv := ENNReal.ofReal_mul hcR.le
        _ = _ := by rw [ENNReal.ofReal_toReal hcT.ne]
    refine (ENNReal.mul_left_inj hm0 hmT).mp ?_
    rw [h, mul_right_comm, hA]
    ring
  · rw [mul_comm]
    exact div_mul_cancel₀ _ hmR.ne'
end Formalism.L2.SG.Pf.NcS.SplitSk
