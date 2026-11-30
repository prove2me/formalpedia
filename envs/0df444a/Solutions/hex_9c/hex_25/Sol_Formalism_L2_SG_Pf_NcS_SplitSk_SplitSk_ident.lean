-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.SplitSk.SplitSk_ident
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:57.84813+00:00
-- url     : https://prove2.me/submissions/7bfcb2b0-cc3a-44f5-801c-405017d10ee8

import Mathlib
import Definitions.hex_f0.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplitS
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
import Theorems.hex_b3.hex_aa.Thm_Formalism_L2_SG_Pf_NcS_SplitSk_SplitSk_finFactor
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {P : Frame E n r}
namespace Formalism.L2.SG.Pf.NcS.SplitSk
theorem _root_.solution (MG : MeasG σ J r) (MW : MeasW σ J P) (νH : Measure (Fin (r + 1 + r) → Fin n → AF F ⊗[F] E))
    (Λ : Set (Fin n → E)) (hsplit : Measurable (splitA σ J))
    (hsurj : ∀ (g₁ : HA (Ainf F) σ J) (g₂ : HA (Af F) σ J), ∃ g, splitA σ J g = (g₁, g₂))
    (hproj : ∀ (g : HA (AF F) σ J) (X : Fin (r + 1 + r) → Fin n → AF F ⊗[F] E),
      projInf (g • X) = (splitA σ J g).1 • projInf X ∧ projFin (g • X) = (splitA σ J g).2 • projFin X)
    (hrat : projInf (ratTup (F := F) (AF F) (tupH P)) = ratTup (Ainf F) (tupH P) ∧
      projFin (ratTup (F := F) (AF F) (tupH P)) = ratTup (Af F) (tupH P))
    (hinj : ∀ X Y : Fin (r + 1 + r) → Fin n → AF F ⊗[F] E, projInf X = projInf Y → projFin X = projFin Y → X = Y)
    (hmulF : ∀ g : HA (Af F) σ J, Measurable (fun h : HA (Af F) σ J => g * h))
    (hmulI : ∀ g : HA (Ainf F) σ J, Measurable (fun h : HA (Ainf F) σ J => g * h))
    [SFinite MG.μGinf] [SFinite MG.μGf] [SFinite (amb MW.μHinf)] [SFinite (amb MW.μHf)]
    (hK : MeasurableSet (Kf σ J Λ : Set (HA (Af F) σ J)))
    (hG : MG.IsTextNorm) (hW : MW.IsTextNorm)
    (hC : IsCompatT F E σ n J (tupH P) MG.μG MW.μH νH)
    (fibI : Measure (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E)) (w : ENNReal)
    (hdec : ∀ A : (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E) → ENNReal,
      ∫⁻ y, A (projInf y) * {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E |
        ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1 (projFin y) ∂νH = w * ∫⁻ z, A z ∂fibI)
    (hc : MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) ≠ ⊤)
    (f : HA (Ainf F) σ J → ENNReal) (hf : Measurable f)
    (s : (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E) → HA (Ainf F) σ J)
    (hs : ∀ y, (∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) (tupH P) = y) →
      s y • ratTup (F := F) (Ainf F) (tupH P) = y) :
    (∫⁻ g, f g ∂MG.μGinf) * MG.μGf (Kf σ J Λ) =
      MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        (w * ∫⁻ y, ∫⁻ h', f (s y * (h' : HA (Ainf F) σ J)) ∂MW.μHinf ∂fibI) := by
  classical
  obtain ⟨-, hGinf, hGf, -, -, hGsplit⟩ := hG
  obtain ⟨-, hHinf, hHf, -, -, -, -, -, hHsplit, -, -⟩ := hW
  have hind : Measurable ((Kf σ J Λ : Set (HA (Af F) σ J)).indicator (1 : HA (Af F) σ J → ENNReal)) :=
    measurable_one.indicator hK
  let sf : (Fin (r + 1 + r) → Fin n → Af F ⊗[F] E) → HA (Af F) σ J := fun x =>
    if h : ∃ k : HA (Af F) σ J, k • ratTup (F := F) (Af F) (tupH P) = x then h.choose else 1
  have hsf : ∀ x, (∃ k : HA (Af F) σ J, k • ratTup (F := F) (Af F) (tupH P) = x) →
      sf x • ratTup (F := F) (Af F) (tupH P) = x := by
    intro x hx
    simp only [sf, dif_pos hx]
    exact hx.choose_spec
  let sA : (Fin (r + 1 + r) → Fin n → AF F ⊗[F] E) → HA (AF F) σ J := fun y =>
    (hsurj (s (projInf y)) (sf (projFin y))).choose
  have hsA : ∀ y, splitA σ J (sA y) = (s (projInf y), sf (projFin y)) := fun y => (hsurj _ _).choose_spec
  have horb : ∀ y, (∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) (tupH P) = y) →
      (∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) (tupH P) = projInf y) ∧
      (∃ k : HA (Af F) σ J, k • ratTup (F := F) (Af F) (tupH P) = projFin y) := by
    rintro y ⟨g0, hg0⟩
    refine ⟨⟨(splitA σ J g0).1, ?_⟩, ⟨(splitA σ J g0).2, ?_⟩⟩
    · rw [← hg0, (hproj g0 _).1, hrat.1]
    · rw [← hg0, (hproj g0 _).2, hrat.2]
  have hsec : ∀ y, (∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) (tupH P) = y) →
      sA y • ratTup (F := F) (AF F) (tupH P) = y := by
    intro y hy
    obtain ⟨hI, hF⟩ := horb y hy
    apply hinj
    · rw [(hproj (sA y) _).1, hsA y, hrat.1]
      exact hs _ hI
    · rw [(hproj (sA y) _).2, hsA y, hrat.2]
      exact hsf _ hF
  have hφ : Measurable (fun p : HA (Ainf F) σ J × HA (Af F) σ J =>
      f p.1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 p.2) :=
    (hf.comp measurable_fst).mul (hind.comp measurable_snd)
  have key : ∫⁻ g, f (splitA σ J g).1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J g).2 ∂MG.μG =
      ∫⁻ y, ∫⁻ h' : ↥(Hsub (AF F) σ J P), f (splitA σ J (sA y * (h' : HA (AF F) σ J))).1 *
        (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J (sA y * (h' : HA (AF F) σ J))).2 ∂MW.μH ∂νH :=
    hC.2 _ (hφ.comp hsplit) sA hsec
  have hL : ∫⁻ g, f (splitA σ J g).1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J g).2 ∂MG.μG =
      (∫⁻ g, f g ∂MG.μGinf) * MG.μGf (Kf σ J Λ) := by
    calc ∫⁻ g, f (splitA σ J g).1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J g).2 ∂MG.μG
        = ∫⁻ p, f p.1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 p.2 ∂(MG.μG.map (splitA σ J)) :=
          (lintegral_map hφ hsplit).symm
      _ = ∫⁻ p, f p.1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 p.2 ∂(MG.μGinf.prod MG.μGf) := by
          rw [hGsplit]
      _ = (∫⁻ g, f g ∂MG.μGinf) * ∫⁻ g, (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 g ∂MG.μGf :=
          lintegral_prod_mul hf.aemeasurable hind.aemeasurable
      _ = _ := by rw [lintegral_indicator_one hK]
  have hinner : ∀ y, (∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) (tupH P) = y) →
      ∫⁻ h' : ↥(Hsub (AF F) σ J P), f (splitA σ J (sA y * (h' : HA (AF F) σ J))).1 *
        (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J (sA y * (h' : HA (AF F) σ J))).2 ∂MW.μH =
      (∫⁻ h', f (s (projInf y) * (h' : HA (Ainf F) σ J)) ∂MW.μHinf) *
        (MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
          {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1
            (projFin y)) := by
    intro y hy
    obtain ⟨-, hF⟩ := horb y hy
    have hψ : Measurable (fun p : HA (Ainf F) σ J × HA (Af F) σ J =>
        f (s (projInf y) * p.1) * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * p.2)) :=
      ((hf.comp (hmulI _)).comp measurable_fst).mul ((hind.comp (hmulF _)).comp measurable_snd)
    have e : ∀ g : HA (AF F) σ J,
        f (splitA σ J (sA y * g)).1 * (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J (sA y * g)).2 =
        f (s (projInf y) * (splitA σ J g).1) *
          (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * (splitA σ J g).2) := by
      intro g
      rw [map_mul, hsA y]
      rfl
    calc ∫⁻ h' : ↥(Hsub (AF F) σ J P), f (splitA σ J (sA y * (h' : HA (AF F) σ J))).1 *
          (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J (sA y * (h' : HA (AF F) σ J))).2 ∂MW.μH
        = ∫⁻ h' : ↥(Hsub (AF F) σ J P), f (s (projInf y) * (splitA σ J (h' : HA (AF F) σ J)).1) *
          (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * (splitA σ J (h' : HA (AF F) σ J)).2) ∂MW.μH :=
          lintegral_congr fun h' => e _
      _ = ∫⁻ g, f (s (projInf y) * (splitA σ J g).1) *
          (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * (splitA σ J g).2) ∂(amb MW.μH) :=
          (lintegral_map (hψ.comp hsplit) measurable_subtype_coe).symm
      _ = ∫⁻ p, f (s (projInf y) * p.1) *
          (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * p.2) ∂((amb MW.μH).map (splitA σ J)) :=
          (lintegral_map hψ hsplit).symm
      _ = ∫⁻ p, f (s (projInf y) * p.1) *
          (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * p.2) ∂((amb MW.μHinf).prod (amb MW.μHf)) := by
          rw [hHsplit]
      _ = (∫⁻ g, f (s (projInf y) * g) ∂(amb MW.μHinf)) *
          ∫⁻ g, (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * g) ∂(amb MW.μHf) :=
          lintegral_prod_mul (hf.comp (hmulI _)).aemeasurable (hind.comp (hmulF _)).aemeasurable
      _ = (∫⁻ h', f (s (projInf y) * (h' : HA (Ainf F) σ J)) ∂MW.μHinf) *
          ∫⁻ h', (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (sf (projFin y) * (h' : HA (Af F) σ J)) ∂MW.μHf := by
          rw [amb, amb]
          congr 1
          · exact lintegral_map (hf.comp (hmulI _)) measurable_subtype_coe
          · exact lintegral_map (hind.comp (hmulF _)) measurable_subtype_coe
      _ = _ := by
          rw [SplitSk_finFactor Λ MW.μHf hHf hmulF hK _ _ (hsf _ hF)]
  have hae : ∀ᵐ y ∂νH, ∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) (tupH P) = y := ae_iff.2 hC.1
  rw [← hL, key]
  calc ∫⁻ y, ∫⁻ h' : ↥(Hsub (AF F) σ J P), f (splitA σ J (sA y * (h' : HA (AF F) σ J))).1 *
        (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (splitA σ J (sA y * (h' : HA (AF F) σ J))).2 ∂MW.μH ∂νH
      = ∫⁻ y, (∫⁻ h', f (s (projInf y) * (h' : HA (Ainf F) σ J)) ∂MW.μHinf) *
        (MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
          {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1
            (projFin y)) ∂νH :=
        lintegral_congr_ae (hae.mono fun y hy => hinner y hy)
    _ = ∫⁻ y, MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        ((∫⁻ h', f (s (projInf y) * (h' : HA (Ainf F) σ J)) ∂MW.μHinf) *
          {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1
            (projFin y)) ∂νH :=
        lintegral_congr fun y => by ring
    _ = MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        ∫⁻ y, (∫⁻ h', f (s (projInf y) * (h' : HA (Ainf F) σ J)) ∂MW.μHinf) *
          {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1
            (projFin y) ∂νH :=
        lintegral_const_mul' _ _ hc
    _ = _ := by rw [hdec (fun z => ∫⁻ h', f (s z * (h' : HA (Ainf F) σ J)) ∂MW.μHinf)]
end Formalism.L2.SG.Pf.NcS.SplitSk
