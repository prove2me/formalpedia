-- Prove2me | solution 1 for GlobalTheory.CompModel.exists_comp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:25.872411+00:00
-- url     : https://prove2.me/submissions/5caef3f6-317e-465a-824e-7ba5f0fda615

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_ad.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousOnHolomorphicFramedFamily
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsHolomorphicFamily
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponent
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IdemMulMemCusp
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_CompModel_exists_open_same_model
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_73.hex_46.Thm_GlobalTheory_SmoothPointFamily_exists_holomorphic_family
import Theorems.hex_26.hex_8f.Thm_GlobalTheory_SupGeneric_frBor_of_frMap
import Theorems.hex_a2.hex_67.Thm_GlobalTheory_SupGeneric_isFractionRing_chart
import Theorems.hex_bf.hex_af.Thm_GlobalTheory_exists_algIndep_tuple_near
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_51.hex_9f.Thm_GlobalTheory_generic_points_dense
import Theorems.hex_9b.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem solution (U : Formalism.L2.PjFree.Unf Xo c σ r) (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (h : GenFrEx Xo c) (k : U.Comp) : ∃ Z, CarriesGeneric U h k Z := by
  classical
  obtain ⟨hL, -, -, hA⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨x₁, hx₁⟩ := (GlobalTheory.frames_isConnected E r (U.X k)).nonempty
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  obtain ⟨C, ψ₀, z₀, t₀, hz₀, hb₀⟩ := hA h (CAt σ) (U.un k ⟨x₁, hx₁⟩)
  obtain ⟨-, hmul, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  have huniq := fun φ : C.R →ₐ[c.F] CAt σ =>
    (GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c C.R (CAt σ) φ C.y).1
  haveI := C.sm
  haveI := GlobalTheory.SupGeneric.isFractionRing_chart C
  let φ₀ : C.R →+* ℂ := ψ₀.toRingHom
  have hφ₀ : φ₀.comp (algebraMap c.F C.R) = σ := RingHom.ext fun a => ψ₀.commutes a
  obtain ⟨m, s, B, ψ, S, ε, hB, hε, hψ, hd, hnear⟩ :=
    GlobalTheory.SmoothPointFamily.exists_holomorphic_family c.F C.R σ φ₀ hφ₀
  let ψ' : (Fin m → ℂ) → (C.R →ₐ[c.F] CAt σ) := fun b =>
    if hb : b ∈ B then
      { (show C.R →+* CAt σ from ψ b) with commutes' := fun a => RingHom.congr_fun (hψ b hb).1 a }
    else ψ₀
  have hψ' : ∀ b ∈ B, ∀ a, Formalism.L2.PjFree.toC (ψ' b a) = ψ b a := by
    intro b hb a
    simp only [ψ', dif_pos hb]
    rfl
  choose z hz using fun b => hL.bc _ _ (ψ' b) C.y
  obtain ⟨h1, h2⟩ := hnear φ₀ hφ₀ (fun a _ => by simpa using hε)
  have e₀ : ψ' (fun i => φ₀ (s i)) = ψ₀ := AlgHom.ext fun a => by
    have := hψ' _ h1 a
    rw [h2] at this
    exact this
  have hz₀' : z₀ = z fun i => φ₀ (s i) := huniq ψ₀ _ _ hz₀ (e₀ ▸ hz _)
  obtain ⟨B₁, hB₁, hb₁, hloc⟩ := exists_open_same_model U hσ hU C.y ψ' z hB
    (fun a => (hd a).congr fun b hb => hψ' b hb a) (fun b _ => hz b) h1 (hz₀' ▸ hinv _ _ _ hb₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hB₁ _ hb₁
  obtain ⟨P, hP, hPε⟩ := GlobalTheory.generic_points_dense GlobalTheory.exists_algIndep_tuple_near c.F C.R (Om C.Z) σ φ₀ hφ₀
    (S ∪ Finset.univ.image s) (min ε δ) (lt_min hε hδ)
  let ρ : C.R →+* ℂ := P.comp (algebraMap C.R (Om C.Z))
  have hρ : ρ.comp (algebraMap c.F C.R) = σ := RingHom.ext fun a => RingHom.congr_fun hP a
  obtain ⟨h3, h4⟩ := hnear ρ hρ fun a ha =>
    (hPε a (Finset.mem_union_left _ ha)).trans_le (min_le_left _ _)
  have h5 : (fun i => ρ (s i)) ∈ B₁ := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm]
    exact (hPε (s i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans_le
      (min_le_right _ _))
  obtain ⟨x, t, ht⟩ := hloc _ h5
  have e₁ : ψ' (fun i => ρ (s i)) = (algOf P hP).comp C.R.val := AlgHom.ext fun a => by
    have := hψ' _ h3 a
    rw [h4] at this
    exact this
  obtain ⟨w, hw⟩ := hL.bc _ _ (algOf P hP) (genFr h C.Z)
  obtain ⟨w', hw'⟩ := hL.bc _ _ (algOf P hP) C.yg
  have e₂ : w' = z fun i => ρ (s i) := huniq _ _ _ (PullbackSections.frMap_trans _ _ C.gen hw') (e₁ ▸ hz _)
  have hbw := GlobalTheory.SupGeneric.frBor_of_frMap _ C.bor hw hw'
  rw [e₂] at hbw
  exact ⟨C.Z, algOf P hP, w, x, _, hw, hmul _ _ _ _ _ ht (hinv _ _ _ hbw)⟩
