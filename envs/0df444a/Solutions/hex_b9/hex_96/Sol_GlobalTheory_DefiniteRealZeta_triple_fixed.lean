-- Prove2me | solution 1 for GlobalTheory.DefiniteRealZeta.triple_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:11:42.003854+00:00
-- url     : https://prove2.me/submissions/6e4fc04e-3ceb-4fb6-a46e-dbac79f27ecc

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodSecond
import Theorems.hex_dc.hex_77.Thm_GlobalTheory_DefiniteRealZeta_exists_eigen
import Theorems.hex_f7.hex_4b.Thm_GlobalTheory_DefiniteRealZeta_exists_fixed
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b0.hex_03.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_CompletedLBoundedInStrips_even
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_97.hex_aa.Thm_GlobalTheory_Published_SvN_exists_eigen
import Theorems.hex_b3.hex_ad.Thm_GlobalTheory_RealLift_Main_hasExp_div
import Theorems.hex_a1.hex_69.Thm_GlobalTheory_RealLift_Main_i_actslaws
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_RealLift_Main_i_derex
import Theorems.hex_e0.hex_e4.Thm_GlobalTheory_RealLift_Main_i_fockex
import Theorems.hex_f7.hex_40.Thm_GlobalTheory_RealLift_Main_i_frameex
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_RealLift_Main_i_liefirst
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_RealLift_Main_i_liescalar
import Theorems.hex_fd.hex_14.Thm_GlobalTheory_RealLift_Main_i_liesecond
import Theorems.hex_aa.hex_6a.Thm_GlobalTheory_RealLift_Main_i_parity
import Theorems.hex_a3.hex_1f.Thm_GlobalTheory_RealLift_Main_i_polrange
import Theorems.hex_8b.hex_aa.Thm_GlobalTheory_RealLift_Main_i_vacline
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_RealLift_Main_incM_map_piInf
import Theorems.hex_8d.hex_9a.Thm_GlobalTheory_RealLift_Main_onePlace
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.DefiniteRealZeta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.RealLift GlobalTheory.RealLift.Main Formalism.BasicNotions.TH GlobalTheory.FockAlg Classical
namespace GlobalTheory.DefiniteRealZeta
theorem _root_.solution (hP : GlobalTheory.FunPr.Hypotheses₂) {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E}
    {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} (h : IsTriple B G X om om') :
    (∃ f ∈ G.M.Pol B.ψ B.emb, f ≠ 0 ∧ ∀ k ∈ KInf σ G.V B.emb, Acts (evI F) (om (k, 1)) f f) ∧
    ∃ f ∈ G.M'.Pol B.ψ B.emb, f ≠ 0 ∧ ∀ k ∈ KInf σ G.V' B.emb, Acts (evI F) (om' (k, 1)) f f := by
  obtain ⟨hb, hg, hc, hw, hw'⟩ := h
  have hpa : G.p + G.q < a - G.p := by have := hg.eBig; omega
  have hqa : G.p + G.q < a' - G.q := by have := hg.aBig; omega
  have hsum : a + a' - (G.p + G.q) + (G.p + G.q) = a + a' := by omega
  have hnum : ∀ w, Num (a - G.p) G.p G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) (B.mα w - B.mβ w) := fun w =>
    ⟨by omega, rfl, hpa, hqa, by rw [hsum]; exact hg.even, i_parity F E σ B a a' G X om om' ⟨hb, hg, hc, hw, hw'⟩ w,
      by rw [hsum]; exact hg.kappa w⟩
  choose N p p' hp hp' hirr hsc using fun w => onePlace _ _ _ _ _ _ _ (hnum w)
  choose A hA hAθ using fun w => i_frameex _ _ _ _ _ (hg.hV.sig w) (hg.hV.cartan w)
  choose A' hA' hAθ' using fun w => i_frameex _ _ _ _ _ (hg.hV'.sig w) (hg.hV'.cartan w)
  choose C hC hCθ using fun w => i_frameex _ _ _ _ _ (hg.hW.sig w) (hg.hW.cartan w)
  have hA1 : ∀ w, IsFrame ((1 : ℂ) • (incM F G.V.J).map (piInf (B.emb w))) (A w) := fun w => by
    rw [incM_map_piInf, one_smul]; exact hA w
  have hA1' : ∀ w, IsFrame ((1 : ℂ) • (incM F G.V'.J).map (piInf (B.emb w))) (A' w) := fun w => by
    rw [incM_map_piInf, one_smul]; exact hA' w
  have hC1 : ∀ w, IsFrame (Complex.I • (incM F G.W.J).map (piInf (B.emb w))) (C w) := fun w => by
    rw [incM_map_piInf]; exact hC w
  have fr : Framed B.emb (incM F G.V.J) (incM F G.W.J) 1 Complex.I A C := ⟨one_mul _, hA1, hC1⟩
  have fr' : Framed B.emb (incM F G.V'.J) (incM F G.W.J) 1 Complex.I A' C := ⟨one_mul _, hA1', hC1⟩
  have hvl := i_vacline i_derex
  have hfe := i_fockex i_derex
  have hsec := i_liesecond hP i_derex hfe hvl (i_liescalar hP i_derex hvl)
  have hfst := i_liefirst hsec
  obtain ⟨Φ, hΦ⟩ := hfe F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C hb.cm hb.std fr
  obtain ⟨Φ', hΦ'⟩ := hfe F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co 1 Complex.I A' C hb.cm hb.std fr'
  have hr := i_polrange i_actslaws i_derex hvl F E σ _ _ _ _ _ _ G.V G.W G.M B.ψ B.emb A C Φ hb.cm hb.std fr hAθ hCθ hΦ
  have hr' := i_polrange i_actslaws i_derex hvl F E σ _ _ _ _ _ _ G.V' G.W G.M' B.ψ B.emb A' C Φ' hb.cm hb.std fr' hAθ' hCθ hΦ'
  have hwp : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V.J) (incM F G.W.J) G.M.co X.β (X.β / X.α) om := hw
  have hwp' : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V'.J) (incM F G.W.J) G.M'.co X.α (X.α / X.β) om' := hw'
  obtain ⟨d, hd, hB1⟩ := hwp.2.1
  obtain ⟨d', hd', hB1'⟩ := hwp'.2.1
  have hW1 := hfst F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co d 1 Complex.I A C Φ _ _ _ hb.cm hb.std fr hΦ hd hB1
    (hasExp_div B.emb hc.expβ hc.expα)
  have hW1' := hfst F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co d' 1 Complex.I A' C Φ' _ _ _ hb.cm hb.std fr' hΦ' hd' hB1'
    (hasExp_div B.emb hc.expα hc.expβ)
  have hadm := fun g => (hwp.isUSplitting).adm g
  have hadm' := fun g => (hwp'.isUSplitting).adm g
  have hx : ∀ w, (((((B.mα w - B.mβ w : ℤ) : ℚ) / 2 : ℚ) : ℂ) + (((B.mβ w - B.mα w : ℤ) : ℂ) / 2)) = 0 := fun w => by
    push_cast; ring
  have hx' : ∀ w, ((-(((B.mα w - B.mβ w : ℤ) : ℚ) / 2) : ℚ) : ℂ) + (((B.mα w - B.mβ w : ℤ) : ℂ) / 2) = 0 := fun w => by
    push_cast; ring
  exact ⟨exists_fixed B G.M om Φ hΦ.1 _ (fun w => exists_eigen (hp w) (hirr w)) _ hx hr hb.cm A hA1 hAθ hW1 hadm,
    exists_fixed B G.M' om' Φ' hΦ'.1 _ (fun w => exists_eigen (hp' w) (hirr w)) _ hx' hr' hb.cm A' hA1' hAθ' hW1' hadm'⟩
end GlobalTheory.DefiniteRealZeta
