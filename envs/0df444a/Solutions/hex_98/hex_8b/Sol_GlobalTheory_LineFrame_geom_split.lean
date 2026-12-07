-- Prove2me | solution 1 for GlobalTheory.LineFrame.geom_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:51:14.672834+00:00
-- url     : https://prove2.me/submissions/b1a204c5-3bd2-455c-8e6c-5ef300022858

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_42.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameDetNeZeroStatement
import Definitions.hex_d9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineParabolicUnipotentBlocksStatement
import Definitions.hex_67.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminantStatement
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusActionStatement
import Definitions.hex_ad.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedLocalPlaceExtension
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_6c.hex_0c.Thm_GlobalTheory_LFun_SplitChart_exists_splitPrime_eq
import Theorems.hex_ca.hex_79.Thm_GlobalTheory_LFun_SplitChart_isSplit_of_algHom
import Theorems.hex_7b.hex_5a.Thm_GlobalTheory_LineFrame_locIdele_eq_idl
import Theorems.hex_8d.hex_67.Thm_GlobalTheory_LineFrame_twAbs_locIdele
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_39.hex_48.Thm_GlobalTheory_SplitEmbed_exists_algHom_of_splitsFully
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a5.hex_7d.Thm_GlobalTheory_T_adapted_frame_det_ne_zero
import Theorems.hex_4b.hex_72.Thm_GlobalTheory_T_adapted_frame_local_determinant
import Theorems.hex_98.hex_63.Thm_GlobalTheory_T_adapted_frame_local_torus_action
import Theorems.hex_21.hex_19.Thm_GlobalTheory_T_line_parabolic_unipotent_blocks
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
namespace GlobalTheory.LineFrame
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ (h : 2 ≤ a + a') (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
    ∃ (t : E →ₐ[F] Fv F v) (c' : GL (Fin (a + a')) (Fv F v)),
      (∀ n ∈ unipRad (Fv F v) (linePlace h), ∃ u ∈ unip σ G.W H', u ∈ UAt σ G.W (evFin F v) ∧
        (mat u).map (piW t) = ((c' * n * c'⁻¹ : GL (Fin (a + a')) (Fv F v)) : Matrix (Fin (a + a')) (Fin (a + a')) (Fv F v))) ∧
      ∀ x : (w.adicCompletion E)ˣ, ∃ y : (Fv F v)ˣ,
        ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) =
          (chrW X.α t y : ℂ) * (absPow (Fv F v) ((a' : ℂ) / 2) y : ℂ) ∧
        ((GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) =
          (chrW X.β t y : ℂ) * (absPow (Fv F v) ((a : ℂ) / 2) y : ℂ) ∧
        ∀ m : UA σ G.W.J, IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m → m ∈ UAt σ G.W (evFin F v) →
          (mat m).map (piW t) = ((c' * leviEmb (Fv F v) (linePlace h) (firstBlockScalar (Fv F v) (a + a') y) * c'⁻¹ :
            GL (Fin (a + a')) (Fv F v)) : Matrix (Fin (a + a')) (Fin (a + a')) (Fv F v)) := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT h d₁ W₁ H' i₀ i₁ hA v hv w hw
  have hB := hT.base
  obtain ⟨τ⟩ := GlobalTheory.SplitEmbed.exists_algHom_of_splitsFully F E σ hB.cm v hv.2
  obtain ⟨t, rfl⟩ := GlobalTheory.LFun.SplitChart.exists_splitPrime_eq hB.cm (GlobalTheory.LFun.SplitChart.isSplit_of_algHom hB.cm τ) hw
  obtain ⟨hP, hJ⟩ := GlobalTheory.T.adapted_frame_det_ne_zero F E σ B _ _ _ _ i₀ i₁ G.W W₁ H' hB hT.geo.hW hA
  refine ⟨t, GlobalTheory.LineFrame.frameGL t H' hA.rank, fun n hn => ?_,
    fun x => ⟨GlobalTheory.LineFrame.locY t x, ?_, ?_, fun m hm _ => ?_⟩⟩
  · obtain ⟨Xm, Ym, hXY⟩ := GlobalTheory.T.line_parabolic_unipotent_blocks (Fv F v) _ _ hA.rank h n hn
    exact GlobalTheory.T.adapted_frame_local_determinant F E σ B _ _ _ _ i₀ i₁ G.W W₁ H' hB hT.geo.hW hA hP hJ v t n Xm Ym hXY
  · rw [GlobalTheory.LineFrame.twAbs_locIdele hB.cm]; push_cast; rfl
  · rw [GlobalTheory.LineFrame.twAbs_locIdele hB.cm]; push_cast; rfl
  · rw [GlobalTheory.LineFrame.locIdele_eq_idl hB.cm t x] at hm
    exact GlobalTheory.T.adapted_frame_local_torus_action F E σ B _ _ i₀ i₁ G.W W₁ H' hB.cm hA hP v t h _ m hm
end GlobalTheory.LineFrame
