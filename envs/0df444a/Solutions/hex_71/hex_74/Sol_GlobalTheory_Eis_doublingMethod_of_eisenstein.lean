-- Prove2me | solution 1 for GlobalTheory.Eis.doublingMethod_of_eisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:22.075656+00:00
-- url     : https://prove2.me/submissions/7534c55a-ea4f-4d60-ac35-8fbf6b52f6bb

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_56.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeightDoublingEmbeddingLePowMulHeightsStatement
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegrableBoundDoublingIntegrandQuotientStatement
import Definitions.hex_74.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingBasicIdentityUnfoldingStatement
import Definitions.hex_4b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelEisensteinSphericalModerateGrowthRealPointStatement
import Definitions.hex_8d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelEisensteinContinuationAndPoles
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_Eis_zetaContinues_of_eisRegularAt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_52.hex_ca.Thm_GlobalTheory_Eis_IsEisFamily_analyticOnNhd_flat
import Theorems.hex_9b.hex_59.Thm_GlobalTheory_Eis_flat_mem
import Theorems.hex_da.hex_26.Thm_GlobalTheory_Grow_rapidDec_of_cuspForm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d9.hex_3d.Thm_GlobalTheory_T_doubling_basicIdentity_unfolding
import Theorems.hex_3b.hex_11.Thm_GlobalTheory_T_siegelEisenstein_spherical_moderateGrowth_real_point
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Filter Topology Set Metric GlobalTheory.Eis
open GlobalTheory GlobalTheory.Eis
namespace GlobalTheory.Eis
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → (∀ (D : D7) (V : HSp D), 0 < V.rank → ∀ a : GL (Fin V.rank) (AE D), IsMaj V a → HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a) → ∀ (μ : (AE D)ˣ →* Circle) (b : ℕ), IsHeckeChar D μ → ResEta D μ b → ∀ (s₁ : ℂ) (φ : GA D (dblSp V) → ℂ), φ ∈ degPS V a μ s₁ → (GlobalTheory.Eis.EisContinues V (flat V a φ s₁) ∧ ∀ s₀, ∃ k, GlobalTheory.Eis.EisRegularAt V (flat V a φ s₁) s₀ k) ∧ (V.rank < b → GlobalTheory.Eis.EisPoleLE V (flat V a φ s₁) (((b : ℂ) - V.rank) / 2) 1)) → GlobalTheory.Published.DoublingMethod := by
  intro hC hE D V hV a ha hI μ b hμ hb s₁ φ hφ
  have hS : GlobalTheory.Published.SiegelEisensteinContinuation := fun D V hV a ha hI μ b hμ hb s₁ φ hφ =>
    (hE D V hV a ha hI μ b hμ hb s₁ φ hφ).1
  obtain ⟨h1, h2⟩ := hE D V hV a ha hI μ b hμ hb s₁ φ hφ
  refine ⟨h1, h2, fun θ hθ _ A _ m hm f₁ h₁ f₂ h₂ => ?_⟩
  have r₁ := GlobalTheory.Grow.rapidDec_of_cuspForm hC hθ (GlobalTheory.Cusp.mem_cuspForms.1 h₁).1.1 (GlobalTheory.Cusp.mem_cuspForms.1 h₁).1.2
  have r₂ := GlobalTheory.Grow.rapidDec_of_cuspForm hC hθ (GlobalTheory.Cusp.mem_cuspForms.1 h₂).1.1 (GlobalTheory.Cusp.mem_cuspForms.1 h₂).1.2
  have hB : ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → BasicIdentity V μ m (flat V a φ s₁ s) f₁ f₂ := fun s hs =>
    GlobalTheory.T.doubling_basicIdentity_unfolding D V a ha μ hμ s hs _ (flat_mem hI hφ s) (GlobalTheory.T.siegelEisenstein_spherical_moderateGrowth_real_point hS D V hV a ha hI s.re hs) m hm f₁ f₂ r₁ r₂
      (GlobalTheory.Cusp.mem_cuspForms.1 h₁).1.2
  exact ⟨hB, zetaContinues_of_eisRegularAt hμ hm h1.1 h1.1.1.analyticOnNhd_flat h1.2 r₁ r₂
    ⟨h1.1.1, fun s hs => (hB s hs).1⟩⟩
end GlobalTheory.Eis
