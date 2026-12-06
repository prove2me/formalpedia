-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_levelLaws_at_lift_6c38869d389b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:08:35.475034+00:00
-- url     : https://prove2.me/submissions/d1dc3dd1-ae76-4fb9-9b2a-636edd1027f6

import Mathlib
import Definitions.hex_98.hex_f4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AbsAZero
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NonemptyFrPtComplex
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Theorems.hex_a3.hex_a5.Thm_GlobalTheory_Member_Inhab_iotaOK_at_lift
import Theorems.hex_28.hex_df.Thm_GlobalTheory_Member_exists_ctx
import Theorems.hex_04.hex_79.Thm_GlobalTheory_Member_exists_pkgLaws
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_11.hex_62.Thm_GlobalTheory_RecDict_exists_isLevelK
import Theorems.hex_bf.hex_63.Thm_GlobalTheory_closing_of_abelianSchemeLaws
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_exists_coeff_containing
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_08.hex_06.Thm_GlobalTheory_nonempty_frPt_complex
import Theorems.hex_7d.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_norm_embedding_hostFormConstant_eq_2865dd6f0421
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.Member Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem exists_levelLaws (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (hH : H.d = D.host.d) (Dw : Datum H)
    (V : HSp D) (hV : V.SigOK) (hr : V.rank = D.R.r)
    (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)) (hι : IotaOK Dw V ι) (hpq : 1 ≤ Dw.p + Dw.q)
    (l : Level H) (hA : l.A = 1) (Xo : Moduli Dw l) (c : Coeff l) :
    ∃ (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
      (dict : ∀ σ : c.F →+* ℂ, GA D V → Σ k, Frame ((U σ).X k).Ψ D.R.r), LevelLaws U V dict := by
  obtain ⟨Kf, hK, -⟩ := GlobalTheory.RecDict.exists_isLevelK D V l.M
  have hgood : ∀ σ, GoodEmb c σ → ∃ (U : Unf Xo c σ D.R.r) (dict : GA D V → Σ k, Frame (U.X k).Ψ D.R.r)
      (mu : GA D V → ℂ) (x₀ : _) (ι' : _) (χ : _), PkgLaws V hr ι' Kf χ U dict mu x₀ := fun σ hσ => by
    obtain ⟨⟨C, hC, -⟩, -⟩ := GlobalTheory.Member.exists_ctx D H Dw l Xo c σ V D.R.r hr ι hι hpq hA hσ
    obtain ⟨un, dict, mu, -, -, h2⟩ := GlobalTheory.Member.exists_pkgLaws D _ _ l Xo c σ _ _ C hC Kf hK 1
      ⟨continuous_const, fun _ => rfl⟩ (fun _ => rfl)
    exact ⟨C.unf un, dict, mu, C.x₀, C.ι, _, h2⟩
  have hall : ∀ σ : c.F →+* ℂ, ∃ (U : Unf Xo c σ D.R.r) (dict : GA D V → Σ k, Frame (U.X k).Ψ D.R.r),
      GoodEmb c σ → ∃ (mu : GA D V → ℂ) (x₀ : _) (ι' : _) (χ : _), PkgLaws V hr ι' Kf χ U dict mu x₀ := fun σ => by
    by_cases hσ : GoodEmb c σ
    · obtain ⟨U, dict, h⟩ := hgood σ hσ
      exact ⟨U, dict, fun _ => h⟩
    · obtain ⟨U, dict, -⟩ := hgood c.F.val.toRingHom rfl
      obtain ⟨y⟩ := GlobalTheory.nonempty_frPt_complex GlobalTheory.closing_of_abelianSchemeLaws GlobalTheory.firstFiveLaws.2.1.secTwist
        _ _ Dw _ Xo c hpq σ
      exact ⟨{ Comp := Unit, X := fun _ => U.X (dict 1).1, un := fun _ _ => y }, fun _ => ⟨(), fun _ => 0⟩,
        fun h => absurd h hσ⟩
  choose U dict h using hall
  refine ⟨U, dict, hH, hA, hV, fun σ hσ => ?_, fun σ hσ a n _ k γ _ => ?_, fun σ hσ => ?_, fun σ hσ k τ => ?_⟩
  · obtain ⟨_, _, _, _, h⟩ := h σ hσ
    exact h.unf
  · obtain ⟨_, _, _, _, h⟩ := h σ hσ
    exact h.chi1 _ _ _
  · obtain ⟨_, _, _, _, h⟩ := h σ hσ
    obtain ⟨_, _, _, _, _, th, h1, h2, -⟩ := h.dictLaws
    exact ⟨Kf, th, hr, hK, h1, h2, h.muUnit.2.2.2⟩
  · obtain ⟨_, _, _, _, h⟩ := h σ hσ
    rw [(h.modelW k).2, map_neg, norm_neg]
    exact norm_embedding_hostFormConstant_eq D τ
end GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.Member Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) (l : Level (hostOfRecord D)) (hA : l.A = 1) :
    3 ≤ D.R.r ∧ ∃ (Xo : Moduli (datumW D j hj) l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
      (dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r),
      LevelLaws U (D.sp.W j) dict := by
  have hm := D.R.m_add_three_le_k
  have hpq : 1 ≤ (datumW D j hj).p + (datumW D j hj).q := by
    show 1 ≤ (D.R.sigW j).1 + (D.R.sigW j).2
    simp only [Ranks.sigW]
    omega
  obtain ⟨Xo⟩ := GlobalTheory.Moduli.moduli_scheme_exists D.host.E (hostOfRecord D) (datumW D j hj) l hpq
  obtain ⟨c, -⟩ := GlobalTheory.exists_coeff_containing D.host.E (hostOfRecord D) l ∅ (by simp)
  refine ⟨by unfold Ranks.r; omega, Xo, c, exists_levelLaws D _ rfl _ _ (D.sp.W_sig j) (D.sp.W_rank j hj.1 hj.2) _
    (GlobalTheory.Member.Inhab.iotaOK_at_lift D j hj) hpq l hA Xo c⟩
