-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Glue.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:43.374575+00:00
-- url     : https://prove2.me/submissions/aaa0c552-b262-4a2a-89f5-d3f60b328ae3

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_39.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquiv
import Definitions.hex_f9.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquiv
import Definitions.hex_aa.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetClosedOpenSequence
import Theorems.hex_a4.hex_e3.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_twKer_le
import Theorems.hex_d8.hex_6b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_isOpen_ker_comp
import Theorems.hex_08.hex_f9.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_exists_avg
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_good_nhds
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f1.hex_37.Thm_GlobalTheory_SmGL_Placing_twKer_le
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Glue
open GlobalTheory.CompanionTheory.TwistedAverage GlobalTheory.CompanionTheory.PRep.JacExact
variable {G Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup Z] [Module ℂ Z]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Glue
theorem _root_.solution (H : Subgroup G) (σ : Representation ℂ H Z) (U : Subgroup G) (hUn : U.Normal) (θ : U →* ℂˣ)
    (hθ : IsOpen (θ.ker : Set U))
    (hdir : ∀ L₁ L₂ : Subgroup G, L₁ ≤ U → L₂ ≤ U → IsCompact (L₁ : Set G) → IsCompact (L₂ : Set G) →
      ∃ L : Subgroup G, L ≤ U ∧ IsCompact (L : Set G) ∧ L₁ ≤ L ∧ L₂ ≤ L)
    (S : Set G) (hS : IsClosed S) (hHS : ∀ h ∈ H, ∀ x ∈ S, h * x ∈ S) (hSU : ∀ x ∈ S, ∀ u ∈ U, x * u ∈ S)
    (f : cIndSpace H σ) (hf : ∀ p ∈ S, AvgVanish H σ U θ f p) :
    ∃ g : cIndSpace H σ, f - g ∈ twKer (cInd H σ) U θ ∧ ∀ x ∈ S, g.1.1.1 x = 0 := by
  obtain ⟨Ω₀, hΩ₀, hsupp⟩ := f.2
  have hΩ : IsCompact (Ω₀ ∩ S) := hΩ₀.inter_right hS
  have hG : Good H σ U θ f (Ω₀ ∩ S) := by
    refine hΩ.induction_on (p := Good H σ U θ f) ?_ ?_ ?_ ?_
    · refine ⟨⊥, bot_le, ?_, fun _ _ _ _ _ _ _ x hx => hx.elim⟩
      rw [Subgroup.coe_bot]
      exact isCompact_singleton
    · rintro A B hAB ⟨L, hL, hLc, h⟩
      exact ⟨L, hL, hLc, fun L' hL' c hl g a b x hx => h L' hL' c hl g a b x (hAB hx)⟩
    · rintro A B ⟨L₁, h₁, c₁, a₁⟩ ⟨L₂, h₂, c₂, a₂⟩
      obtain ⟨L, hL, hLc, l₁, l₂⟩ := hdir L₁ L₂ h₁ h₂ c₁ c₂
      refine ⟨L, hL, hLc, fun L' hL' c hl g a b x hx => ?_⟩
      rcases hx with hx | hx
      · exact a₁ L' hL' c (l₁.trans hl) g a b x hx
      · exact a₂ L' hL' c (l₂.trans hl) g a b x hx
    · intro x hx
      obtain ⟨t, ht, hg⟩ := good_nhds H σ U hUn θ hθ f x (hf x hx.2)
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, hg⟩
  obtain ⟨L, hL, hLc, hgood⟩ := hG
  obtain ⟨g, h1, h2, h3⟩ := exists_avg H σ hLc (θ.comp (Subgroup.inclusion hL)) (isOpen_ker_comp θ hθ hL) f
  refine ⟨g, twKer_le _ θ hL h1, fun x hx => ?_⟩
  by_contra hne
  obtain ⟨l, hl, hfl⟩ := h2 x hne
  obtain ⟨h, hh, ω, hω, e⟩ := hsupp (x * l) hfl
  have hωS : ω ∈ S := by
    have : ω = h⁻¹ * (x * l) := by rw [e]; group
    rw [this]
    exact hHS _ (inv_mem hh) _ (hSU x hx l (hL hl))
  have hz : g.1.1.1 ω = 0 := hgood L hL hLc le_rfl g h1 h3 ω ⟨hω, hωS⟩
  have hxl : g.1.1.1 (x * l) = 0 := by
    have e4 : g.1.1.1 (((⟨h, hh⟩ : H) : G) * ω) = σ ⟨h, hh⟩ (g.1.1.1 ω) := g.1.1.2 ⟨h, hh⟩ ω
    rw [e]
    rw [show g.1.1.1 (h * ω) = _ from e4, hz, map_zero]
  have e5 : g.1.1.1 (x * l) = (cInd H σ ((⟨l, hl⟩ : L) : G) g).1.1.1 x := rfl
  rw [e5, h3 ⟨l, hl⟩] at hxl
  have e7 : ((θ.comp (Subgroup.inclusion hL) ⟨l, hl⟩ : ℂˣ) : ℂ) • g.1.1.1 x = 0 := hxl
  exact hne ((smul_eq_zero.1 e7).resolve_left (Units.ne_zero _))
end GlobalTheory.CompanionTheory.BZPhiPG.Glue
