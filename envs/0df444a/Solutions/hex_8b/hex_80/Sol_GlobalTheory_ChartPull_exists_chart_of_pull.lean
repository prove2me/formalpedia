-- Prove2me | solution 1 for GlobalTheory.ChartPull.exists_chart_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:47:25.606535+00:00
-- url     : https://prove2.me/submissions/2df21454-e86e-44fc-b826-ff2904588244

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_5a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainNbhdNormalStatement
import Definitions.hex_e9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsPullPreserveBasicOpensStatement
import Definitions.hex_22.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpensStatement
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfTwistedMap
import Theorems.hex_8b.hex_82.Thm_GlobalTheory_ChartPull_exists_secOn_pull
import Theorems.hex_54.hex_f8.Thm_GlobalTheory_AbLocusPull_exists_secOn_pull
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_6e.hex_bc.Thm_GlobalTheory_T_exists_affine_domain_nbhd_normal
import Theorems.hex_ea.hex_b6.Thm_GlobalTheory_T_twisted_map_sends_chart_opens
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.ChartPull
namespace GlobalTheory.ChartPull
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l' : Level H)
    (Xo : Moduli D l) (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (Z : GMod Xo c) (Z' : GMod Xo' c')
    (σ : 𝓞 E ≃+* 𝓞 E) (π : Z'.X ⟶ Z.X) (mu : TwMap σ Z'.t Z.t π), σ H.w0 = H.w0 →
    ∀ (M : GlobalTheory.Reg.MChart Z) (x : Z'.X), π x ∈ M.U → ∃ M' : GlobalTheory.Reg.MChart Z', x ∈ M'.U := by
  intro E _ _ _ H D l l' Xo Xo' c c' Z Z' σ π mu hσ M x hx
  haveI := c'.fin
  haveI : NumberField c'.F := {}
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver Z'.proj
  have : IsLocallyNoetherian Z'.X := LocallyOfFiniteType.isLocallyNoetherian Z'.s
  obtain ⟨U', hle, hxU, hU', hdom⟩ := GlobalTheory.T.exists_affine_domain_nbhd_normal Z'.X Z'.normal (π ⁻¹ᵁ M.U) x hx
  obtain ⟨θ', hθ', hne'⟩ := exists_secOn_pull mu M.U M.θ M.θ_mem M.θ_ne U' hle
  obtain ⟨v₀, ρ, hlie⟩ := GlobalTheory.T.twisted_map_sends_chart_opens E H D l l' Xo Xo' c c' _ _ _ _ Z Z' σ π mu hσ M U' hU' hle
  exact ⟨⟨U', hU', hdom, θ', hθ', hne', M.n, v₀, ρ, hlie⟩, hxU⟩
end GlobalTheory.ChartPull
