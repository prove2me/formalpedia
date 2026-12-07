-- Prove2me | solution 1 for GlobalTheory.T.lieEigenLattice_le_span_cmHom_images
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:24:58.481373+00:00
-- url     : https://prove2.me/submissions/2d794b2d-4691-4e74-8be8-1b3bcbc295ab

import Mathlib
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenLatticeLeSpanCmHomImages
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_ec.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenLatticeLeSpanCmHomImagesStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_FlatCM_HomLat_LieSpan_eigLat_le_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0), ∀ (FP : GlobalTheory.CM.GenFib (X.A true).pol) (FB : GlobalTheory.CM.GenFib X.B.pol)
        (MP : Fin p → ((Fin FP.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))),
        (∀ a, FP.IsDiffOf FB (GlobalTheory.FlatCM.phiP X a) (MP a)) →
        ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = ρ → ∀ τE : E →+* K, (∀ x : 𝓞 E, τE x = ((τ x : 𝓞 K) : K)) →
          FB.eigLat X.B.t.act τ ≤ Submodule.span (𝓞 K)
            {w | ∃ c ∈ GlobalTheory.FlatCM.HomLat.lat X, ∃ e ∈ FP.eigLat (X.A true).t.act τ, w = ∑ a, τE (c a) • MP a e} := by
  first | exact @GlobalTheory.FlatCM.HomLat.LieSpan.eigLat_le_span | exact GlobalTheory.FlatCM.HomLat.LieSpan.eigLat_le_span | (intros; apply GlobalTheory.FlatCM.HomLat.LieSpan.eigLat_le_span <;> assumption)
end _root_.GlobalTheory.T
