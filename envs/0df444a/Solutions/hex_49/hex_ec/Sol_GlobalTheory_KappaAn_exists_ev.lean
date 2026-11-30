-- Prove2me | solution 1 for GlobalTheory.KappaAn.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:58.943293+00:00
-- url     : https://prove2.me/submissions/4363421f-adcb-46e6-bd5d-09279bb5cbf0

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalTrivialisationIffNormalisedArc
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_72.hex_49.Thm_P2M_GlobalTheory_valAt__eq_valAt_cd16e0b92c48
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.KappaAn
namespace GlobalTheory.KappaAn
theorem _root_.solution {Y : Scheme.{0}} (j : Sp ℂ ⟶ Y) :
    ∃ e : (Y.presheaf.stalk (j (IsLocalRing.closedPoint ℂ)))ˣ →* ℂ, ∀ (X : Scheme.{0}) (r : Y ⟶ X) (U : X.Opens),
      r (j (IsLocalRing.closedPoint ℂ)) ∈ U → ∀ a : Γ(X, U)ˣ,
        e (gm r (j (IsLocalRing.closedPoint ℂ)) U a) = valAt' (j ≫ r) U a.val := by
  refine ⟨(Scheme.stalkClosedPointTo j).hom.toMonoidHom.comp (Units.coeHom _), fun X r U h a => ?_⟩
  have h' : ⊤ ≤ j ⁻¹ᵁ (r ⁻¹ᵁ U) := (top_le_preimage_iff_mem j _).2 h
  rw [← GlobalTheory.valAt'_comp, valAt'_eq_valAt j h']
  change (Scheme.stalkClosedPointTo j).hom (gm r _ U a).val = _
  rw [gm_val r _ U h]
  have := Scheme.germ_stalkClosedPointTo j (r ⁻¹ᵁ U) h
  exact congrArg (fun q => q.hom ((r.app U).hom a.val)) this
end GlobalTheory.KappaAn
