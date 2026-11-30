-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Mk_stalk_normal__ea777197d4d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:54.682254+00:00
-- url     : https://prove2.me/submissions/a6b19f80-67b8-4443-a688-627f224759b8

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_6a.hex_ed.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MkChart
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_be.hex_65.Thm_GlobalTheory_T_exists_stalk_fraction_of_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
namespace PositivityTheory.HtPt.Mk
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hξ : IsCptGen ξ)
    (hN : Flat.NormalCpt ξ) (q : Cpt ξ) : ∃ (_ : IsDomain (X.presheaf.stalk q.1)),
      IsIntegrallyClosed (X.presheaf.stalk q.1) ∧ ∃ κ : FractionRing (X.presheaf.stalk q.1) ≃+* Ω,
        κ.toRingHom.comp (algebraMap _ _) = genMap ξ q := by
  have hd : IsDomain (X.presheaf.stalk q.1) := (hξ.inj q).isDomain _
  letI : Algebra (X.presheaf.stalk q.1) Ω := (genMap ξ q).toAlgebra
  have : FaithfulSMul (X.presheaf.stalk q.1) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (hξ.inj q)
  have hf : IsFractionRing (X.presheaf.stalk q.1) Ω := by
    refine IsFractionRing.of_field _ _ fun a => ?_
    obtain ⟨b, c, hc, e⟩ := GlobalTheory.T.exists_stalk_fraction_of_generic ξ hξ q a
    exact ⟨b, c, (eq_div_iff hc).2 e⟩
  refine ⟨hd, ?_, (FractionRing.algEquiv _ Ω).toRingEquiv, RingHom.ext (FractionRing.algEquiv _ Ω).commutes⟩
  rw [isIntegrallyClosed_iff Ω]
  intro a ha
  exact hN q a (IsIntegral.map_of_comp_eq (genMap ξ q).rangeRestrict (RingHom.id Ω) (RingHom.ext fun _ => rfl) ha)
end PositivityTheory.HtPt.Mk
