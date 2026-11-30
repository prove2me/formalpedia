-- Prove2me | solution 1 for PositivityTheory.Xgn.GermHodgeLattice.exists_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:16.331915+00:00
-- url     : https://prove2.me/submissions/c0e6daba-b51b-4ca0-b619-8dc1bc0d9f0f

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cb.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GermHodgeLatticeExists
import Theorems.hex_84.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_exists_open_mem_regAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermHodgeLattice
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
variable (t : SAB H X0)
variable [StarRing (𝓞 E)] {t} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X0} {d : ℕ} {M : LieModel t.G ξ (Fin d → Ω)}
namespace PositivityTheory.Xgn.GermHodgeLattice
theorem _root_.solution {ξ : Sp Ω ⟶ X0} (p : Cpt ξ) (s : Set (X0.presheaf.stalk p.1)) (hs : s.Finite) :
    ∃ U : X0.Opens, p.1 ∈ U ∧ ∀ q : Cpt ξ, q.1 ∈ U → ∀ r ∈ s, genMap ξ p r ∈ regAt ξ q := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤, trivial, fun _ _ _ h => h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨U, hU, h⟩ := ih
    obtain ⟨V, hV, h'⟩ := exists_open_mem_regAt ξ p _ ⟨a, rfl⟩
    refine ⟨U ⊓ V, ⟨hU, hV⟩, fun q hq r hr => ?_⟩
    rcases hr with rfl | hr
    exacts [h' q hq.2, h q hq.1 r hr]
end PositivityTheory.Xgn.GermHodgeLattice
