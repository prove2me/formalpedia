-- Prove2me | solution 1 for GlobalTheory.Inhab.exists_unif_nontrivial_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:30.725117+00:00
-- url     : https://prove2.me/submissions/8091ac4f-84c6-4be6-a17b-90e4839c0745

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifTorsionIsoNontrivial
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_3b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnifNontrivialTorus
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ed.hex_68.Thm_GlobalTheory_Inhab_exists_pelUnif_torsionIso_nontrivial
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_partI_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.Inhab
namespace GlobalTheory.Inhab
theorem _root_.solution : (∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (t : SAB H (Sp (PowerSeries ℂ))) (P : PELUnif (Ideal.span {PowerSeries.X}) t), P.TorsionIso ∧ Nontrivial P.D.toPre.X) ∧ ∃ (D : Out.DegData (PowerSeries ℂ) (Ideal.span {PowerSeries.X})) (A : Out.PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℂ))))) (G : Over (Spec (CommRingCat.of (PowerSeries ℂ)))) (_ : GrpObj G) (_ : IsCommMonObj G), IsSemiAbelian G ∧ Nontrivial D.toPre.X ∧ Nonempty (Out.Unif (Ideal.span {PowerSeries.X}) D A G) := by
  have h := exists_pelUnif_torsionIso_nontrivial GlobalTheory.partI_closed
  refine ⟨h, ?_⟩
  obtain ⟨E, _, _, _, H, t, P, -, hn⟩ := h
  exact ⟨P.D, P.A, t.G, inferInstance, inferInstance, t.semi, hn, ⟨P.U⟩⟩
end GlobalTheory.Inhab
