-- Prove2me | solution 1 for PositivityTheory.Xgn.GermHodgeLattice.fst_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:48:48.008636+00:00
-- url     : https://prove2.me/submissions/a0ea87b8-a859-43a7-824e-44ab318828aa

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
import Theorems.hex_90.hex_d4.Thm_PositivityTheory_Xgn_GermHodgeLattice_mem_stdLat
import Theorems.hex_28.hex_d1.Thm_PositivityTheory_Xgn_GermHodgeLattice_mem_span_cols
import Theorems.hex_38.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_transH_apply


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
variable {R Ω : Type} [CommRing R] [Field Ω] {d : ℕ}
namespace PositivityTheory.Xgn.GermHodgeLattice
theorem _root_.solution (A : Subring Ω) (φ ψ : Germ.Pt Ω 1 d) (lam : Germ.PS Ω 2 d) (e : Fin d → Ω) :
    (∃ y ∈ stdLat A (transH φ ψ lam), y.1 = e) ↔
      e ∈ Submodule.span A (Set.range fun l => (lin φ 1).mulVec (Pi.single l 1)) := by
  rw [mem_span_cols]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_stdLat _ _ _).1 hy
    exact ⟨z.1, fun i => (hz i).1, by rw [transH_apply]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (mem_stdLat _ _ _).2 ⟨(u, 0), fun i => ⟨hu i, A.zero_mem⟩, rfl⟩, by rw [transH_apply]⟩
end PositivityTheory.Xgn.GermHodgeLattice
