-- Prove2me | solution 1 for PositivityTheory.Xgn.GermHodgeLattice.inr_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:48:54.573895+00:00
-- url     : https://prove2.me/submissions/75325679-552f-405d-be56-7708ccfbdec2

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
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermHodgeLattice
variable {R Ω : Type} [CommRing R] [Field Ω] {d : ℕ}
namespace PositivityTheory.Xgn.GermHodgeLattice
theorem _root_.solution (A : Subring Ω) (φ ψ : Germ.Pt Ω 1 d) (lam : Germ.PS Ω 2 d) (h1 : lin φ 1 * lin ψ 1 = 1)
    (h2 : lin ψ 1 * lin φ 1 = 1) (w : Fin d → Ω) :
    (0, w) ∈ stdLat A (transH φ ψ lam) ↔
      ∀ e ∈ Submodule.span A (Set.range fun l => (lin φ 1).mulVec (Pi.single l 1)), w ⬝ᵥ e ∈ A := by
  rw [mem_stdLat]
  constructor
  · rintro ⟨y, hy, e⟩ v hv
    obtain ⟨u, hu, rfl⟩ := (mem_span_cols _ _ _).1 hv
    rw [transH_apply] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have h0 : y.1 = 0 := by
      have := congrArg (lin ψ 1).mulVec e1
      simpa [Matrix.mulVec_mulVec, h2] using this.symm
    simp only [h0, Matrix.mulVec_zero, add_zero] at e2
    rw [e2, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    exact A.sum_mem fun i _ => A.mul_mem (hy i).2 (hu i)
  · intro h
    refine ⟨(0, (lin φ 1).transpose.mulVec w), fun i => ⟨A.zero_mem, ?_⟩, ?_⟩
    · convert h _ (Submodule.subset_span ⟨i, rfl⟩) using 1
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_single, _root_.mul_one]
    · rw [transH_apply]
      simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h1]
end PositivityTheory.Xgn.GermHodgeLattice
