-- Prove2me | solution 1 for HeightCancellation.G.exists_adapt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:20.805961+00:00
-- url     : https://prove2.me/submissions/c586d404-049a-4e17-a710-7ce0be4b0090

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_colFrame_mul
import Theorems.hex_a9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_colFrame_one
import Theorems.hex_2a.hex_97.Thm_HeightCancellation_G_colFrame_inj
import Theorems.hex_16.hex_cb.Thm_HeightCancellation_G_exists_colFrame
import Theorems.hex_53.hex_4b.Thm_HeightCancellation_G_exists_upper
import Theorems.hex_c0.hex_5f.Thm_HeightCancellation_G_val_of_reg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {z : Spec (CommRingCat.of ℂ) ⟶ X}
  {r : ℕ} {V : Type} [AddCommGroup V] [Module Ω V]
theorem solution {L : Lat ξ V} (hξ : IsCptGen ξ) (hz : genPt ξ ⤳ centre z) {c b₀ : Fin r → V}
    (hc : L.IsFrameAt c ⟨centre z, hz⟩) (hb : L.IsFlagVBOn Set.univ b₀) {Q : Matrix (Fin r) (Fin r) Ω}
    (hQ : b₀ = colFrame c Q) : ∃ (U : Matrix (Fin r) (Fin r) Ω) (h : Matrix (Fin r) (Fin r) ℂ),
      U.BlockTriangular id ∧ U.det ≠ 0 ∧ h.det ≠ 0 ∧ ∀ p q, ValAt ξ z ((Q * U) p q) (h p q) := by
  obtain ⟨W, hW, b, hflag, hb'⟩ := hb ⟨centre z, hz⟩ trivial
  have hfr := hb' ⟨centre z, hz⟩ trivial hW
  obtain ⟨U, hU, eU⟩ := exists_upper hflag
  obtain ⟨A, rA, eA⟩ := exists_colFrame (regAt ξ ⟨centre z, hz⟩) (c := c) (b := b) fun k => by
    rw [← hc.2, hfr.2]; exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨A', rA', eA'⟩ := exists_colFrame (regAt ξ ⟨centre z, hz⟩) (c := b) (b := c) fun k => by
    rw [← hfr.2, hc.2]; exact Submodule.subset_span ⟨k, rfl⟩
  have e1 : A' * A = 1 := colFrame_inj hfr.1 (by rw [colFrame_mul, ← eA', ← eA, colFrame_one])
  have e2 : A = Q * U := colFrame_inj hc.1 (by rw [colFrame_mul, ← hQ, ← eU, ← eA])
  obtain ⟨h, hd, hv⟩ := val_of_reg hξ hz rA rA' e1
  refine ⟨U, h, hU, fun h0 => ?_, hd, e2 ▸ hv⟩
  have := (Matrix.isUnit_det_of_left_inverse e1).ne_zero
  rw [e2, Matrix.det_mul, h0, mul_zero] at this
  exact this rfl
