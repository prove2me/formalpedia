-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtLink.cp_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:05:44.802346+00:00
-- url     : https://prove2.me/submissions/0a863acb-0fe5-4e21-a25b-02e853c55195

import Mathlib
import Definitions.hex_c5.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsHTAtIff
import Definitions.hex_a1.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualBC
import Definitions.hex_50.hex_18.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPar
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Definitions.hex_98.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHoldsStatement
import Definitions.hex_df.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartIntegralStatement
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_94.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowValIntCast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open PositivityTheory.HtPt.Htat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open GlobalTheory.CompanionTheory.Ar.HTTie
namespace GlobalTheory.CompanionTheory.HtLink
theorem _root_.solution {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] (hinj : Function.Injective (algebraMap A Ω))
    (p : ℕ) (κ : A) (h : IsCp p (algebraMap A Ω κ)) :
    if p = 2 then κ = 4 else ∃ ζ : A, IsPrimitiveRoot ζ p ∧ κ = ζ - 1 := by
  unfold IsCp at h
  split_ifs at h ⊢
  · exact hinj (by rw [h, map_ofNat])
  · obtain ⟨ζ, h1, h2⟩ := h
    refine ⟨κ + 1, IsPrimitiveRoot.of_map_of_injective (f := algebraMap A Ω) ?_ hinj, by ring⟩
    rwa [map_add, map_one, h2, sub_add_cancel]
end GlobalTheory.CompanionTheory.HtLink
