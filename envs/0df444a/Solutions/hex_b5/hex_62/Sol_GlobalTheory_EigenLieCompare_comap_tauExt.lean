-- Prove2me | solution 1 for GlobalTheory.EigenLieCompare.comap_tauExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:47:36.198383+00:00
-- url     : https://prove2.me/submissions/40f31020-21b9-4abc-aac6-f99406012df7

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_2a.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ConjugatePlaceEigen
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CotangentBidualToTangentFunctionInjective
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyPadicIntRingHomOfIsAdicComplete
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Theorems.hex_1f.hex_3b.Thm_GlobalTheory_EigenLieCompare_tauExt_toPadic
import Theorems.hex_81.hex_83.Thm_GlobalTheory_EigenLieCompare_exists_eq_plId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open GlobalTheory GlobalTheory.EigenLieCompare
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.HodgeTateCompare
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.EigenLieCompare
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[p] O]
    {w : HeightOneSpectrum (𝓞 E)} (hw : IsOver p w) (τ : 𝓞 E →+* O)
    (hτ : ∀ a, a ∈ w.asIdeal ↔ τ a ∈ IsLocalRing.maximalIdeal O) :
    (IsLocalRing.maximalIdeal O).comap (tauExt (p := p) τ) = plId p w := by
  obtain ⟨u, -, h1, h2⟩ := exists_eq_plId ((IsLocalRing.maximalIdeal O).comap (tauExt (p := p) τ))
    (by rw [Ideal.mem_comap, map_natCast, ← map_natCast τ]; exact (hτ _).1 hw)
  rw [h2]
  congr 1
  ext a
  rw [h1, Ideal.mem_comap, Ideal.mem_comap, tauExt_toPadic, hτ]
end GlobalTheory.EigenLieCompare
