-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.multi_of_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:36.758909+00:00
-- url     : https://prove2.me/submissions/c44cf4d0-777c-455b-a88b-33e34c0078dc

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {d : ℕ} {s : MRing (fun _ : Unit => I)} (h : s.IsHomogeneous d) :
    IsMultiHomog s (fun _ => d) := by
  intro m hm k
  have h1 : d = m.degree := h.degree_eq_sum_deg_support hm
  show ∑ i, m ⟨k, i⟩ = d
  rw [h1, Finsupp.degree_eq_sum, Fintype.sum_sigma]
  cases k
  exact (Fintype.sum_unique (fun x : Unit => ∑ y, m ⟨x, y⟩)).symm
end PositivityTheory.UnitarySelfGeneration.AlgOv
