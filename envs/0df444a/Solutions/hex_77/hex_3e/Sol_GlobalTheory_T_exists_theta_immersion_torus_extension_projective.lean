-- Prove2me | solution 1 for GlobalTheory.T.exists_theta_immersion_torus_extension_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:43:16.356197+00:00
-- url     : https://prove2.me/submissions/068fcf25-9b3f-4cd1-a4e7-fd49a4d68af9

import Mathlib
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjective
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_53.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaImmersionTorusExtensionProjectiveStatement
import Theorems.hex_58.hex_16.Thm_GlobalTheory_Mum_ThetaImm_exists_immersion
import Theorems.hex_33.hex_58.Thm_GlobalTheory_ZH_GradedCharts_exists_immersion
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (Y : Ext D.toPre), ∃ (S : Finset D.toPre.X) (k₁ : ℕ), ∀ k ≥ k₁, ∃ (N : ℕ) (α : Fin (N + 1) → D.toPre.X) (b : ∀ i, D.toPre.SecB k (α i)) (τ : Fin (N + 1) → SecK D.toPre.P.L Y.q.left k) (hτ : ⨆ i, nonzeroLocus (τ i) = ⊤), (∀ i, α i ∈ S ∧ IsTermOf Y (b i) (τ i)) ∧ IsImmersion (GlobalTheory.ProjSpace.toProj Y.H.hom τ hτ) := by
  first | exact @GlobalTheory.Mum.ThetaImm.exists_immersion | exact GlobalTheory.Mum.ThetaImm.exists_immersion | (intros; apply GlobalTheory.Mum.ThetaImm.exists_immersion <;> assumption)
end _root_.GlobalTheory.T
