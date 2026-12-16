-- Prove2me | solution 1 for GlobalTheory.Mum.IntFam.exists_toric_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:10:53.631653+00:00
-- url     : https://prove2.me/submissions/001aea9a-8569-457b-ad1d-4d3a1567a06e

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Theorems.hex_6b.hex_49.Thm_GlobalTheory_Mum_IntFam_exists_lead_of_unif
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_f5.hex_e5.Thm_GlobalTheory_SplitMultiplicative_exists_unif_rank_one
import Theorems.hex_9c.hex_2e.Thm_GlobalTheory_TateUnif_exists_unif_rank_one
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
attribute [instance] Trait.grp Trait.comm
namespace GlobalTheory.Mum
namespace IntFam
theorem _root_.solution : ∃ (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)))
    (F : IntFam (maximalIdeal (PowerSeries ℚ)) D.toPre 1), Module.finrank ℤ D.toPre.X = 1 ∧ F.Lead 0 (F.f 0) ∧
      ¬ VanMod (maximalIdeal (PowerSeries ℚ)) (F.f 0) 0 := by
  obtain ⟨A, G, _, _, D, U, -, -, hr, -⟩ := GlobalTheory.TateUnif.exists_unif_rank_one
  obtain ⟨F, h⟩ := IntFam.exists_lead_of_unif U
  exact ⟨D, F, hr, h⟩
end IntFam
end GlobalTheory.Mum
