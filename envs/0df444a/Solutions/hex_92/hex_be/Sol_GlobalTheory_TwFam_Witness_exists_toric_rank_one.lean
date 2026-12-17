-- Prove2me | solution 1 for GlobalTheory.TwFam.Witness.exists_toric_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:13:59.008958+00:00
-- url     : https://prove2.me/submissions/58e92307-d764-457d-805e-639e2662236e

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Theorems.hex_30.hex_fa.Thm_GlobalTheory_TwFam_Witness_exists_of_unif
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_f5.hex_e5.Thm_GlobalTheory_SplitMultiplicative_exists_unif_rank_one
import Theorems.hex_9c.hex_2e.Thm_GlobalTheory_TateUnif_exists_unif_rank_one
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwFam
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.TwFam.Witness
namespace GlobalTheory.TwFam.Witness
theorem _root_.solution : ∃ (A : PolAV (Sp (FractionRing (PowerSeries ℚ)))) (G : Over (Sp (PowerSeries ℚ))) (_ : GrpObj G)
    (_ : IsCommMonObj G) (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ))) (U : Unif (maximalIdeal _) D A G),
    Module.finrank ℤ D.toPre.X = 1 ∧ ∃ f : ∀ β, SecT D.toPre (𝟙 _) (1 : ℕ) 0 β, HasAdicSum (maximalIdeal _) (w := id) f f ∧
      TFE (AddMonoidHom.id _) (AddMonoidHom.id _) f ∧ ¬ Van (maximalIdeal _) (f 0) 0 ∧
      ∀ e : ℕ, ∃ τ : SecE U.toUnifPre (𝟙 (thickObj _ (maximalIdeal _) e G)) (1 : ℕ) 0, ExpandsIn U.toUnifPre τ (w := id) f := by
  obtain ⟨A, G, _, _, D, U, -, -, hr, -⟩ := GlobalTheory.TateUnif.exists_unif_rank_one
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_of_unif U (𝟙 _) (AddMonoidHom.id _) (AddMonoidHom.id _)
  exact ⟨A, G, _, _, D, U, hr, f, h₁, h₂, h₃, fun e => h₄ e _⟩
end GlobalTheory.TwFam.Witness
