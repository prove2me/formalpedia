-- Prove2me | solution 1 for GlobalTheory.Mum.exists_intFam_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:54.887016+00:00
-- url     : https://prove2.me/submissions/7a0787bf-8ad0-43a2-aec2-a5efda975443

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_5f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultiplicationPullbackIntegralFamilyOdd
import Theorems.hex_64.hex_06.Thm_GlobalTheory_Mum_MulInt_psi_even
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_Mum_MulInt_exists_mulFam
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws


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
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (m : ℕ), Odd m → ∀ F₁ : IntFam (maximalIdeal R) D.toPre 1, ∃ G : IntFam (maximalIdeal R) D.toPre (m ^ 2), MulFam m F₁ G :=
  fun _ _ _ _ _ D _ hm F₁ =>
    MulInt.exists_mulFam D.toPre GlobalTheory.allSixLaws.1.globalFns D.tau_bimult D.psi_even hm.pos.ne' F₁
end GlobalTheory.Mum
