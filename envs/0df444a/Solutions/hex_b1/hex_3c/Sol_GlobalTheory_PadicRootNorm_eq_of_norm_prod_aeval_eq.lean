-- Prove2me | solution 1 for GlobalTheory.PadicRootNorm.eq_of_norm_prod_aeval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:30.478931+00:00
-- url     : https://prove2.me/submissions/ff85270f-cdb4-4d2a-891e-b6be73bdda20

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
import Theorems.hex_9b.hex_49.Thm_GlobalTheory_PadicRootNorm_card_filter_eq
import Theorems.hex_91.hex_60.Thm_GlobalTheory_PadicRootNorm_eq_of_card_filter
import Theorems.hex_a2.hex_39.Thm_GlobalTheory_PadicRootNorm_norm_eq_rat
import Theorems.hex_6c.hex_a7.Thm_GlobalTheory_PadicRootNorm_norm_eq_all
import Theorems.hex_af.hex_83.Thm_GlobalTheory_PadicRootNorm_card_aroots
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PadicRootNorm
open Polynomial Filter Topology
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PadicRootNorm
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P Q : Polynomial ℚ_[l]), P.Monic → Q.Monic →
    P.natDegree = Q.natDegree →
    (∀ F : Polynomial ℤ, ‖((P.aroots (PadicAlgCl l)).map (fun a => Polynomial.aeval a F)).prod‖ =
      ‖((Q.aroots (PadicAlgCl l)).map (fun a => Polynomial.aeval a F)).prod‖) → P = Q := by
  intro l _ P Q hP hQ hdeg h
  classical
  have hcard : Multiset.card (P.aroots (PadicAlgCl l)) = Multiset.card (Q.aroots (PadicAlgCl l)) := by
    rw [card_aroots, card_aroots, hdeg]
  have hall := norm_eq_all _ _ (norm_eq_rat _ _ hcard h)
  exact eq_of_card_filter _ P Q rfl hP hQ fun a => card_filter_eq _ _ hall _
end GlobalTheory.PadicRootNorm
