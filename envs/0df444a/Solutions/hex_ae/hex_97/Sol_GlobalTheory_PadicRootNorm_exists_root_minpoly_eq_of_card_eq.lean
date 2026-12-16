-- Prove2me | solution 1 for GlobalTheory.PadicRootNorm.exists_root_minpoly_eq_of_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:59:32.731388+00:00
-- url     : https://prove2.me/submissions/f8a04560-6577-4ea1-aa72-668ad20d9609

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open Classical
namespace GlobalTheory.PadicRootNorm
theorem _root_.solution (P Q : ℚ_[l][X]) (hQ : Q ≠ 0)
    (hc : ∀ a : PadicAlgCl l, ((P.aroots (PadicAlgCl l)).filter fun b => aeval b (minpoly ℚ_[l] a) = 0).card =
      ((Q.aroots (PadicAlgCl l)).filter fun b => aeval b (minpoly ℚ_[l] a) = 0).card)
    (a : PadicAlgCl l) (ha : a ∈ P.aroots (PadicAlgCl l)) :
    ∃ b ∈ Q.aroots (PadicAlgCl l), minpoly ℚ_[l] a = minpoly ℚ_[l] b := by
  have hint : IsIntegral ℚ_[l] a := Algebra.IsIntegral.isIntegral a
  have h1 : 0 < ((P.aroots (PadicAlgCl l)).filter fun b => aeval b (minpoly ℚ_[l] a) = 0).card :=
    Multiset.card_pos_iff_exists_mem.2 ⟨a, Multiset.mem_filter.2 ⟨ha, minpoly.aeval _ _⟩⟩
  rw [hc a] at h1
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 h1
  obtain ⟨hbQ, hbM⟩ := Multiset.mem_filter.1 hb
  exact ⟨b, hbQ, minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hbM (minpoly.monic hint)⟩
end GlobalTheory.PadicRootNorm
