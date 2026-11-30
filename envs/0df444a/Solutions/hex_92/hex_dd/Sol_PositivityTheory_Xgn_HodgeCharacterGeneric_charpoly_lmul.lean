-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeCharacterGeneric.charpoly_lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:32:58.931063+00:00
-- url     : https://prove2.me/submissions/f475d142-9de8-461d-ba87-d8975966f50a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e5.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeCharacterGeneric
import Theorems.hex_fd.hex_3d.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_charpoly_eq
import Theorems.hex_76.hex_2a.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_reg_ne
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeCharacterGeneric
open Polynomial GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic TensorProduct
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [CharZero K]
variable {V : Type} [AddCommGroup V] [Module K V]
namespace PositivityTheory.Xgn.HodgeCharacterGeneric
theorem _root_.solution [Fintype (E →+* K)] (h : Nat.card (E →+* K) = Module.finrank ℚ E) (a : 𝓞 E) :
    (Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom K) =
      ∏ s : E →+* K, (X - Polynomial.C (s (a : E))) := by
  classical
  have hfr : Module.finrank K (K ⊗[ℤ] 𝓞 E) = Module.finrank ℚ E := by
    rw [Module.finrank_baseChange, RingOfIntegers.rank]
  obtain ⟨hc, hs⟩ := charpoly_eq h (regAct K E)
  have hpos : ∀ s : E →+* K, 1 ≤ Module.finrank K (HT.eigSp (regAct K E) s) := fun s =>
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_, eigProj_mem _ s 1⟩, fun h0 => reg_ne s (congrArg Subtype.val h0)⟩
  have hone : ∀ s, Module.finrank K (HT.eigSp (regAct K E) s) = 1 := by
    by_contra hn
    push_neg at hn
    obtain ⟨t, ht⟩ := hn
    have hlt : ∑ _s : E →+* K, 1 < ∑ s, Module.finrank K (HT.eigSp (regAct K E) s) :=
      Finset.sum_lt_sum (fun s _ => hpos s)
        ⟨t, Finset.mem_univ _, lt_of_le_of_ne (hpos t) (Ne.symm ht)⟩
    rw [hs, hfr, ← h, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    simp [Nat.card_eq_fintype_card] at hlt
  have hbc : regAct K E a = (Algebra.lmul ℤ (𝓞 E) a).baseChange K := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    ext c y
    simp [regAct]
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← hbc, hc a]
  simp [hone]
end PositivityTheory.Xgn.HodgeCharacterGeneric
