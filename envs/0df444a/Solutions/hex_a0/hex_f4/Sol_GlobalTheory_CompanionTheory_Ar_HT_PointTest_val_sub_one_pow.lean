-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.PointTest.val_sub_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:29:20.894081+00:00
-- url     : https://prove2.me/submissions/cc0df4ad-56fd-4182-b2cd-8fa3a516e622

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_47.hex_95.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NonemptyLinearEquivOfPiFinPowFinite
import Definitions.hex_89.hex_ab.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesHodgeTate_f90cb4c2f3d1a659
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.HT.PointTest
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {v : Valuation C NNReal} {p : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HT.PointTest
theorem _root_.solution [hp : Fact p.Prime] {ζ : C} (hζ : IsPrimitiveRoot ζ p) : v (ζ - 1) ^ (p - 1) = v (p : C) := by
  have h1 : v ζ ≤ 1 := by
    have := congrArg v hζ.pow_eq_one
    rw [map_pow, map_one] at this
    exact ((pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).1 this).le
  let z : v.integer := ⟨ζ, h1⟩
  have hz : IsPrimitiveRoot z p := IsPrimitiveRoot.of_map_of_injective (f := v.integer.subtype) hζ Subtype.val_injective
  have key : ∀ k ∈ Finset.range (p - 1), v (1 - ζ ^ (k + 1)) = v (ζ - 1) := by
    intro k hk
    have hk' : k + 1 < p := by have := Finset.mem_range.1 hk; omega
    have hc : (k + 1).Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt k.succ_pos hk')).symm
    have ha := hz.associated_sub_one_pow_sub_one_of_coprime hc
    rw [Valuation.map_sub_swap]
    exact le_antisymm ((Valuation.integer.integers v).le_of_dvd ha.dvd)
      ((Valuation.integer.integers v).le_of_dvd ha.symm.dvd)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  rw [Nat.add_sub_cancel] at key
  have := congrArg v hζ.prod_one_sub_pow_eq_order
  rw [map_prod, Finset.prod_congr rfl key, Finset.prod_const, Finset.card_range] at this
  simpa using this
end GlobalTheory.CompanionTheory.Ar.HT.PointTest
