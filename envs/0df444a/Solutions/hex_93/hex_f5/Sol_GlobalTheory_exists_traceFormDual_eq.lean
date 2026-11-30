-- Prove2me | solution 1 for GlobalTheory.exists_traceFormDual_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:35:10.773056+00:00
-- url     : https://prove2.me/submissions/1ecc38fc-f1e4-424f-b7f9-cf597489f0ce

import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Theorems.hex_90.hex_90.Thm_GlobalTheory_traceFormBilin_nondegenerate
import Theorems.hex_dd.hex_ad.Thm_GlobalTheory_exists_rat_basis_of_isLattice
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing
open scoped nonZeroDivisors
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {G : Matrix (Fin r) (Fin r) E} {Λ Λ₁ Λ₂ : Submodule (𝓞 E) (Fin r → E)}
namespace GlobalTheory
theorem _root_.solution {ξ : E} (hξ : ξ ≠ 0) (hG : G.det ≠ 0)
    (hΛ : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ) (φ : Λ →+ ℤ) :
    ∃ x ∈ traceFormDual ξ G Λ, ∀ y : Λ, (φ y : ℚ) = EFf ξ G x y := by
  obtain ⟨n, b, hb⟩ := exists_rat_basis_of_isLattice hΛ
  have hbm : ∀ i, b i ∈ Λ := fun i => by
    have : b i ∈ Λ.restrictScalars ℤ := hb ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  let f : Module.Dual ℚ (Fin r → E) := b.constr ℚ fun i => (φ ⟨b i, hbm i⟩ : ℚ)
  have hf : ∀ y : Λ, (φ y : ℚ) = f y := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Submodule.span ℤ (Set.range b) := hb ▸ hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy'
    have : (⟨∑ i, c i • b i, hy⟩ : Λ) = ∑ i, c i • (⟨b i, hbm i⟩ : Λ) := by
      ext1; simp
    rw [this, map_sum, Submodule.coe_sum, map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Submodule.coe_smul_of_tower, map_zsmul, Module.Basis.constr_basis,
      smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
  let x := ((traceFormBilin ξ G).toDual (traceFormBilin_nondegenerate hξ hG)).symm f
  have hx : ∀ y, EFf ξ G x y = f y := fun y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (B := traceFormBilin ξ G) f y
  exact ⟨x, fun y hy => ⟨φ ⟨y, hy⟩, by rw [hx, hf]⟩, fun y => by rw [hx, hf]⟩
end GlobalTheory
