-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.inter_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:55:29.776317+00:00
-- url     : https://prove2.me/submissions/286be007-7801-4fb2-ae1f-55252ee6b077

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_fc.hex_3f.Thm_Formalism_L2_AlgTh_RepresentativeBijection_sqrt_pow_inv
import Theorems.hex_e9.hex_37.Thm_Formalism_L2_AlgTh_RepresentativeBijection_reps_prod
import Theorems.hex_3c.hex_2d.Thm_Formalism_L2_AlgTh_RepresentativeBijection_relIdx_prod
import Theorems.hex_d8.hex_d9.Thm_Formalism_L2_AlgTh_RepresentativeBijection_herm_prod
import Theorems.hex_3b.hex_14.Thm_Formalism_L2_AlgTh_RepresentativeBijection_opU_prod
import Theorems.hex_74.hex_ee.Thm_Formalism_L2_AlgTh_RepresentativeBijection_semiChar_prod
import Theorems.hex_9f.hex_5c.Thm_Formalism_L2_AlgTh_RepresentativeBijection_fixed_prod
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


section
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
namespace RepresentativeBijection
section Reps
variable {V : Type} [AddCommGroup V]
private theorem bijective_mk_of_isReps {Λ₁ Λ₂ : AddSubgroup V} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) :
    Function.Bijective (fun x : {x // x ∈ S} =>
      (QuotientAddGroup.mk (⟨x.1, hS.1 x.1 x.2⟩ : Λ₂) : Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂)) := by
  have h2 := hS.2.1
  have h3 := hS.2.2
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg] at hxy
    have h' := Λ₁.neg_mem hxy
    rw [neg_add, neg_neg, ← sub_eq_add_neg] at h'
    exact Subtype.ext (h2 x hx y hy h')
  · intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx, hzx⟩ := h3 z hz
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg]
    rwa [neg_add_eq_sub]
end Reps
private theorem exists_isReps_of_relIdx_ne_zero {V : Type} [AddCommGroup V] {A B : AddSubgroup V}
    (hAB : relIdx A B ≠ 0) : ∃ S : Finset V, IsReps A B S := by
  classical
  have hfin : Finite (B ⧸ A.addSubgroupOf B) := Nat.finite_of_card_ne_zero hAB
  have := Fintype.ofFinite (B ⧸ A.addSubgroupOf B)
  choose r hr using (QuotientAddGroup.mk_surjective :
    Function.Surjective (QuotientAddGroup.mk : B → B ⧸ A.addSubgroupOf B))
  refine ⟨Finset.univ.image fun q => ((r q : B) : V), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (r q).2
  · intro x hx y hy hxy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hy
    have hqq : q = q' := by
      rw [← hr q, ← hr q', QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
        AddSubgroup.coe_neg]
      have h' := A.neg_mem hxy
      rwa [neg_sub, sub_eq_neg_add] at h'
    rw [hqq]
  · intro y hy
    refine ⟨(r (QuotientAddGroup.mk ⟨y, hy⟩) : V), Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    have h' := hr (QuotientAddGroup.mk ⟨y, hy⟩)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg] at h'
    rwa [neg_add_eq_sub] at h'
private theorem mul_opU_add_eq_of_mem_fixedBy {V : Type} [AddCommGroup V] [Module ℂ V] {H : Sesq V}
    {A B : AddSubgroup V} {α : V → ℂ} {F : V → ℂ} (hH : IsHerm H) (hα : IsSemiChar H B α)
    (hF : F ∈ fixedBy H α A) {x a : V} (hx : x ∈ B) (ha : a ∈ A) (haB : a ∈ B) (z : V) :
    α (x + a) * opU H (x + a) F z = α x * opU H x F z := by
  have hF' : ∀ y ∈ A, ∀ w, α y * opU H y F w = F w := hF
  have h1 := hα.1
  have hxa := hα.2 x hx a haB
  have hax := hα.2 a haB x hx
  rw [add_comm a x] at hax
  have hx0 : α x ≠ 0 := by rcases h1 x hx with h | h <;> rw [h] <;> norm_num
  have ha0 : α a ≠ 0 := by rcases h1 a haB with h | h <;> rw [h] <;> norm_num
  have hE : altE H a x = -altE H x a := by
    simp only [altE]
    rw [hH x a, Complex.conj_im]
  have h4 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ))
      = Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H a x : ℝ) : ℂ)) := by
    have h3 : α x * α a * Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ))
        = α x * α a * Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H a x : ℝ) : ℂ)) := by
      rw [← hxa, hax]; ring
    exact mul_left_cancel₀ (mul_ne_zero hx0 ha0) h3
  have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ))
      * Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ)) = 1 := by
    conv_lhs => arg 2; rw [h4]
    rw [← Complex.exp_add, hE, Complex.ofReal_neg]
    convert Complex.exp_zero using 2
    ring
  have hFa := hF' a ha (z + x)
  simp only [opU] at hFa ⊢
  have hPQ : ((Real.pi : ℂ) * H (z + x) a + (Real.pi : ℂ) * H a a / 2)
      + (-(Real.pi : ℂ) * H z (x + a) - (Real.pi : ℂ) * H (x + a) (x + a) / 2)
      = (-(Real.pi : ℂ) * H z x - (Real.pi : ℂ) * H x x / 2)
        + (Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ) := by
    have hc : H x a - conj (H x a) = 2 * Complex.I * (((H x a).im : ℝ) : ℂ) := by
      rw [Complex.sub_conj]; push_cast; ring
    simp only [map_add, LinearMap.add_apply, altE]
    rw [hH x a]
    linear_combination ((Real.pi : ℂ) / 2) * hc
  have hinv : Complex.exp (-(Real.pi : ℂ) * H (z + x) a - (Real.pi : ℂ) * H a a / 2)
      * Complex.exp ((Real.pi : ℂ) * H (z + x) a + (Real.pi : ℂ) * H a a / 2) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  have key : Complex.exp ((Real.pi : ℂ) * H (z + x) a + (Real.pi : ℂ) * H a a / 2)
      * Complex.exp (-(Real.pi : ℂ) * H z (x + a) - (Real.pi : ℂ) * H (x + a) (x + a) / 2)
      = Complex.exp (-(Real.pi : ℂ) * H z x - (Real.pi : ℂ) * H x x / 2)
        * Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, hPQ]
  rw [← add_assoc]
  set E1 := Complex.exp (-(Real.pi : ℂ) * H (z + x) a - (Real.pi : ℂ) * H a a / 2)
  set E2 := Complex.exp ((Real.pi : ℂ) * H (z + x) a + (Real.pi : ℂ) * H a a / 2)
  set EQ := Complex.exp (-(Real.pi : ℂ) * H z (x + a) - (Real.pi : ℂ) * H (x + a) (x + a) / 2)
  set eR := Complex.exp (-(Real.pi : ℂ) * H z x - (Real.pi : ℂ) * H x x / 2)
  set eE := Complex.exp ((Real.pi : ℂ) * Complex.I * ((altE H x a : ℝ) : ℂ))
  linear_combination (F (z + x + a) * EQ) * hxa + (α x * eR) * hFa
    + (-(α x * α a * F (z + x + a) * eE * EQ)) * hinv + (α x * α a * F (z + x + a) * eE * E1) * key
    + (α x * α a * F (z + x + a) * eR * E1) * hexp
private theorem finsum_quotient_eq_sum_reps {V : Type} [AddCommGroup V] [Module ℂ V] {H : Sesq V}
    {A B : AddSubgroup V} {α : V → ℂ} {F : V → ℂ} (hH : IsHerm H) (hα : IsSemiChar H B α)
    (hF : F ∈ fixedBy H α A) {S : Finset V} (hS : IsReps A B S) (z : V) :
    (∑ᶠ c : B ⧸ A.addSubgroupOf B, α ((Quotient.out c : B) : V) * opU H ((Quotient.out c : B) : V) F z)
      = ∑ x ∈ S, α x * opU H x F z := by
  classical
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (bijective_mk_of_isReps hS)), finsum_eq_sum_of_fintype,
    ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  set q := (Equiv.ofBijective _ (bijective_mk_of_isReps hS)) x with hqdef
  have hq : (QuotientAddGroup.mk (Quotient.out q) : B ⧸ A.addSubgroupOf B)
      = QuotientAddGroup.mk (⟨x.1, hS.1 x.1 x.2⟩ : B) := QuotientAddGroup.out_eq' q
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg] at hq
  have hoB : ((Quotient.out q : B) : V) ∈ B := (Quotient.out q).2
  have haB : -((Quotient.out q : B) : V) + x.1 ∈ B := B.add_mem (B.neg_mem hoB) (hS.1 x.1 x.2)
  have hxo : (x.1 : V) = ((Quotient.out q : B) : V) + (-((Quotient.out q : B) : V) + x.1) := by abel
  rw [hxo]
  exact (mul_opU_add_eq_of_mem_fixedBy hH hα hF hoB hq haB z).symm
section Slices
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
end Slices
section Std
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] [DecidableEq M] [DecidableEq M'] (e : M' ≃ M × I)
end Std
section Pow
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
end Pow
end RepresentativeBijection
open RepresentativeBijection
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution (hH : IsHerm H) (A B : AddSubgroup (M → ℂ)) (α : (M → ℂ) → ℂ) (hα : IsSemiChar H B α)
    (F : (M → ℂ) → ℂ) (hF : F ∈ fixedBy H α A) (hAB : relIdx A B ≠ 0) (z : M' → ℂ) :
    inter H' (fun x => ∏ i, α (sl e i x)) (prodSub e A) (prodSub e B) (fun w => ∏ i, F (sl e i w)) z
      = ∏ i, inter H α A B F (sl e i z) := by
  classical
  obtain ⟨S, hS⟩ := exists_isReps_of_relIdx_ne_zero hAB
  obtain ⟨S', hS', hcard, hsum⟩ := reps_prod e hS
  have hR : ∀ i, inter H α A B F (sl e i z)
      = ((Real.sqrt (relIdx A B) : ℝ) : ℂ)⁻¹ * ∑ x ∈ S, α x * opU H x F (sl e i z) := fun i => by
    simp only [inter]
    rw [finsum_quotient_eq_sum_reps hH hα hF hS]
  rw [Finset.prod_congr rfl fun i _ => hR i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  simp only [inter]
  rw [finsum_quotient_eq_sum_reps (herm_prod e H H' hHd hH) (semiChar_prod e H H' hHd hα)
    (fixed_prod e H H' hHd hF) hS' z, hsum, relIdx_prod e hAB, sqrt_pow_inv]
  congr 1
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [opU_prod (hHd := hHd), ← Finset.prod_mul_distrib]
  simp only [sl_asm]
end Formalism.L2.AlgTh.RepresentativeBijection
