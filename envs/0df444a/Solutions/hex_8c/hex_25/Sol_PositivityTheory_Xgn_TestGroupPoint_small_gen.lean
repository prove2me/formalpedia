-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.small_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:59.730684+00:00
-- url     : https://prove2.me/submissions/7d6ae7c1-6849-4454-b650-d5f8a961bf91

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Theorems.hex_47.hex_24.Thm_PositivityTheory_Xgn_TestGroupPoint_mono_basis
import Theorems.hex_03.hex_cb.Thm_PositivityTheory_Xgn_TestGroupPoint_der_mon
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_3e.hex_75.Thm_PositivityTheory_HtPt_Ra_monomialCount_prod_pow_mem
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (hv : v.Integers R) (hp1 : v (p : C) < 1) (AA : HopfOrder (C := C) R (I → ZMod p))
    {cA cN : NNReal} (hA : HasLen v R (AFQuot p AA.carrier) cA) (hN : HasColen R v AA.carrier cN)
    (heq : cA ^ (Fintype.card (I → ZMod p) * (p - 1)) = cN ^ 2)
    {W : Type} [AddCommGroup W] [Module R W] {Dv : AA.carrier →ₗ[R] W}
    (hD : IsDerAt0 _ Dv) (hW : ∀ w : W, (p : R) • w = 0) {t : NNReal} (ht : t ^ (p - 1) = v (p : C)) :
    ∃ X : I → AA.carrier, (∀ j, (X j).1 ∈ afFun p AA.carrier) ∧
      (∀ g, Dv g ∈ Submodule.span R (Set.range fun j => Dv (X j))) ∧
      ∀ g : AA.carrier, (∀ y, v (g.1 y) ≤ t * v (p : C)) → Dv g = 0 := by
  obtain ⟨ε, u, hu, hε, hu1, hdet, hsp⟩ := mono_basis hv hp1 AA hA hN heq
  have hp2 := (Fact.out : p.Prime).two_le
  let X : I → (I → ZMod p) → C := fun j y => algebraMap R C (ε j) * u j y
  have hX : ∀ j, X j ∈ AA.carrier := fun j => (hu j).1
  have h0 : ∀ j, X j 0 ∈ pInt (C := C) R p := fun j => by
    have := Submodule.neg_mem _ ((hu j).2 0 0)
    simpa using this
  let mon : (I → ZMod p) → AA.carrier := fun α => ⟨_, monomialCount_prod_pow_mem AA X hX fun j => (α j).val⟩
  have hexp : ∀ g : AA.carrier, ∃ c : (I → ZMod p) → R, g = ∑ α, c α • mon α := by
    intro g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hsp.le g.2)
    refine ⟨c, Subtype.ext ?_⟩
    rw [← hc, Submodule.coe_sum]
    rfl
  have hsingle : ∀ α j, (fun j => (α j).val) = Pi.single j 1 → mon α = ⟨X j, hX j⟩ := by
    intro α j h
    refine Subtype.ext (funext fun y => ?_)
    change ∏ i, X i y ^ (fun j => (α j).val) i = X j y
    rw [h, Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  refine ⟨fun j => ⟨X j, hX j⟩, hu, fun g => ?_, fun g hg => ?_⟩
  · obtain ⟨c, rfl⟩ := hexp g
    rw [map_sum]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases der_mon hD hW X hX h0 fun j => (α j).val with h | ⟨j, h⟩
    · rw [show Dv (mon α) = 0 from h]; exact Submodule.zero_mem _
    · rw [hsingle α j h]; exact Submodule.subset_span ⟨j, rfl⟩
  · obtain ⟨c, rfl⟩ := hexp g
    have hU : ∀ x α : I → ZMod p, v (∏ j, u j x ^ (α j).val) ≤ 1 := fun x α => by
      rw [map_prod]
      exact Finset.prod_le_one' fun j _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hu1 j x)
    choose U hU using fun x α => hv.exists_of_le_one (hU x α)
    have hUm : (Matrix.of U).map (algebraMap R C) = Matrix.of fun (x α : I → ZMod p) => ∏ j, u j x ^ (α j).val := by
      ext x α; exact hU x α
    have hUu : IsUnit (Matrix.of U).det := by
      refine hv.isUnit_of_one' ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hUm, hdet]
    let d : (I → ZMod p) → C := fun α => algebraMap R C (c α) * ∏ j, algebraMap R C (ε j) ^ (α j).val
    have hgd : (∑ α, c α • mon α).1 = (Matrix.of U).map (algebraMap R C) *ᵥ d := by
      funext y
      rw [hUm, Submodule.coe_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun α _ => ?_
      change c α • ∏ j, (algebraMap R C (ε j) * u j y) ^ (α j).val = _
      simp only [Algebra.smul_def, mul_pow, Finset.prod_mul_distrib, Matrix.of_apply, d]
      ring
    have hd : d = ((Matrix.of U)⁻¹).map (algebraMap R C) *ᵥ (∑ α, c α • mon α).1 := by
      rw [hgd, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hUu,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    have hdv : ∀ α, v (d α) ≤ t * v (p : C) := fun α => by
      rw [hd, Matrix.mulVec, dotProduct]
      refine v.map_sum_le fun y _ => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hv.map_le_one _)).trans (hg y)
    rw [map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [map_smul]
    rcases der_mon hD hW X hX h0 fun j => (α j).val with h | ⟨j, h⟩
    · rw [show Dv (mon α) = 0 from h, smul_zero]
    · have h1 := hdv α
      have h2 : ∏ i, algebraMap R C (ε i) ^ (α i).val = algebraMap R C (ε j) := by
        change ∏ i, algebraMap R C (ε i) ^ (fun j => (α j).val) i = _
        rw [h, Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
        simp
      simp only [d, h2, map_mul] at h1
      have hp0 : v (p : C) ≠ 0 :=
        (Valuation.ne_zero_iff v).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      have ht0 : t ≠ 0 := fun h => hp0 (by rw [← ht, h, zero_pow (by omega)])
      have h3 : t ≤ v (algebraMap R C (ε j)) := le_of_pow_le_pow_left₀ (n := p - 1) (by omega) zero_le (ht ▸ hε j)
      have h4 : v (algebraMap R C (c α)) ≤ v (algebraMap R C (p : R)) := by
        rw [map_natCast]
        refine le_of_mul_le_mul_left (a := t) ?_ (pos_iff_ne_zero.2 ht0)
        rw [mul_comm]
        exact (mul_le_mul_right h3 _).trans h1
      obtain ⟨s, hs⟩ := hv.dvd_of_le h4
      rw [hs, mul_comm, mul_smul, hW, smul_zero]
end PositivityTheory.Xgn.TestGroupPoint
