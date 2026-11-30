-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.proj_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:24:54.818279+00:00
-- url     : https://prove2.me/submissions/8324716d-cb46-44db-b430-14adc0f8cb2e

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Theorems.hex_96.hex_95.Thm_PositivityTheory_HtPt_Rb_exists_inv_card
import Theorems.hex_3f.hex_02.Thm_PositivityTheory_HtPt_Rb_proj_mem
import Theorems.hex_78.hex_bd.Thm_PositivityTheory_HtPt_Rb_inv_mul_apply
import Theorems.hex_7f.hex_8e.Thm_PositivityTheory_HtPt_Rb_proj_smul_apply
import Theorems.hex_c8.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.HtPt.Rb
section general
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
end general
private theorem sum_Icc_pow_eq_mul_sum_range {R : Type} [CommRing R] (ζ : R) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, ζ ^ m = ζ * ∑ m ∈ Finset.range n, ζ ^ m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, mul_add, pow_succ']
private theorem sum_Icc_pow_eq_zero_of_root_of_unity_ne_one {R : Type} [CommRing R] [IsDomain R] (ζ : R) (n : ℕ)
    (hn : ζ ^ n = 1) (h1 : ζ ≠ 1) : ∑ m ∈ Finset.Icc 1 n, ζ ^ m = 0 := by
  rw [sum_Icc_pow_eq_mul_sum_range]
  have h := geom_sum_mul ζ n
  rw [hn, sub_self] at h
  rw [(mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 h1), mul_zero]
private theorem comp_smul_mem_augIdeal_of_fStable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
    {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N] (A : Submodule R (N → C))
    (hA : FStable F A) (a : F) : ∀ f ∈ augIdeal A, (fun x => f (a • x)) ∈ augIdeal A := by
  intro f hf
  have h1 := (Submodule.mem_inf.1 hf).1
  have h2 : f 0 = 0 := by simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hf).2
  refine Submodule.mem_inf.2 ⟨hA a f h1, LinearMap.mem_ker.2 ?_⟩
  simpa [smul_zero] using h2
private theorem comp_smul_mem_sqIdeal_of_fStable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
    {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N] (A : Submodule R (N → C))
    (hA : FStable F A) (a : F) (g : N → C) (hg : g ∈ sqIdeal (augIdeal A)) :
    (fun x => g (a • x)) ∈ sqIdeal (augIdeal A) := by
  let L : (N → C) →ₗ[R] (N → C) := LinearMap.funLeft R C (fun x : N => a • x)
  have hle : sqIdeal (augIdeal A) ≤ (sqIdeal (augIdeal A)).comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, f', hf', rfl⟩
    exact Submodule.subset_span
      ⟨L f, comp_smul_mem_augIdeal_of_fStable A hA a f hf, L f', comp_smul_mem_augIdeal_of_fStable A hA a f' hf', rfl⟩
  exact hle hg
end PositivityTheory.HtPt.Rb
end

set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ σ : MulChar F R, IsFund p σ → ∀ g ∈ augIdeal AA.carrier, (∀ χ : MulChar F R, proj χ g ∈ eig AA.carrier χ) ∧ g = ∑ m ∈ Finset.Icc 1 (p ^ f - 1), proj (σ ^ m) g ∧ (g ∈ afFun p AA.carrier → ∀ χ : MulChar F R, proj χ g ∈ afFun p AA.carrier) ∧ (∀ K : Submodule F N, g ∈ invFun AA.carrier K.toAddSubgroup → ∀ χ : MulChar F R, proj χ g ∈ invFun AA.carrier K.toAddSubgroup) ∧ (g ∈ sqIdeal (augIdeal AA.carrier) → ∀ χ : MulChar F R, proj χ g ∈ sqIdeal (augIdeal AA.carrier)) := by
  intro p _ C _ _ _ v R _ _ hv hp F _ _ _ _ f hc N _ _ _ _ AA hFS σ hσ g hg
  have hinj : Function.Injective (algebraMap R C) := hv.hom_inj
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R C) hinj
  obtain ⟨h0, w, hw⟩ := exists_inv_card (F := F) hv hp hc
  have hgA : g ∈ AA.carrier := (Submodule.mem_inf.1 hg).1
  have hg0 : g 0 = 0 := by simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).2
  refine ⟨fun χ => ⟨proj_mem hw AA.carrier χ g (fun a => hFS a g hgA),
      fun a x => proj_smul_apply χ g hg0 a x⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hord, -, -, -, hsep⟩ := FundGen.main p C v R hv hp F f hc σ hσ
    have hcardU : Fintype.card Fˣ = p ^ f - 1 := by rw [Fintype.card_units, hc]
    have hσq : σ ^ (p ^ f - 1) = 1 := hord ▸ pow_orderOf_eq_one σ
    have hz : ∀ a : Fˣ, ∑ m ∈ Finset.Icc 1 (p ^ f - 1), (σ ^ m)⁻¹ (a : F) =
        if a = 1 then ((p ^ f - 1 : ℕ) : R) else 0 := by
      intro a
      have hpow : ∀ m : ℕ, (σ ^ m)⁻¹ (a : F) = (σ⁻¹ (a : F)) ^ m := fun m => by
        rw [← inv_pow, MulChar.pow_apply_coe]
      simp only [hpow]
      split_ifs with ha
      · subst ha
        simp
      · refine sum_Icc_pow_eq_zero_of_root_of_unity_ne_one _ _ ?_ ?_
        · rw [← MulChar.pow_apply_coe, inv_pow, hσq, inv_one, MulChar.one_apply_coe]
        · intro h1
          have hne : (a : F) ≠ 1 := fun h => ha (Units.val_eq_one.1 h)
          have hs := hsep (a : F) 1 hne
          have hsa : σ (a : F) = 1 := by
            have := inv_mul_apply σ a
            rwa [h1, one_mul] at this
          rw [hsa, MulChar.map_one, sub_self, map_zero, map_zero] at hs
          exact zero_ne_one hs
    funext x
    have hsum : (∑ m ∈ Finset.Icc 1 (p ^ f - 1), proj (σ ^ m) g) x =
        ((Fintype.card Fˣ : C))⁻¹ * ∑ a : Fˣ, algebraMap R C
          (∑ m ∈ Finset.Icc 1 (p ^ f - 1), (σ ^ m)⁻¹ (a : F)) * g ((a : F) • x) := by
      rw [Finset.sum_apply]
      simp only [proj]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.sum_mul]
    rw [hsum]
    simp only [hz, apply_ite (algebraMap R C), ite_mul, map_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Units.val_one, one_smul, map_natCast]
    rw [← hcardU, inv_mul_cancel_left₀ h0]
  · intro haf χ
    have hA : g ∈ AA.carrier := (Submodule.mem_inf.1 haf).1
    have hadd : ∀ x y, g (x + y) - g x - g y ∈ pInt (C := C) R p := (Submodule.mem_inf.1 haf).2
    refine proj_mem hw _ χ g fun a => Submodule.mem_inf.2 ⟨hFS a g hA, fun x y => ?_⟩
    simpa [smul_add] using hadd (a • x) (a • y)
  · intro K hK χ
    obtain ⟨hA, hinv⟩ := hK
    refine proj_mem hw _ χ g fun a => ⟨hFS a g hA, fun y k hk => ?_⟩
    simp only [smul_add]
    exact hinv (a • y) (a • k) (K.smul_mem a hk)
  · intro hsq χ
    exact proj_mem hw _ χ g fun a => comp_smul_mem_sqIdeal_of_fStable AA.carrier hFS a g hsq
end PositivityTheory.HtPt.Rb
