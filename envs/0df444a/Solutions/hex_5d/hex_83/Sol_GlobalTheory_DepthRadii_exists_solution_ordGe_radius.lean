-- Prove2me | solution 1 for GlobalTheory.DepthRadii.exists_solution_ordGe_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:16.507146+00:00
-- url     : https://prove2.me/submissions/65142a5c-f5a1-4b03-933b-365839b4f8a0

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_35.hex_c6.Thm_GlobalTheory_DepthRadii_ordGe_mono
import Theorems.hex_cb.hex_fd.Thm_GlobalTheory_DepthRadii_ordGe_one
import Theorems.hex_4b.hex_fb.Thm_GlobalTheory_DepthRadii_ordGe_mul
import Theorems.hex_45.hex_53.Thm_GlobalTheory_DepthRadii_ordGe_pow
import Theorems.hex_92.hex_08.Thm_GlobalTheory_DepthRadii_radius_pos
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_DepthRadii_const_limT
import Theorems.hex_13.hex_a3.Thm_GlobalTheory_DepthRadii_lgSum_limT
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_DepthRadii_ordGe_Phi
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
namespace GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : ℕ} {ρ : Fin M → ℝ}
end
end GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
end GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {d M : ℕ}
section
variable {p : ℕ} {c : Fin d → ℕ → Fin d → C} {z : Fin d → MvPowerSeries (Fin M) C}
  (hp : 3 ≤ p) (hc0 : ∀ a, c a 0 = Pi.single a 1)
  (hz : ∀ b (α : Fin M →₀ ℕ), Finsupp.degree α ≠ 1 → coeff α (z b) = 0)
include hc0 hz
include hp
end
end
end GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
variable {C : Type} [Field C] {d M : ℕ}
end GlobalTheory.DepthRadii
private theorem ordGe_iterT {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d M : ℕ}
    {ρ : Fin M → ℝ} {p : ℕ} (hp : 3 ≤ p) {c : Fin d → ℕ → Fin d → C}
    (hc0 : ∀ a, c a 0 = Pi.single a 1) (dp : Fin d → ℤ) (hdp : ∀ a, -1 ≤ dp a)
    (hc : ∀ a (n : ℕ) b, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b))
    (hgood : ∀ a, 0 ≤ dp a → c a 1 = 0 ∧
        (∀ (n : ℕ) b, 1 ≤ n → ((1 - (n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b)) ∧
        (∀ b, c a 2 b ≠ 0 → dp a - 1 ≤ dp b))
    {z : Fin d → MvPowerSeries (Fin M) C} (hzb : ∀ b, OrdGe v ρ (z b) (radius p (dp b))) :
    ∀ (k : ℕ) (b : Fin d), OrdGe v ρ (GlobalTheory.DepthRadii.iterT p c z k b) (radius p (dp b)) := by
  intro k
  induction k with
  | zero =>
    intro b α
    show _ ≤ v (coeff α (0 : MvPowerSeries (Fin M) C))
    rw [map_zero, AddValuation.map_zero]
    exact le_top
  | succ k ih =>
    intro b
    exact GlobalTheory.DepthRadii.ordGe_Phi hp hc0 dp hdp hc hgood hzb ih b
private theorem ordGe_subst' {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d M : ℕ}
    {ρ : Fin M → ℝ} {t : Fin d → MvPowerSeries (Fin M) C}
    (ht0 : ∀ b, constantCoeff (t b) = 0) (ht : ∀ b, OrdGe v ρ (t b) 0)
    (f : MvPowerSeries (Fin d) C) (hf : MvIsInt v f) : OrdGe v ρ (subst t f) 0 := by

  have hprod : ∀ β : Fin d →₀ ℕ, OrdGe v ρ (β.prod fun s e => t s ^ e) 0 := by
    intro β
    have key : ∀ s : Finset (Fin d), OrdGe v ρ (∏ i ∈ s, t i ^ β i) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact GlobalTheory.DepthRadii.ordGe_one
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have h1 := GlobalTheory.DepthRadii.ordGe_mono (GlobalTheory.DepthRadii.ordGe_pow (ht i) (β i))
          (mul_zero ((β i : ℕ) : ℝ)).symm.le
        have := GlobalTheory.DepthRadii.ordGe_mul h1 ih
        rwa [add_zero] at this
    exact key β.support
  intro α
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero ht0)]
  apply finsum_induction (fun x => ((0 - ∑ m, ρ m * ((α m : ℕ) : ℝ) : ℝ) : WithTop ℝ) ≤ v x)
  · rw [AddValuation.map_zero]; exact le_top
  · intro x y hx hy
    exact le_trans (le_min hx hy) (AddValuation.map_add v x y)
  · intro β
    rw [smul_eq_mul, AddValuation.map_mul]
    have h1 : (0 : WithTop ℝ) ≤ v (coeff β f) := hf β
    calc ((0 - ∑ m, ρ m * ((α m : ℕ) : ℝ) : ℝ) : WithTop ℝ)
        = 0 + ((0 - ∑ m, ρ m * ((α m : ℕ) : ℝ) : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add h1 (hprod β α)
end

set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
namespace GlobalTheory.DepthRadii
theorem _root_.solution : LowBStatement := by
  intro C _ _ _ v p _ hp hvp d M dp c hdp hc0 hc hgood ρ hρ z hz hzb
  have hlim : ∀ b, OrdGe v ρ (GlobalTheory.DepthRadii.limT p c z b) (radius p (dp b)) := by
    intro b α
    exact ordGe_iterT hp hc0 dp hdp hc hgood hzb (Finsupp.degree α + 1) b α
  refine ⟨GlobalTheory.DepthRadii.limT p c z, GlobalTheory.DepthRadii.const_limT hp hc0 hz,
    GlobalTheory.DepthRadii.lgSum_limT hp hc0 hz, hlim, ?_⟩
  intro f hf
  exact ordGe_subst' (GlobalTheory.DepthRadii.const_limT hp hc0 hz)
    (fun b => GlobalTheory.DepthRadii.ordGe_mono (hlim b) (GlobalTheory.DepthRadii.radius_pos hp _)) f hf
end GlobalTheory.DepthRadii
