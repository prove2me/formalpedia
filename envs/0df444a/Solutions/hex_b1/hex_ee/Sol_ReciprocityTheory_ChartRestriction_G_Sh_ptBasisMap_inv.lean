-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Sh.ptBasisMap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:08:32.119346+00:00
-- url     : https://prove2.me/submissions/e6cd8ee7-532d-42ef-87c2-d80460294ed1

import Mathlib
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Theorems.hex_d4.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptBasisMap_good
import Theorems.hex_69.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptBasisMap_lin
import Theorems.hex_2c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_inv_int
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_cb.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptIntSer_X
import Theorems.hex_0b.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptIntSer_smul
import Theorems.hex_b0.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptIntSer_subst
import Theorems.hex_08.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptIsIntV_iff
import Theorems.hex_1a.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptMvIsInt_iff
import Theorems.hex_31.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_low_of_lin
import Theorems.hex_13.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_solve
import Theorems.hex_cb.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_subst_lin_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Sh
open MvPowerSeries ReciprocityTheory.PGsh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.Sh
theorem _root_.solution (G : LogFGL v d) {γ : Fin d → Fin d → PowerSeries C}
    (hγ : ∀ a, IsCurve v (γ a)) (hdet : v (Matrix.det (Matrix.of fun a b => tangent (γ a) b)) = 0) :
    ∃ Ψ : Fin d → MvPowerSeries (Fin d) C, (∀ a, MvIsInt v (Ψ a)) ∧
      (∀ a, constantCoeff (Ψ a) = 0) ∧
      (∀ a, subst Ψ (ptBasisMap G γ a) = X a) ∧ (∀ a, subst (ptBasisMap G γ) (Ψ a) = X a) := by
  have hΦ : PTGood v (ptBasisMap G γ) := ptBasisMap_good G hγ
  have hΦs : HasSubst (ptBasisMap G γ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => (hΦ s).1
  let M : Matrix (Fin d) (Fin d) C := Matrix.of fun a b => tangent (γ a) b
  have hMint : ∀ i j, M i j ∈ ptIntSub v := fun i j => (ptIsIntV_iff _).mp (((hγ i) j).2 1)
  obtain ⟨hdu, hNint⟩ := pt_inv_int hMint hdet
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdu
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdu
  let K : Fin d → MvPowerSeries (Fin d) C := fun b => ptBasisMap G γ b - ∑ a, M a b • X a
  have hlin : ∀ b s, coeff (Finsupp.single s 1) (ptBasisMap G γ b) = M s b :=
    fun b s => ptBasisMap_lin G hγ b s
  have hlow : ∀ b (α : Fin d →₀ ℕ), α.degree ≤ 1 → coeff α (K b) = 0 :=
    fun b => pt_low_of_lin (hΦ b).1 (fun a => M a b) (hlin b)
  have hK : ∀ b (α : Fin d →₀ ℕ), coeff α (K b) ≠ 0 → 2 ≤ α.degree ∨
      ∀ x y : Fin d → MvPowerSeries (Fin d) C, PTGood v x → PTGood v y → ∀ s ∈ α.support, x s = y s := by
    intro b α h
    left
    by_contra h'
    push_neg at h'
    exact h (hlow b α (by omega))
  have hKi : ∀ b, K b ∈ ptIntSer v (Fin d) := fun b =>
    Subring.sub_mem _ (hΦ b).2 (Subring.sum_mem _ fun a _ => ptIntSer_smul (hMint a b) (ptIntSer_X a))
  have hK0 : ∀ b, constantCoeff (K b) = 0 := fun b => by simp [K, (hΦ b).1]
  have hA0 : ∀ x : Fin d → MvPowerSeries (Fin d) C, PTGood v x → ∀ s, constantCoeff (x s) = 0 :=
    fun x hx s => (hx s).1
  have hAi : ∀ x : Fin d → MvPowerSeries (Fin d) C, PTGood v x → ∀ s, x s ∈ ptIntSer v (Fin d) :=
    fun x hx s => (hx s).2
  have hAag : ∀ k (x y : Fin d → MvPowerSeries (Fin d) C), PTGood v x → PTGood v y → PTAgree k x y →
      ∀ s (e : Fin d →₀ ℕ), e.degree < k → coeff e (x s) = coeff e (y s) :=
    fun k x y _ _ hxy s e he => hxy s e he
  have hfX : PTGood v (fun b => (X b : MvPowerSeries (Fin d) C)) := fun b => ⟨by simp, ptIntSer_X b⟩
  have hsub : ∀ x : Fin d → MvPowerSeries (Fin d) C, PTGood v x → ∀ b,
      subst x (ptBasisMap G γ b) = ∑ a, M a b • x a + subst x (K b) := fun x hx b =>
    pt_subst_lin_split (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => (hx s).1) _ (fun a => M a b)
  obtain ⟨Ψ, ⟨hΨg, hΨeq⟩, -⟩ := pt_solve (M := M) (N := M⁻¹) (A := fun x => x) (K := K)
    (f := fun b => (X b : MvPowerSeries (Fin d) C)) hNM hMN hNint hfX hA0 hAi hAag hK hKi hK0
  have hΨs : HasSubst Ψ := MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => (hΨg s).1
  have hright : ∀ b, subst Ψ (ptBasisMap G γ b) = X b := fun b => (hsub Ψ hΨg b).trans (hΨeq b)
  obtain ⟨y0, -, huniq⟩ := pt_solve (M := M) (N := M⁻¹) (A := fun x => x) (K := K)
    (f := ptBasisMap G γ) hNM hMN hNint hΦ hA0 hAi hAag hK hKi hK0
  let y : Fin d → MvPowerSeries (Fin d) C := fun a => subst (ptBasisMap G γ) (Ψ a)
  have hyg : PTGood v y := fun a =>
    ⟨MvPowerSeries.constantCoeff_subst_eq_zero hΦs (fun s => (hΦ s).1) (hΨg a).1,
      ptIntSer_subst hΦs (fun s => (hΦ s).2) (hΨg a).2⟩
  have hy : y = y0 := huniq y ⟨hyg, fun b => by
    rw [← hsub y hyg b]
    show subst (fun a => subst (ptBasisMap G γ) (Ψ a)) (ptBasisMap G γ b) = ptBasisMap G γ b
    rw [← MvPowerSeries.subst_comp_subst_apply hΨs hΦs, hright b, MvPowerSeries.subst_X hΦs]⟩
  have hX : (fun b => (X b : MvPowerSeries (Fin d) C)) = y0 := huniq _ ⟨hfX, fun b => by
    rw [← hsub _ hfX b, MvPowerSeries.subst_self]
    rfl⟩
  refine ⟨Ψ, fun a => (ptMvIsInt_iff _).mpr (hΨg a).2, fun a => (hΨg a).1, hright, fun a => ?_⟩
  exact congrFun (hy.trans hX.symm) a
end ReciprocityTheory.ChartRestriction.G.Sh
