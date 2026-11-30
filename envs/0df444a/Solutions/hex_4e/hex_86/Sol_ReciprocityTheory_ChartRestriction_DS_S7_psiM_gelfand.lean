-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.psiM_gelfand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:14:26.426449+00:00
-- url     : https://prove2.me/submissions/b43e991c-d97f-4dc9-9ca4-12666ef347a7

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPs
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_e9.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandGA
import Definitions.hex_cf.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandG
import Theorems.hex_6e.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GelfandG_opGelfand_local
import Theorems.hex_51.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GelfandGA_psM_contDiffOn
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_isOpen_Uset
import Theorems.hex_37.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_posSet_subset_Uset
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG
import Theorems.hex_8e.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_S7_gelfand_psM
import Theorems.hex_ea.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ) (k : ℕ)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    opGelfand (rightE ε) k (PsiM T μ) g = gval (icShift lam) k • PsiM T μ g ∧
      opGelfand (rightEanti ε) k (PsiM T μ) g = gval (icShift (-lam)) k • PsiM T μ g := by
  have := compactSpace_KG ε
  obtain ⟨U₁, hU₁o, hpos₁, -, hgel⟩ := gelfand_psM T μ lam hμ
  have hUo : IsOpen (U₁ ∩ Ps1.Uset ε) := hU₁o.inter Ps1.isOpen_Uset
  have hpos : posSet n ⊆ U₁ ∩ Ps1.Uset ε := Set.subset_inter hpos₁ Ps1.posSet_subset_Uset
  have hsm : ContDiffOn ℂ ∞ (psM T μ) (U₁ ∩ Ps1.Uset ε) :=
    (GelfandGA.psM_contDiffOn T μ).mono Set.inter_subset_right
  obtain ⟨W, k₀, hWo, hgW, hWV, hloc⟩ := psiM_local T μ hμ _ hUo hpos hg
  have hz : g⁻¹ * toMK k₀ ∈ U₁ ∩ Ps1.Uset ε := (hWV g hgW).2
  have hlocL : ∀ g' ∈ W, inUJ ε g' → PsiM T μ g' =
      ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀) (psM T μ (g'⁻¹ * toMK k₀)) :=
    fun g' hg' hgu => hloc g' hg' hgu
  obtain ⟨h1, h2⟩ := hgel _ hz.1 k
  constructor
  · calc opGelfand (rightE ε) k (PsiM T μ) g
        = (-(1 : ℂ)) ^ k • ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀)
            (opGelfand (fun a b => Lhol (Matrix.single a b (1 : ℂ))) k (psM T μ) (g⁻¹ * toMK k₀)) :=
          GelfandG.opGelfand_local ε _ hUo hsm hWo hWV hlocL (fun a _ => a) (fun _ b => b) 1 (rightE ε)
            (fun a b h => (one_smul ℂ _).symm) k hgW hg
      _ = (-(1 : ℂ)) ^ k • ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀)
            (((-1 : ℂ) ^ k * gval (icShift lam) k) • psM T μ (g⁻¹ * toMK k₀)) := by rw [h1]
      _ = gval (icShift lam) k • PsiM T μ g := by
          rw [map_smul, smul_smul, hloc g hgW hg, ← mul_assoc, ← mul_pow]
          congr 1
          norm_num
  · calc opGelfand (rightEanti ε) k (PsiM T μ) g
        = (-(-1 : ℂ)) ^ k • ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀)
            (opGelfand (fun a b => Lhol (Matrix.single (Fin.rev b) (Fin.rev a) (1 : ℂ))) k (psM T μ)
              (g⁻¹ * toMK k₀)) :=
          GelfandG.opGelfand_local ε _ hUo hsm hWo hWV hlocL (fun a b => Fin.rev b) (fun a b => Fin.rev a)
            (-1) (rightEanti ε) (fun a b h => (neg_one_smul ℂ _).symm) k hgW hg
      _ = (-(-1 : ℂ)) ^ k • ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀)
            (gval (icShift (-lam)) k • psM T μ (g⁻¹ * toMK k₀)) := by rw [h2]
      _ = gval (icShift (-lam)) k • PsiM T μ g := by
          rw [map_smul, smul_smul, hloc g hgW hg, neg_neg, one_pow, one_mul]
          rfl
end ReciprocityTheory.ChartRestriction.DS.S7
