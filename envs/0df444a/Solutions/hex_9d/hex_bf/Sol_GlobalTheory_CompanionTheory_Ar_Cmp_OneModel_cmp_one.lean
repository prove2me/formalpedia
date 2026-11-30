-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OneModel.cmp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:52:45.142134+00:00
-- url     : https://prove2.me/submissions/fe08f54e-8810-4324-a48e-dd1af22d6c0b

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_30.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodProjExistsStatementHolds
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_e8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormulaStatement
import Definitions.hex_e1.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilySymmetricStatement
import Definitions.hex_1c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TelescopingCoordinateDifferenceStatement
import Definitions.hex_0a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDifferenceTendstoZeroStatement
import Definitions.hex_17.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResolutionStatementHoldsStatement
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_step_eq
import Theorems.hex_f0.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Link_goodProjExistsStatement_holds
import Theorems.hex_49.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_convergenceSigned
import Theorems.hex_f3.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_ratR
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ba.hex_e9.Thm_GlobalTheory_T_intersection_family_symmetric
import Theorems.hex_5e.hex_12.Thm_GlobalTheory_T_monge_ampere_difference_tendsto_zero
import Theorems.hex_6b.hex_36.Thm_GlobalTheory_T_resolution_statement_holds
import Theorems.hex_7f.hex_c9.Thm_GlobalTheory_T_telescoping_coordinate_difference
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
  GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open scoped ContDiff
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
theorem _root_.solution : Inputs → AvoidStatement → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (D : ℕ) (σ : Type) (S : AnSys D (σ ⊕ σ)) (Re : Realis S P) (f g : σ → MRing ι) (d : σ → S.X → ℝ), (∀ a, IsLineIso P (Re.ref (Sum.inl a)).a (Re.ref (Sum.inr a)).a (f a) (g a)) → (∀ a, S.A.Smooth (d a)) → (∀ a, ∀ y ∈ S.open', S.ph (Sum.inl a) y = S.ph (Sum.inr a) y + d a y) → (∀ a x, ∀ u v : MRing ι, u * f a - v * g a ∈ P → evC (Re.R.lift x x) u ≠ 0 → d a (Re.π x) = Real.log (‖evC (Re.R.lift x x) v‖ / ‖evC (Re.R.lift x x) u‖ * (Re.ref (Sum.inr a)).h (Re.R.lift x x) / (Re.ref (Sum.inl a)).h (Re.R.lift x x))) → ∀ w : Fin (D + 1) → σ, Tendsto (fun t => Re.num II t (fun j => Sum.inl (w j)) - Re.num II t (fun j => Sum.inr (w j))) (𝓝[>] 0) (𝓝 0) := by
  intro hIn hA II hII K _ ι _ P D σ S Re f g d hiso hd hph hlog w
  have hI : IsIntersectionFamily (II K ι) := hII.1 K ι
  have ht : 0 < S.t₀ := (S.reg (Sum.inl (w 0))).1
  have hdeg : (Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Re.deg_pos.ne'
  have hstep : ∀ i : Fin (D + 1), Tendsto (fun t =>
      Re.num II t (fun j => if j < i then Sum.inr (w j) else Sum.inl (w j)) -
        Re.num II t (fun j => if j ≤ i then Sum.inr (w j) else Sum.inl (w j))) (𝓝[>] 0) (𝓝 0) := by
    intro i
    let c : Fin (D + 1) → σ ⊕ σ := fun j => if j < i then Sum.inr (w j) else Sum.inl (w j)
    let c' : Fin (D + 1) → σ ⊕ σ := fun j => if j ≤ i then Sum.inr (w j) else Sum.inl (w j)
    let u : Fin D → σ ⊕ σ := fun j => c (i.succAbove j)
    have hT := GlobalTheory.T.monge_ampere_difference_tendsto_zero hIn.convergenceSigned D σ S d hd hph (w i) u
    refine hT.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with t ht'
    have h0 := ht'.1
    have h1 := ht'.2
    have hci : c i = Sum.inl (w i) := by simp [c]
    have hci' : c' i = Sum.inr (w i) := by simp [c']
    have hcc : ∀ j : Fin D, c' (i.succAbove j) = u j := by
      intro j
      have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
      have hiff : i.succAbove j ≤ i ↔ i.succAbove j < i := ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
      simp only [c', u, c, hiff]
    have s₁ := GlobalTheory.T.intersection_family_symmetric K ι (II K ι) hI P D (fun j => Re.line (c j) t) i Re.arith
      (fun j => Re.line_smooth _ t h0 h1)
    have s₂ := GlobalTheory.T.intersection_family_symmetric K ι (II K ι) hI P D (fun j => Re.line (c' j) t) i Re.arith
      (fun j => Re.line_smooth _ t h0 h1)
    simp only [hci, hci', hcc] at s₁ s₂
    have hs := step_eq hIn.ratR (GlobalTheory.T.resolution_statement_holds) GlobalTheory.CompanionTheory.Ar.Link.goodProjExistsStatement_holds hA II hI Re
      (Sum.inl (w i)) (Sum.inr (w i)) (f (w i)) (g (w i)) (d (w i)) (hiso (w i)) (hd (w i)) (hlog (w i)) u t h0 h1
    show mInt S.A _ _ = Re.num II t c - Re.num II t c'
    simp only [Realis.num]
    rw [s₁, s₂, ← sub_div, hs, mul_div_cancel_left₀ _ hdeg]
  have hsum := tendsto_finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) => hstep i
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun t => ?_
  exact (GlobalTheory.T.telescoping_coordinate_difference (σ ⊕ σ) (D + 1) (Re.num II t) _ _).symm
end GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
