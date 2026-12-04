-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_pts_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:10:19.313669+00:00
-- url     : https://prove2.me/submissions/78eeb2e4-9342-4bb4-b0e4-7eb3ec223ff7

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
import Theorems.hex_12.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_vertClose_tensor
import Theorems.hex_61.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_pts_wLine
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_2d.hex_ec.Thm_GlobalTheory_T_log_norm_integral_vertical_invariance
import Theorems.hex_50.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothHerm_tensor_0e83f230e265
import Theorems.hex_b0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_tensor_0936e44f2d46
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06
import Theorems.hex_04.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_one
import Theorems.hex_56.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_oneLine
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
import Theorems.hex_e2.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_oneLine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {D : ℕ} {σ : Type}
namespace GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
theorem _root_.solution (hE : ResExistsStatement) {S : AnSys D σ} [Fintype σ] {P : Ideal (MRing ι)}
    (Re Re' : Realis S P) {thH : LocPot S.X} (hth : IsPotential S.A thH) {T : Finset ℕ} {α : ℕ → ℝ}
    {H : HermLine ι} (hHs : IsSmoothHerm H)
    (hHp : SamePot Re.R.A Set.univ (potOf Re.R H) (thH.pullback Re.π Re.holo.1))
    (hV : ∀ a t, 0 < t → t ≤ S.t₀ → VertClose P T α (Re.line a t) (Re'.line a t))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ S.t₀) (L : Fin D → HermLine ι)
    (hL : ∀ i, L i = H ∨ ∃ a, L i = (Re.line a t).tensor H ∨ L i = (Re'.line a t).tensor H) :
    |ptsIntegral P (pot L) fun _ => 1| ≤ Re.deg * wordBound S thH := by
  have hv : ∀ i, ∃ v : Option σ, L i = wLine Re H t v ∨ VertClose P T α (wLine Re H t v) (L i) := by
    intro i
    rcases hL i with h | ⟨a, h | h⟩
    · exact ⟨none, Or.inl h⟩
    · exact ⟨some a, Or.inl h⟩
    · refine ⟨some a, Or.inr ?_⟩
      rw [h]
      exact vertClose_tensor (hV a t ht0 ht1) H
  choose v hv using hv
  have hsm0 : ∀ i, IsSmoothHerm (wLine Re H t (v i)) := by
    intro i
    cases v i with
    | none => exact hHs
    | some a => exact isSmoothHerm_tensor (Re.line_smooth a t ht0 ht1) hHs
  have hsm : ∀ i, IsSmoothHerm (L i) := by
    intro i
    rcases hL i with h | ⟨a, h | h⟩ <;> rw [h]
    · exact hHs
    · exact isSmoothHerm_tensor (Re.line_smooth a t ht0 ht1) hHs
    · exact isSmoothHerm_tensor (Re'.line_smooth a t ht0 ht1) hHs
  have e1 : (fun _ : (Σ k, ι k) → ℂ => (1 : ℝ)) = logNorm (oneLine (ι := ι)) 1 :=
    funext fun z => (logNorm_oneLine z).symm
  have hsame : ptsIntegral P (pot L) (fun _ => 1) =
      ptsIntegral P (pot fun i => wLine Re H t (v i)) (fun _ => 1) := by
    rw [e1]
    exact (GlobalTheory.T.log_norm_integral_vertical_invariance hE K ι P D _ L T α Re.arith hsm0 hsm
      (fun j => (hv j).imp Eq.symm id) oneLine 1 isSmoothHerm_oneLine
      (isSectionOn_one Re.arith.2.1.1 rfl)).symm
  rw [hsame, pts_wLine hE Re hth hHs hHp ht0 ht1 v, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.single_le_sum (f := fun v => |wordNum S thH v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
end GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
