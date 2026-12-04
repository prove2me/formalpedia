-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.pts_wLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:57:54.242199+00:00
-- url     : https://prove2.me/submissions/40cc2127-7ad6-455e-9953-290324fe7cd3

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
import Theorems.hex_01.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_samePot_tensor
import Theorems.hex_14.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_samePot_congr
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7c.hex_fd.Thm_GlobalTheory_T_intersection_number_pullback_degree_alt
import Theorems.hex_06.hex_78.Thm_GlobalTheory_T_realisation_potential_degree_compatibility
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_50.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothHerm_tensor_0e83f230e265
import Theorems.hex_b0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_tensor_0936e44f2d46
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {D : ℕ} {σ : Type}
namespace GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
theorem _root_.solution (hE : ResExistsStatement) {S : AnSys D σ} [Fintype σ] {P : Ideal (MRing ι)} (Re : Realis S P)
    {thH : LocPot S.X} (hth : IsPotential S.A thH) {H : HermLine ι} (hHs : IsSmoothHerm H)
    (hHp : SamePot Re.R.A Set.univ (potOf Re.R H) (thH.pullback Re.π Re.holo.1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ S.t₀) (v : Fin D → Option σ) :
    ptsIntegral P (pot fun i => wLine Re H t (v i)) (fun _ => 1) = Re.deg * wordNum S thH v := by
  have hΦ0 : ∀ i, IsPotential S.A (wordPot S thH (v i)) := by
    intro i
    cases v i with
    | none => exact hth
    | some a => exact isPotentialAdd _ _ _ (S.sing a).1 hth
  have hu : ∀ i, S.A.Smooth (wordU S t (v i)) := by
    intro i
    cases v i with
    | none => exact fun _ => contDiffOn_const
    | some a => exact ((S.reg a).2.2 t ht0 ht1).1
  have hΦ : ∀ i, IsPotential S.A (wordPot S thH (v i) + LocPot.ofFun (wordU S t (v i))) := fun i =>
    isPotentialAdd _ _ _ (hΦ0 i) (isPotential_ofFun _ _ (hu i))
  have hsm : ∀ i, IsSmoothHerm (wLine Re H t (v i)) := by
    intro i
    cases v i with
    | none => exact hHs
    | some a => exact isSmoothHerm_tensor (Re.line_smooth a t ht0 ht1) hHs
  have hpot : ∀ i, SamePot Re.R.A Set.univ (potOf Re.R (wLine Re H t (v i)))
      ((wordPot S thH (v i) + LocPot.ofFun (wordU S t (v i))).pullback Re.π Re.holo.1) := by
    intro i
    cases v i with
    | none =>
      refine samePot_congr Re.R Re.holo.1 hHp fun x y => ?_
      show thH.φ x y + 0 = thH.φ x y
      ring
    | some a =>
      refine samePot_tensor Re.R Re.holo.1
        ((GlobalTheory.T.realisation_potential_degree_compatibility hE K ι D σ S P Re).1 a t ht0 ht1) hHp fun x y => ?_
      show (S.th a).φ x y + thH.φ x y + S.phT a t y = (S.th a).φ x y + S.phT a t y + thH.φ x y
      ring
  have h1P : (1 : MRing ι) ∉ P := fun h => Re.arith.2.1.1.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hrat : IsRatSectionOn P (oneLine (ι := ι)) 1 1 := by
    obtain ⟨a, ha, hs, hP⟩ := isSectionOn_one (P := P) Re.arith.2.1.1 (B := oneLine (ι := ι)) rfl
    exact ⟨a, a, hs, hs, hP, hP, fun k => by rw [sub_self]; rfl⟩
  have e1 : (fun _ : (Σ k, ι k) → ℂ => (1 : ℝ)) = logNormRat (oneLine (ι := ι)) 1 1 := by
    funext z
    have := logNorm_oneLine (ι := ι) z
    unfold logNorm at this
    unfold logNormRat
    simpa using this.symm
  have key := GlobalTheory.T.intersection_number_pullback_degree_alt hE K ι P Re.J D Re.R S.X S.A Re.π Re.holo Re.deg Re.br Re.arith Re.degree
    (fun i => wLine Re H t (v i)) (fun i => wordPot S thH (v i) + LocPot.ofFun (wordU S t (v i))) hsm hΦ hpot
    (oneLine (ι := ι)) 1 1 (fun _ => 1) ∅ isSmoothHerm_oneLine hrat (fun j => by simp)
    (fun x _ => congrFun e1.symm _) (mIntegrableCont _ _ hΦ _ continuous_const)
  rw [e1, key, massIndep S.A _ _ hΦ0 hu]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
