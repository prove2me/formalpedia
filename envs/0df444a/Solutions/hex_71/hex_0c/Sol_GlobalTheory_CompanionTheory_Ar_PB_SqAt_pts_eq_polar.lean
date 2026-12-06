-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SqAt.pts_eq_polar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:03:05.480702+00:00
-- url     : https://prove2.me/submissions/e47688a1-926c-4021-9e7b-444dbc4db464

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersectionStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_0a.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZeroSetNull
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_f2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishing
import Theorems.hex_cc.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isC2At_of_isPotential
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isSmoothHerm_combLine
import Theorems.hex_04.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_isPotential_sumPot
import Theorems.hex_e7.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_mIntegrable_gT
import Theorems.hex_a1.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_samePot_comb
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
import Theorems.hex_51.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_sumPot_expand
import Theorems.hex_7c.hex_fd.Thm_GlobalTheory_T_intersection_number_pullback_degree_alt
import Theorems.hex_06.hex_78.Thm_GlobalTheory_T_realisation_potential_degree_compatibility
import Theorems.hex_9f.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResNullForm_full_243498093bd1
import Theorems.hex_46.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Inter_ZeroSetNull_proof_0cad4f7395e4
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SqAt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {d : ℕ} {σ : Type} [Fintype σ]
  {SY : AnSys (d + 1) σ} {P : Ideal (MRing ι)} {Re : Realis SY P} {a₀ : σ} {ε : σ → ℤ}
theorem solution (hE : ResExistsStatement) (Q : SqSys Re a₀ ε) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ Q.an.SW.t₀) (Am : HermLine Q.alg.ιW) (hAmS : IsSmoothHerm Am)
    (hRat : IsRatSectionOn Q.alg.PW Am Q.alg.g Q.alg.h)
    (hAm : ∀ z ∈ mcPts Q.alg.PW, eval z (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) ≠ 0 →
      logNormRat Am Q.alg.g Q.alg.h z = Q.alg.logNormT (combLine (fun a => Re.line a t) ε) z)
    (c : Fin (d + 2) → Option σ → ℤ) :
    ptsIntegral Q.alg.PW (pot fun j => combLine (fun o => Q.ReW.line o t) (c j))
        (Q.alg.logNormT (combLine (fun a => Re.line a t) ε)) =
      (Re.deg : ℝ) * polar (d + 2)
        (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t)) (fun r o => (c r o : ℝ)) := by
  classical
  have hgh : IsMultiHomog (Q.alg.g * Q.alg.h) (Q.alg.dg + Q.alg.dh) :=
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul Q.alg.g_deg Q.alg.h_deg
  have hprime : Q.alg.PW.IsPrime := Q.alg.arithW.2.1.1
  have hghP : Q.alg.g * Q.alg.h ∉ Q.alg.PW := fun hm =>
    (hprime.mem_or_mem hm).elim Q.alg.g_nmem Q.alg.h_nmem
  rw [GroundTheory.Heights₂.Heights.Inter.ZeroSetNull.proof Q.alg.KW Q.alg.ιW Q.alg.PW (d + 2)
    (Q.alg.g * Q.alg.h) _ _ _ (logNormRat Am Q.alg.g Q.alg.h) Q.alg.arithW hgh hghP
    (fun z hz hne => (hAm z hz hne).symm)]
  obtain ⟨N, hN, hNe⟩ := Q.norm_eq
  let Z : Set Q.ReW.R.X :=
    {x | eval (Q.ReW.R.lift x x) (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) = 0}
  have hZ : IsNull Q.ReW.R.A Z := fun j =>
    GroundTheory.Heights₂.Heights.HilbertSamuel.AnResNullForm.full (d + 2) _ _ _ _ Q.ReW.R.toAnRes
      (Q.alg.g * Q.alg.h) _ Q.alg.arithW hgh hghP j
  have hN' : IsNull Q.ReW.R.A (N ∪ Z) := by
    intro j
    rw [Set.preimage_union, Set.inter_union_distrib_left]
    exact measure_union_null (hN j) (hZ j)
  have hpotT : ∀ o, IsPotential Q.an.SW.A (Q.an.SW.potT o t) := fun o =>
    (GlobalTheory.CompanionTheory.Ar.PB.anSys_open_basics _ _ Q.an.SW).2.2.2.1 o t ht ht'
  let Pt : Option σ → LocPot Q.an.SW.X := fun o => Q.an.SW.potT o t
  let Φ : Fin (d + 2) → LocPot Q.an.SW.X := fun j => sumPot (fun o => (c j o : ℝ)) Pt
  have hΦ : ∀ j, IsPotential Q.an.SW.A (Φ j) := fun j => isPotential_sumPot _ _ _ hpotT
  have hre := GlobalTheory.T.realisation_potential_degree_compatibility hE _ _ (d + 2) _ Q.an.SW _ Q.ReW
  have hSame : ∀ j, SamePot Q.ReW.R.A Set.univ
      (potOf Q.ReW.R (combLine (fun o => Q.ReW.line o t) (c j)))
      ((Φ j).pullback Q.ReW.π Q.ReW.holo.1) := fun j =>
    samePot_comb Q.ReW.R _ _ _ Pt (c j) fun o => hre.1 o t ht ht'
  have hsmooth : ∀ j, IsSmoothHerm (combLine (fun o => Q.ReW.line o t) (c j)) := fun j =>
    GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine (fun o => Q.ReW.line_smooth o t ht ht') _
  have hw : ∀ w : Fin (d + 2) → Option σ,
      MIntegrable Q.an.SW.A (fun i => Pt (w i)) (Q.an.gT t) := fun w =>
    mIntegrable_gT Q.an ht (ht'.trans Q.an.t₀_le) _ fun i => hpotT _
  have hNull : IsNull Q.an.SW.A (Set.univ : Set Q.an.SW.X)ᶜ := fun j => by simp
  have hexp := GlobalTheory.CompanionTheory.Ar.PB.mInt_sumPot_expand (d + 2) Q.an.SW.X Q.an.SW.A (Option σ) Set.univ Pt
    (fun r o => (c r o : ℝ)) (Q.an.gT t) hNull
    (fun o x _ => GlobalTheory.CompanionTheory.Ar.Cmp.isC2At_of_isPotential _ (hpotT o) x) hw
  have hEq : ∀ x ∉ N ∪ Z, logNormRat Am Q.alg.g Q.alg.h (Q.ReW.R.lift x x) = Q.an.gT t (Q.ReW.π x) := by
    intro x hx
    have hxN : x ∉ N := fun h => hx (Or.inl h)
    have hxZ : x ∉ Z := fun h => hx (Or.inr h)
    rw [hAm _ (Q.ReW.R.mem x x (Q.ReW.R.mem_U x)) hxZ, hNe t ht ht' x hxN]
    rfl
  have hbr := GlobalTheory.T.intersection_number_pullback_degree_alt hE _ _ Q.alg.PW Q.ReW.J (d + 2) Q.ReW.R Q.an.SW.X Q.an.SW.A Q.ReW.π Q.ReW.holo
    Q.ReW.deg Q.ReW.br Q.alg.arithW Q.ReW.degree (fun j => combLine (fun o => Q.ReW.line o t) (c j)) Φ
    hsmooth hΦ hSame Am Q.alg.g Q.alg.h (Q.an.gT t) (N ∪ Z) hAmS hRat hN' hEq hexp.1
  rw [hbr, Q.deg_eq]
  congr 1
  exact hexp.2
