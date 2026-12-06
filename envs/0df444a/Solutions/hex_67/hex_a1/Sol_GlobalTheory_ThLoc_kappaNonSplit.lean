-- Prove2me | solution 1 for GlobalTheory.ThLoc.kappaNonSplit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:33:51.30956+00:00
-- url     : https://prove2.me/submissions/42adc76c-55a3-49fc-8405-23abaa5da338

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_d2.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_DetMemOfEntries
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_9e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLeOneOfTrace
import Definitions.hex_70.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaOnNonsplitPrimes
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_15.hex_fe.Thm_Formalism_L2_Ker_KS_exists_cmOK
import Theorems.hex_02.hex_81.Thm_Formalism_L2_Ker_KS_stdH_congr
import Theorems.hex_dc.hex_37.Thm_GlobalTheory_FourthRootStd_hst
import Theorems.hex_1d.hex_c8.Thm_GlobalTheory_ThLoc_KapNonSplit_norm_kappa
import Theorems.hex_00.hex_16.Thm_GlobalTheory_ThLoc_KapNonSplit_norm_of_normOne
import Theorems.hex_4b.hex_56.Thm_GlobalTheory_ThLoc_KapNonSplit_odd_of_cmOK
import Theorems.hex_5a.hex_d7.Thm_GlobalTheory_ThLoc_KapNonSplit_stable_latA
import Theorems.hex_77.hex_c1.Thm_GlobalTheory_ThLoc_KapNonSplit_trace_le
import Theorems.hex_c4.hex_67.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_detInK
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
open GlobalTheory.ThLoc.KapNonSplit
theorem solution : ∀ D : D7, KappaOn (fun D p => ¬ SplitK D p) D := by
  intro D cc δ B hcc hδ l _ ι hns u hiso j1 _ j2
  have hnotl : ∀ p : ℕ, p.Prime → SplitK D p → p ≠ l := by
    intro p _ hs hpl
    subst hpl
    exact hns hs
  rw [norm_kappa B l hnotl ι, one_pow, one_mul]
  have hdp : D.host.d.Prime := D.host.hyp.2.1
  have hd : 0 < D.host.d := hdp.pos
  have hd8 : D.host.d % 8 = 7 := by
    have := D.host.hyp.2.2.2.1
    omega
  obtain ⟨a₀, b₀, c₀, ha, lam, hlam, hcm, hL⟩ := KS.exists_cmOK D.host.d hd hd8 hdp B.L (GlobalTheory.FourthRootStd.hst B)
  have hS : StdData B.L B.ω₀ (hOne B.L D.what₂.Tau) B.lamM (alphaQ B.cq (matH (hOne B.L D.what₂.Tau)))
    (alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau))) B.gC := B.stdOK hcc hδ
  have hsd : IsSelfDual (stdH B.L (Fin 4 × D.what₂.Tau)) B.latA := hS.selfDual
  have i1 : relIdx (stdLat B.L (Fin 4 × D.what₂.Tau)) B.latA ≠ 0 := hS.idx₁
  have i2 : relIdx B.latA (stdLat B.L (Fin 4 × D.what₂.Tau)) ≠ 0 := hS.idx₂
  have hsta := stable_latA B b₀ (odd_of_cmOK hcm)
  have eH := KS.stdH_congr hL.symm (Fin 4 × D.what₂.Tau)
  have eS : stdLat B.L (Fin 4 × D.what₂.Tau) = stdLat (cmL a₀ b₀ D.host.d ha hd lam hlam) (Fin 4 × D.what₂.Tau) := by
    unfold Formalism.L2.Th1.H.stdLat
    rw [hL]
  rw [eH] at hiso hsd
  rw [eS] at j1 j2 i1 i2
  obtain ⟨hmem, hone⟩ := PI.UnitaryGroupMassFormula.UnitDetRoot.detInK a₀ b₀ c₀ D.host.d ha hd lam hlam (Fin 4 × D.what₂.Tau) B.latA
    ⟨hcm, hsd, hsta, i1, i2⟩ u ⟨hiso, j1, j2⟩
  exact norm_of_normOne hcm l (trace_le D l hns) ι hmem hone
