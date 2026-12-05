-- Prove2me | solution 1 for GlobalTheory.ArchRec.ParPair.le_of_mem_de
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:31.970645+00:00
-- url     : https://prove2.me/submissions/eafc27e5-d407-4e2a-9044-0266c98636df

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_53.hex_c0.Thm_GlobalTheory_ArchRec_ParPair_lamAt_le_of_le
import Theorems.hex_68.hex_81.Thm_GlobalTheory_ArchRec_ParPair_lamAt_tail
import Theorems.hex_f0.hex_a8.Thm_GlobalTheory_ArchRec_ParPair_mem_de
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ParPair
variable {R : Ranks} (h : HCParam R)
variable (i : Fin R.m)
theorem solution {x : ℚ} (hx : x ∈ de h i) :
    ∃ hi : i.1 + 1 < R.m, x ≤ h.e i - h.b ⟨i.1 + 1, hi⟩ := by
  obtain ⟨c, hc, rfl⟩ := (mem_de h i).1 hx
  have hk := R.m_add_three_le_k
  have hi : i.1 + 1 < R.m := by omega
  refine ⟨hi, ?_⟩
  have h1 := lamAt_tail h (R.k + i) ⟨i.1 + 1, hi⟩ (by simp only; omega)
  have h2 := lamAt_le_of_le h (a := R.k + i) (b := R.k + i + c) (by omega) (by unfold Ranks.r; omega)
  linarith
