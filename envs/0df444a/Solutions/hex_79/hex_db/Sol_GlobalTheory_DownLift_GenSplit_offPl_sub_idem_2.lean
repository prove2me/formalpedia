-- Prove2me | solution 2 for GlobalTheory.DownLift.GenSplit.offPl_sub_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:45.269613+00:00
-- url     : https://prove2.me/submissions/1ece3fa6-d453-47ed-b163-d73660aabbba

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenvectorsEqZeroOfSumEqZero
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigen
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_a5.hex_2a.Thm_GlobalTheory_DownLift_GenSplit_placeIdem_eq
import Theorems.hex_5a.hex_44.Thm_GlobalTheory_PlaceTensor_idem_spec
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit
variable {D : D7}
namespace GlobalTheory.DownLift.GenSplit
theorem _root_.solution {S T : HSp D} {Sb : Finset (FinPl D)} {v : FinPl D} {u : WO S T}
    (hu : OffPl (dropPl Sb v) u) : OffPl Sb (u - idem D (.inl v) • u) := by
  classical
  obtain ⟨hidem, horth, -, hfin, -⟩ := GlobalTheory.PlaceTensor.idem_spec D
  refine ⟨Matrix.ext fun i j => ?_, fun q hq ε hε i j => ?_⟩
  · have h : infPart D (u i j) = 0 := congrFun (congrFun hu.1 i) j
    show infPart D (u i j - idem D (.inl v) * u i j) = 0
    rw [map_sub, map_mul, (hfin v).1, h, zero_mul, sub_zero]
  · rw [placeIdem_eq hε]
    show idem D (.inl q) * (u i j - idem D (.inl v) * u i j) = 0
    by_cases hqv : q = v
    · rw [hqv, mul_sub, ← mul_assoc, hidem, sub_self]
    · have hq' : q ∈ dropPl Sb v := by unfold dropPl; exact Finset.mem_erase.2 ⟨hqv, hq⟩
      have h1 := hu.2 q hq' _ ((hfin q).2.2) i j
      rw [placeIdem_eq ((hfin q).2.2)] at h1
      rw [mul_sub, h1, ← mul_assoc, horth (.inl q) (.inl v) (fun h => hqv (Sum.inl.inj h)), zero_mul, sub_zero]
end GlobalTheory.DownLift.GenSplit
