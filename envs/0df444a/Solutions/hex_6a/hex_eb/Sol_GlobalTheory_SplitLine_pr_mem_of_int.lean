-- Prove2me | solution 1 for GlobalTheory.SplitLine.pr_mem_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:41:17.901483+00:00
-- url     : https://prove2.me/submissions/57a02fbf-e352-465c-9f6e-29d2179118d1

import Mathlib
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UpImageIntegralMatrixMemCompletedHomLattice
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_64.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSelfDualLatticeWithPrescribedSplitComponen
import Definitions.hex_b5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineMemLatVIff
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_19.hex_18.Thm_Formalism_L2_Ker_Seam_int_iff
import Theorems.hex_35.hex_6e.Thm_Formalism_L2_SG_Pf_LatDict_int_iff
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_34.hex_69.Thm_GlobalTheory_FinPl_FrameLat_e_mem_intAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.RootEx GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SplitWeil GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitLine
open GlobalTheory.FinPl GlobalTheory.FinPl.FrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SplitLine
theorem _root_.solution (q : SplitPt D k) {a : AE D} (ha : finPart D a ∈ intAE D) : q.pr a ∈ 𝒪[k] := by
  rw [q.int_iff, q.sec_pr, RingHom.map_mul]
  exact mul_mem_intAE (e_mem_intAt q).2 ha
end GlobalTheory.SplitLine
