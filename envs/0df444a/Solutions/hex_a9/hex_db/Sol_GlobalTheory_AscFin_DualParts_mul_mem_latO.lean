-- Prove2me | solution 1 for GlobalTheory.AscFin.DualParts.mul_mem_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:09:31.706549+00:00
-- url     : https://prove2.me/submissions/b100efbf-cf5e-474f-a380-8e63532f8c0e

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProof
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilators
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_AscFin_DualParts_mxAt_mul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_02.hex_f0.Thm_GlobalTheory_FinPl_FlatVacuum_mulVec_latA
import Theorems.hex_2a.hex_86.Thm_GlobalTheory_FinPl_LatMem_mem_latO_iff
import Theorems.hex_7b.hex_36.Thm_GlobalTheory_VecInv_mem_latO_iff
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.DualParts
open GlobalTheory.MixModel.HypDec
variable {D : D7}
namespace GlobalTheory.AscFin.DualParts
theorem _root_.solution {S T : HSp D} {LS : Lat S} {LT : Lat T} (hS : IsSelfDualC S LS) (hT : IsSelfDualC T LT)
    {P : GlobalTheory.FinPl.Pl D → Prop} (A : Mx D T.rank T.rank) (B : Mx D S.rank S.rank)
    (hA : ∀ y ∈ latV T LT P, A *ᵥ y ∈ latV T LT P) (hB : ∀ y ∈ latV S LS P, B *ᵥ y ∈ latV S LS P)
    {u : WO S T} (hu : u ∈ latO S T (LS : Set _) (LT : Set _) P) :
    HMul.hMul (HMul.hMul A u) B ∈ latO S T (LS : Set _) (LT : Set _) P := by
  obtain ⟨h1, h2⟩ := (GlobalTheory.FinPl.LatMem.mem_latO_iff D S T LS LT hS hT P u).1 hu
  refine (GlobalTheory.FinPl.LatMem.mem_latO_iff D S T LS LT hS hT P _).2 ⟨mxAt_mul A B h1, fun y hy => ?_⟩
  show (A * u * B) *ᵥ y ∈ latA T LT P
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact GlobalTheory.FinPl.FlatVacuum.mulVec_latA A hA (h2 _ (hB y hy))
end GlobalTheory.AscFin.DualParts
