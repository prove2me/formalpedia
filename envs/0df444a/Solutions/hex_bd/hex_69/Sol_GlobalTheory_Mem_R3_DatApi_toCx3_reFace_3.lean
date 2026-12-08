-- Prove2me | solution 3 for GlobalTheory.Mem.R3.DatApi.toCx3_reFace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:50:41.95648+00:00
-- url     : https://prove2.me/submissions/68a4646c-0a37-4a83-8193-259a367866ee

import Mathlib
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_4d.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_ThetaFireRow
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_8f.hex_94.Def_ReciprocityTheory_Automorphisms_Unitary
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.Mem.R3.DatApi
theorem solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (Dc Sp Zsc) : R.toCx3 (reFace F Dc Sp Zsc) = R.toCx3 F := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold R.toCx3; try unfold reFace; try unfold Zsc; first | rfl | ring | abel | norm_num | simp_all | grind)
