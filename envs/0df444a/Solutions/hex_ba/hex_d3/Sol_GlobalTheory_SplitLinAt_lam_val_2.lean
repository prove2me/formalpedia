-- Prove2me | solution 2 for GlobalTheory.SplitLinAt.lam_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:52:22.621678+00:00
-- url     : https://prove2.me/submissions/018669e9-9144-4b14-b633-24f4154d15e9

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceSectionAddComplementMul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinAt
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (p : SplitPt D k) (χ : (AE D)ˣ →* Circle) (r : ℝ) (a : kˣ) :
    ((lam p χ r a : ℂˣ) : ℂ) = (χ (idl p a) : ℂ) * ((GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin D (idl p a) ^ r : ℝ) : ℂ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
