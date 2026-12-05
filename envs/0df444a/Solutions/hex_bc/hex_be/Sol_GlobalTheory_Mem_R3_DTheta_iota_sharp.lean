-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.iota_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:24:56.915857+00:00
-- url     : https://prove2.me/submissions/2800d6b4-5c87-4956-acb6-7961108fcc7a

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_c3.hex_09.Thm_GlobalTheory_Mem_R3_DTheta_downTo_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
theorem solution (D : D7) (μ : D.what₂.Tup) (a : D.what₂.Amb μ) :
    D.what₂.iota μ a = (RowSide.sharp D).iota μ a := by
  show D.what₂.multZero μ (D.what₂.downTo μ D.R.m ((D.what₂.multTop μ).symm a)) =
    D.what₂.multZero μ ((RowSide.sharp D).downTo μ D.R.m ((D.what₂.multTop μ).symm a))
  rw [downTo_sharp]
