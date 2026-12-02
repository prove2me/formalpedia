-- Prove2me | solution 1 for UnitaryProducts.Prose.localSteps_evol_smul_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:09.853484+00:00
-- url     : https://prove2.me/submissions/2f777d95-2ffd-4092-983c-2344825e819a

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
namespace UnitaryProducts.Prose
theorem _root_.solution {d : ℕ} (c : ℝ) (G : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :
    UnitaryProducts.evol (c • G) u = UnitaryProducts.evol G (u * c) := by
  rw [UnitaryProducts.evol, UnitaryProducts.evol, smul_comm (-I) c G, smul_smul]
end UnitaryProducts.Prose
