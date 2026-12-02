-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.hasDerivAt_periodic_corrector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:01.868978+00:00
-- url     : https://prove2.me/submissions/a4c831d5-9abe-4196-8da2-5b0228ac4b93

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_53.hex_a4.Thm_UnitaryProducts_Dressed_hasDerivAt_frameExtension


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄) (t : ℝ) :
    HasDerivAt (periodicCorrectorData Ω hΩ D).2.2
      (t • D - I • (Ω * (periodicCorrectorData Ω hΩ D).2.2 t -
        (periodicCorrectorData Ω hΩ D).2.2 t * Ω)) t := by
  change HasDerivAt
    (fun x ↦ Dressed.frameExtension Ω D (periodicCorrectorData Ω hΩ D).2.1 (x + 1 / 2))
    (t • D - I • (Ω * Dressed.frameExtension Ω D (periodicCorrectorData Ω hΩ D).2.1 (t + 1 / 2) -
      Dressed.frameExtension Ω D (periodicCorrectorData Ω hΩ D).2.1 (t + 1 / 2) * Ω)) t
  refine (HasDerivAt.comp_add_const t (1 / 2 : ℝ)
    (Dressed.hasDerivAt_frameExtension Ω D (periodicCorrectorData Ω hΩ D).2.1 (t + 1 / 2))).congr_deriv ?_
  rw [add_sub_cancel_right]
end UnitaryProducts.Paper.UnitStepsProse
