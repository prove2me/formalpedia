-- Prove2me | solution 1 for UnitaryProducts.Paper.paperFrameMult_deriv_eq_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:17:55.788677+00:00
-- url     : https://prove2.me/submissions/3c12dc86-22ee-4b65-97a8-5d639babca41

module
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Theorems.hex_b2.hex_22.Thm_UnitaryProducts_Corrector_hasDerivAt_frameMult


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w < 2 * Real.pi) :
    deriv Corrector.frameMult w = Corrector.frameLip w := by
  exact (Corrector.hasDerivAt_frameMult (by rwa [abs_of_nonneg hw0])).deriv
end UnitaryProducts.Paper
