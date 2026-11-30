-- Prove2me | solution 1 for GlobalTheory.PlaceInt.MatJac.isUnit_det_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:13:30.802134+00:00
-- url     : https://prove2.me/submissions/5722e26e-6ed2-408d-b58a-a5a7ee966c0d

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DetJacobianFormalModuleMatrixEqConstMulUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB IsLocalRing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.MatJac
open GlobalTheory.GaugeAdjoint
variable {R : Type} [CommRing R] {d n : ℕ} (G : FGLaw R d)
namespace GlobalTheory.PlaceInt.MatJac
theorem _root_.solution {σ ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPowerSeries σ R))
    (h : (constantCoeff (σ := σ) (R := R)).mapMatrix M = 1) : IsUnit M.det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, h, Matrix.det_one]
  exact isUnit_one
end GlobalTheory.PlaceInt.MatJac
