-- Prove2me | solution 1 for GlobalTheory.SUVol.LieMeas.volume_eq_sqrt_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:30.940674+00:00
-- url     : https://prove2.me/submissions/2d82a1dd-fbb1-4be9-a873-307444f4db1f

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
import Theorems.hex_78.hex_7e.Thm_GlobalTheory_SUVol_LieMeas_det_gram_eq_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.LieMeas
open MeasureTheory Matrix
open scoped ENNReal
namespace GlobalTheory.SUVol.LieMeas
theorem _root_.solution {ι W : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (b : Module.Basis ι ℝ W) :
    (stdOrthonormalBasis ℝ W).toBasis.addHaar =
      ENNReal.ofReal (Real.sqrt |(Matrix.of fun p q => inner ℝ (b p) (b q)).det|) • b.addHaar := by
  let e : Fin (Module.finrank ℝ W) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b])
  let o : OrthonormalBasis ι ℝ W := (stdOrthonormalBasis ℝ W).reindex e
  have ho : (stdOrthonormalBasis ℝ W).toBasis.addHaar = o.toBasis.addHaar := by
    rw [OrthonormalBasis.addHaar_eq_volume, OrthonormalBasis.addHaar_eq_volume]
  rw [ho, det_gram_eq_sq o, abs_sq, Real.sqrt_sq_eq_abs, ← Measure.addHaar_parallelepiped]
  have := Measure.addHaarMeasure_unique o.toBasis.addHaar b.parallelepiped
  rw [← Module.Basis.addHaar_def] at this
  exact this
end GlobalTheory.SUVol.LieMeas
