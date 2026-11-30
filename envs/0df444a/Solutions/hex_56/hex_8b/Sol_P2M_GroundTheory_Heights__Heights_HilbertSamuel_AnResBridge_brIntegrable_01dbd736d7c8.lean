-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_01dbd736d7c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:49.69381+00:00
-- url     : https://prove2.me/submissions/e677d21b-3e14-48e0-b76a-7af5639cb075

import Mathlib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Theorems.hex_4b.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_of_869336b145fd
import Theorems.hex_f0.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable_of
import Theorems.hex_06.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logAbsLocInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
theorem _root_.solution (R : AnRes P J e) (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι)
    (hP : IsArithVar P (e + 1)) (hL : ∀ j, IsSmoothHerm (L j)) (hA : IsSmoothHerm A)
    (hs : IsSectionOn P A s) :
    MIntegrable R.A (fun j => potOf R (L j)) (fun x => logNorm A s (R.lift x x)) :=
  brIntegrable_of logAbsLocInt R L A s hL hA hs
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
