-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.lc_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:26:16.743046+00:00
-- url     : https://prove2.me/submissions/7d284395-4117-4a4c-b9da-54fff2ed659d

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {A : Type} [CommRing A] {ι : Type} {D : Type} [AddCommGroup D] [Module A D]
  {As : Type} [CommRing As]
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (v : Fin r → As)
    (Mx : Matrix (Fin r) (Fin r) As) :
    lc jS b (v ᵥ* Mx) = lc jS (fun l => lc jS b (Mx l)) v := by
  simp only [lc, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  exact Finset.sum_comm
end Formalism.RepresentationBoundsCohomology.JW
