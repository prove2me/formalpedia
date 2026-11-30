-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxc.rm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:59:59.624182+00:00
-- url     : https://prove2.me/submissions/ca7ea98a-1848-410d-ad78-f3d786fa377d

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Theorems.hex_ea.hex_cd.Thm_PositivityTheory_RgBcC_Cxc_nsiu_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxc
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxc
theorem _root_.solution (lam : Fin n → ℤ) (x y : Mat n) (hx : IsUnit x.det) (hy : IsUnit y.det) :
    Rm lam (x * y) = Rm lam x * Rm lam y := by
  have hxy : IsUnit (x * y).det := by rw [Matrix.det_mul]; exact hx.mul hy
  unfold Rm
  rw [dif_pos hxy, dif_pos hx, dif_pos hy, nsiu_mul x y hx hy hxy, map_mul, LinearMap.toMatrix_mul]
end PositivityTheory.RgBcC.Cxc
