-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxc.rm_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:00:07.502332+00:00
-- url     : https://prove2.me/submissions/d35fc2fe-408e-48af-bf5f-d10060c4e171

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Theorems.hex_84.hex_c1.Thm_PositivityTheory_RgBcC_Cxc_rowAct_smooth
import Theorems.hex_ac.hex_bc.Thm_PositivityTheory_RgBcC_Cxc_rm_entry
import Theorems.hex_39.hex_dc.Thm_PositivityTheory_RgBcC_Cxc_detPow_smooth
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
theorem _root_.solution (lam : Fin n → ℤ) : ContDiffOn ℝ ∞ (Rm lam) (GLs n) := by
  have hF : ContDiffOn ℝ ∞ (fun x : Mat n => (Matrix.of fun i j : Jd n lam =>
      x.det ^ (dw lam).detShift * extL lam i (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) xᵀ ((wb lam j : _) : MvPolynomial (Fin n × Fin n) ℂ)) :
        Matrix (Jd n lam) (Jd n lam) ℂ)) (GLs n) := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    exact (detPow_smooth _).mul (rowAct_smooth _ _).contDiffOn
  refine hF.congr fun x hx => ?_
  ext i j
  rw [rm_entry lam x (isUnit_iff_ne_zero.2 hx) i j]
  rfl
end PositivityTheory.RgBcC.Cxc
