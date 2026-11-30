-- Prove2me | solution 1 for PI.WGL.capXi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:43:24.357844+00:00
-- url     : https://prove2.me/submissions/efef46bd-7b56-474f-8645-420159c85d62

import Definitions.hex_05.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoPolDiagHw
import Definitions.hex_48.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoXiHw
import Theorems.hex_f3.hex_14.Thm_PI_WGL_io_fixed_up
import Theorems.hex_69.hex_b5.Thm_PI_WGL_io_torus_diag
import Theorems.hex_c1.hex_7c.Thm_Formalism_REAL_quantumDetHighestWeight_holds
import Theorems.hex_36.hex_92.Thm_PI_WGL_capE_apply
import Theorems.hex_6e.hex_69.Thm_PI_WGL_capE_glRel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial
namespace PI.WGL
theorem _root_.solution (hx : XiFacts) {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
    (hI : Interlace h lam sg) (u : ℂ) :
    Formalism.REAL.qdet (capE h lam) u (xi ℂ h lam sg) = capP sg u • xi ℂ h lam sg := by
  subst h
  obtain ⟨-, -, hU, hT, -, -⟩ := hx n (n + 1) rfl lam sg hI
  have hHW : Formalism.REAL.IsHW (capE rfl lam) (fun k => ((sg.w k : ℤ) : ℂ)) (xi ℂ rfl lam sg) := by
    refine ⟨fun a' => ?_, fun a' b' hab => ?_⟩
    · have hd : lam.detShift ≤ sg.w a' := by
        have ha := a'.isLt
        have h1 := (hI a').2
        have h2 : lam.w ⟨n, by omega⟩ ≤ lam.w ⟨a'.1 + 1, by omega⟩ := lam.anti (by
          rw [Fin.le_iff_val_le_val]
          show a'.1 + 1 ≤ n
          omega)
        have h3 : lam.detShift = lam.w ⟨n, by omega⟩ := by
          unfold DomWeight.detShift
          rw [dif_pos (by omega)] <;> congr 1
        linarith
      have e : pol ℂ (Fin.castLE (by omega : n ≤ n + 1) a') (Fin.castLE (by omega : n ≤ n + 1) a')
          (xi ℂ rfl lam sg) = ((sg.w a' - lam.detShift : ℤ) : ℂ) • xi ℂ rfl lam sg :=
        io_torus_diag lam sg (xi ℂ rfl lam sg) hT a' hd
      rw [capE_apply, if_pos rfl, e, ← add_smul]
      congr 1
      push_cast
      ring
    · have e : pol ℂ (Fin.castLE (by omega : n ≤ n + 1) a') (Fin.castLE (by omega : n ≤ n + 1) b')
          (xi ℂ rfl lam sg) = 0 :=
        io_fixed_up lam (xi ℂ rfl lam sg) hU a' b' hab
      rw [capE_apply, if_neg (ne_of_lt hab), e, add_zero]
  rw [Formalism.REAL.quantumDetHighestWeight_holds _ n (capE rfl lam) _ _ (capE_glRel rfl lam) hHW u]
  rfl
end PI.WGL
