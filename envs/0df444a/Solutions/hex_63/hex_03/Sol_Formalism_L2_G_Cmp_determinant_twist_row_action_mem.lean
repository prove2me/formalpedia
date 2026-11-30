-- Prove2me | solution 1 for Formalism.L2.G.Cmp.determinant_twist_row_action_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:53.780298+00:00
-- url     : https://prove2.me/submissions/fce7f5b5-0c51-463a-b483-57a586d430a8

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Theorems.hex_cf.hex_5c.Thm_Formalism_L2_G_Cmp_dw_eq
import Theorems.hex_1e.hex_48.Thm_Formalism_L2_G_Cmp_dw_tw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
namespace Formalism.L2.G.Cmp
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ)
    (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) (g h : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf)
    (hg : IsUnit g.det) (hh : IsUnit h.det) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (hF : F ∈ Dl0 O m lam (colSpan O h)) :
    (g.det ^ (-(lam (Fin.last m)))) • rowAct Kf g⁻¹ F ∈ Dl0 O m lam (colSpan O (g * h)) := by
  rw [dw_eq hinj m lam hlam h hh] at hF
  rw [dw_eq hinj m lam hlam (g * h) (by rw [Matrix.det_mul]; exact hg.mul hh)]
  exact dw_tw (O := O) m lam g h hg F hF
end Formalism.L2.G.Cmp
