-- Prove2me | solution 1 for Formalism.L2.Col.ocbS_atN_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:57:03.441867+00:00
-- url     : https://prove2.me/submissions/8c658db6-a8c0-49d1-99f2-ed89967399c5

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_L2_Col_ocbS_atN_toMatrix__f04b3e0b33f7
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {a b d : ℕ} (g : (Fin b → k) →ₗ[k] (Fin d → k)) (y : (Fin a → k) →ₗ[k] (Fin b → k)) {l s : ℕ}
    (hl : l < d) (hs : s < a) :
    Loc.atN ((g ∘ₗ y) (Loc.eN k a s)) l = ∑ m : Fin b, Loc.atN (g (Loc.eN k b m.1)) l * Loc.atN (y (Loc.eN k a s)) m.1 := by
  rw [show Loc.atN ((g ∘ₗ y) (Loc.eN k a s)) l = LinearMap.toMatrix' (g ∘ₗ y) ⟨l, hl⟩ ⟨s, hs⟩ from
    (ocbS_atN_toMatrix' (g ∘ₗ y) ⟨l, hl⟩ ⟨s, hs⟩).symm, LinearMap.toMatrix'_comp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ocbS_atN_toMatrix' g, ocbS_atN_toMatrix' y]
end Formalism.L2.Col
