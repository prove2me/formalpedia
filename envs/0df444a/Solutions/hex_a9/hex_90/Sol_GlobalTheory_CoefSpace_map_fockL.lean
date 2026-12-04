-- Prove2me | solution 1 for GlobalTheory.CoefSpace.map_fockL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:07:37.890551+00:00
-- url     : https://prove2.me/submissions/4cbba2aa-e337-4e40-ac20-4eef1512c3f8

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Theorems.hex_d9.hex_7b.Thm_Formalism_L2_Col_map_fockS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.CoefSpace
theorem _root_.solution {K σ : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (hφ : ∀ x, φ (star x) = star (φ x))
    (f g : MvPolynomial σ K) : φ (fockL f g) = fockL (map φ f) (map φ g) := by
  rw [fockL_eq]
  exact Formalism.L2.Col.map_fockS φ f g fun _ => hφ _
end GlobalTheory.CoefSpace
