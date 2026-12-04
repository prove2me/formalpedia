-- Prove2me | solution 1 for Formalism.L2.Ker.twist_value_at_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:05.36167+00:00
-- url     : https://prove2.me/submissions/7c429459-7bf4-47dc-9d57-0ad8d2607730

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Theorems.hex_1a.hex_a8.Thm_Formalism_L2_Ker_xv_coe
import Theorems.hex_e8.hex_d7.Thm_Formalism_L2_Ker_xv_supp
import Theorems.hex_be.hex_1c.Thm_Formalism_L2_Ker_xv_cong
import Theorems.hex_d0.hex_ed.Thm_Formalism_L2_Ker_xv_other
import Theorems.hex_12.hex_40.Thm_Formalism_L2_Ker_xv_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P
namespace Formalism.L2.Ker
theorem _root_.solution : XiUnif := by
  intro F E _ _ _ _ _ L _ S ξ v P hv hQ w b hw hb1 hb2 hb3
  have hin : inertAt E v ≤ (ξ : Chr F E L).ker := by
    by_contra h
    exact hQ h
  have hY1 : xvY (F := F) v b - toRInt F E b ∈ (P.asIdeal ^ 2).map (toRInt F E) := xv_cong v P hv b b 2 (by rw [sub_self]; exact zero_mem _)
  have hY2 : ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → xvY (F := F) v b - 1 ∈ P'.asIdeal.map (toRInt F E) :=
    fun P' hne => xv_other v P' b (hb3 P' hne)
  have hex : ∃ k, IsUnifVal (ξ : Chr F E L) P k := by
    refine ⟨(ξ : Chr F E L) (locId E v w), fun v' hv' y y₀ b' hy hb1' hb2' hs h1 h2 => ?_⟩
    have hvv : v' = v := HeightOneSpectrum.ext (hv'.symm.trans hv)
    subst hvv
    exact xv_same (ξ : Chr F E L) v' hin P b' b hb1' hb2' hb1 hb2 y (locId E v' w) y₀ (xvY v' b) hy (xv_coe v' w b hw) hs (xv_supp v' w) h1 hY1 h2 hY2
  have hsp : IsUnifVal (ξ : Chr F E L) P (unifVal (ξ : Chr F E L) P) := by
    unfold unifVal
    rw [dif_pos hex]
    exact hex.choose_spec
  exact hsp v hv (locId E v w) (xvY v b) b (xv_coe v w b hw) hb1 hb2 (xv_supp v w) hY1 hY2
end Formalism.L2.Ker
