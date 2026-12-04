-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.ooLeft_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:59:36.946551+00:00
-- url     : https://prove2.me/submissions/db51a3a0-0a2a-4c24-bb43-ced0df7f8469

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_8e.hex_5d.Thm_Formalism_L2_SG_Pf_SatGramActL_wu_left
import Theorems.hex_dc.hex_a4.Thm_Formalism_L2_SG_Pf_SatGramActL_rankOne_map_left_eq_comp
import Theorems.hex_d9.hex_f8.Thm_Formalism_L2_SG_TermOp_Vanish_setIntegral_image_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution : OOLeft := by
  intro D X u u' s hs Ω y _
  have := FiniteDimensional.complete ℂ (X.Vpi u)
  let L : (X.Vpi u' →L[ℂ] X.Vpi u) ≃L[ℂ] (X.Vpi u' →L[ℂ] X.Vpi u) :=
    (ContinuousLinearEquiv.refl ℂ (X.Vpi u')).arrowCongr (piUe u s hs).toContinuousLinearEquiv
  have hL : ∀ f, L f = (X.piU u s).comp f := fun f => by
    ext ξ; rfl
  unfold OO
  rw [← Set.image_mul_left, Formalism.L2.SG.TermOp.Vanish.setIntegral_image_mul]
  have hpt : ∀ x, rk1 (X.Wu u (s * x)) (X.Wu u' ((s * y)⁻¹ * (s * x))) = L (rk1 (X.Wu u x) (X.Wu u' (y⁻¹ * x))) := by
    intro x
    have e : (s * y)⁻¹ * (s * x) = y⁻¹ * x := by group
    rw [e, wu_left X u hs, rankOne_map_left_eq_comp, hL]
  simp_rw [hpt]
  rw [ContinuousLinearEquiv.integral_comp_comm, hL]
end Formalism.L2.SG.Pf.SatGramActL
