-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isQuasicoherent_restrict_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:37:02.013237+00:00
-- url     : https://prove2.me/submissions/d446a0c9-735d-416c-a1d8-ec143a78f307

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (M : Y.Modules) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : (M.restrict V.ι).IsQuasicoherent) : (M.restrict hV.fromSpec).IsQuasicoherent := by
  have : IsAffine V := hV
  let e : (M.restrict V.ι).restrict hV.isoSpec.inv ≅ M.restrict hV.fromSpec :=
    ((Scheme.Modules.restrictFunctorComp hV.isoSpec.inv V.ι).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hV.isoSpec_inv_ι).app M
  have h2 : ((M.restrict V.ι).restrict hV.isoSpec.inv).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  exact (SheafOfModules.isQuasicoherent (Spec Γ(Y, V)).ringCatSheaf).prop_of_iso e h2
end GroundTheory.Arith.SchemeCoh
