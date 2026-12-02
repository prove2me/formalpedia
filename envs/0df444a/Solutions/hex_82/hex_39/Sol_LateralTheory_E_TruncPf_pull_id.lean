-- Prove2me | solution 1 for LateralTheory.E.TruncPf.pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:02:50.193547+00:00
-- url     : https://prove2.me/submissions/e6c445ac-6879-42cf-9ab9-69217c648069

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Theorems.hex_c9.hex_67.Thm_LateralTheory_E_TruncPf_toHom_inj
import Theorems.hex_78.hex_02.Thm_LateralTheory_E_E8_ExciseCut_ConeZeroPf_pull_toHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncPf
variable (R : Type) [CommRing R] (F : Shv R)
namespace LateralTheory.E.TruncPf
theorem _root_.solution {K : Cx R} (m : ℤ) (x : HK R K F m) : HK.pull R (𝟙 K) F m x = x := by
  apply toHom_inj
  rw [LateralTheory.E.E8.ExciseCut.ConeZeroPf.pull_toHom]
  erw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _
end LateralTheory.E.TruncPf
