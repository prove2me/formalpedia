-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.epsInv_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:59:26.229897+00:00
-- url     : https://prove2.me/submissions/a1d23920-bce7-4cb8-a32b-380c373d48f7

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Theorems.hex_da.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_eps_mul_epsInv
import Theorems.hex_fb.hex_76.Thm_QseriesFormalization_Ch10_PhiInt_epsInv_mul_eps

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution : IsUnit epsInv :=
  ⟨⟨epsInv, eps, epsInv_mul_eps, eps_mul_epsInv⟩, rfl⟩
end QseriesFormalization.Ch10.PhiInt
