-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__D_mem_FilD_e6006b9ad764
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:51:23.309394+00:00
-- url     : https://prove2.me/submissions/c1e52d57-105e-455d-8643-2bd6090b3a80

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_2e.hex_40.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62
import Theorems.hex_ca.hex_8e.Thm_GroundTheory_PAdicHodge_gal_smul_mem_fil_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) (a : ℤ) (x : Per6.BdR l) (hx : x ∈ Per6.FilD l a) :
    Per6.σD g x ∈ Per6.FilD l a := by
  rw [σD_eq_smul]
  exact (gal_smul_mem_fil_iff (Per6.toBot g) a x).2 hx
end PositivityTheory.LocInh
