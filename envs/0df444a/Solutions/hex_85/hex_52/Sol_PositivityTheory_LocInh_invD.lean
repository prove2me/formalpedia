-- Prove2me | solution 1 for PositivityTheory.LocInh.invD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:04.96265+00:00
-- url     : https://prove2.me/submissions/dda803ba-e058-4eaf-a45a-39474e05329c

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Theorems.hex_15.hex_99.Thm_PositivityTheory_LocInh_inv_galBdRField_eq
import Theorems.hex_d0.hex_7c.Thm_PositivityTheory_LocInh_inv_restrictScalars_mem
import Theorems.hex_b5.hex_b1.Thm_GroundTheory_PAdicHodge_bDeRham_fixed
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def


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
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (K : FinExt l) (b : Per6.BdR l) (hb : ∀ g ∈ GK K, Per6.σD g b = b) :
    ∃ c ∈ K.1, oD l c = b := by
  have := K.2
  obtain ⟨k, hk⟩ := bDeRham_fixed K.1 b fun σ => by
    rw [gal_smul_bDeRham_def, inv_galBdRField_eq]
    exact hb _ (inv_restrictScalars_mem K σ)
  exact ⟨k.1, k.2, hk⟩
end PositivityTheory.LocInh
