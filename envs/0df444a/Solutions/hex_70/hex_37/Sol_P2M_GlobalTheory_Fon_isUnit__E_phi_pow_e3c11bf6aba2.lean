-- Prove2me | solution 1 for P2M_GlobalTheory_Fon_isUnit__E_phi_pow_e3c11bf6aba2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:56:31.269996+00:00
-- url     : https://prove2.me/submissions/fa428233-12b4-44ce-9d91-60f01a4a6e2c

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ)
variable {l}
variable (l) (R : Type) [CommRing R]
variable {l R}
variable [Fact l.Prime]
variable (l R)
namespace GlobalTheory.Fon
theorem _root_.solution (m : ℕ) : IsUnit (ιE l R ((phi0 l R ^ m) X)) := by
  induction m with
  | zero => exact isUnit_ιE_X l R
  | succ m ih => rw [pow_succ', AlgHom.mul_apply, ← completedLocalizedLinearFrobenius_comp]; exact ih.map _
end GlobalTheory.Fon
