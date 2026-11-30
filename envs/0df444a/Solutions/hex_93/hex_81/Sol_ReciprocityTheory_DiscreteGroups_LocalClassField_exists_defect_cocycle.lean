-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_defect_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:26:14.18294+00:00
-- url     : https://prove2.me/submissions/abf7965e-f6f0-4b45-b85e-b7a8d1acd39a

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Theorems.hex_d5.hex_b6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_defect_isLocallyConstant
import Theorems.hex_1d.hex_7f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_defect_cocycle
import Theorems.hex_c7.hex_e9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_trep_dn_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : TRep ℤ G)
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {a : M.V} (ha : ∀ g, M.rho g a = a) {t : G → ℚ} (ht : IsLocallyConstant t)
    {m : (Fin 2 → G) → ℤ} (hm : ∀ g, (m g : ℚ) = t (g 0) + t (g 1) - t (g 0 * g 1)) :
    ∃ (z : M.coch.X 2) (_ : M.coch.d 2 z = 0), ∀ g, z.1 g = m g • a := by
  refine ⟨⟨fun g => m g • a, ((defect_isLocallyConstant ht hm).comp (· • a)).continuous⟩, ?_, fun g => rfl⟩
  refine LowDeg.coch_d_eq_zero M (funext fun v => ?_)
  rw [trep_dn_two]
  show M.rho (v 0) (m ![v 1, v 2] • a) - m ![v 0 * v 1, v 2] • a + m ![v 0, v 1 * v 2] • a - m ![v 0, v 1] • a = 0
  rw [map_zsmul, ha, ← sub_smul, ← add_smul, ← sub_smul, defect_cocycle hm, zero_smul]
end ReciprocityTheory.DiscreteGroups.LocalClassField
