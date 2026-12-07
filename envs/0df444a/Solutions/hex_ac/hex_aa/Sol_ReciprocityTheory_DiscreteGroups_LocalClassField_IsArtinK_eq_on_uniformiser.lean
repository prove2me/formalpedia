-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsArtinK.eq_on_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:20:55.326532+00:00
-- url     : https://prove2.me/submissions/c7e016d9-556e-45dc-9bdc-5e3034427307

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
import Theorems.hex_43.hex_85.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_le_sup_Kn
import Theorems.hex_0b.hex_df.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_mk_eq
import Theorems.hex_46.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Kn_le_Kur
import Theorems.hex_de.hex_e5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_anti
import Theorems.hex_62.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_sup_eq_inf
import Theorems.hex_a9.hex_ae.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_toAbK_eq_iff
import Theorems.hex_9d.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_toAbK_surjective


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
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
namespace IsArtinK
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {Art Art' : Kˣ →* GKab p K} (hA : IsArtinK p K Art)
    (hA' : IsArtinK p K Art') (π : Kˣ) (hπ : vK p K π = 1) : Art π = Art' π := by
  obtain ⟨g, hg⟩ := toAbK_surjective (Art π)
  obtain ⟨g', hg'⟩ := toAbK_surjective (Art' π)
  rw [← hg, ← hg', toAbK_eq_iff hK]
  intro L hL
  obtain ⟨L', n, hL', hn, hπL', hle⟩ := exists_le_sup_Kn hK hL π hπ
  refine subG_anti hle ?_
  rw [subG_sup_eq_inf]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · exact mul_mem (inv_mem (((hA.2.2.2.2 L' hL').2 π g hg).2 hπL')) (((hA'.2.2.2.2 L' hL').2 π g' hg').2 hπL')
  · refine subG_anti (Kn_le_Kur hn) ?_
    rw [← QuotientGroup.eq, (hA.2.2.2.1 π hπ g hg).mk_eq hK, (hA'.2.2.2.1 π hπ g' hg').mk_eq hK]
end IsArtinK
end ReciprocityTheory.DiscreteGroups.LocalClassField
