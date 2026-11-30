-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_exists_pow__E_45bb50851969
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:46.83879+00:00
-- url     : https://prove2.me/submissions/36e84502-923a-43ed-97ef-a25d92745365

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Theorems.hex_48.hex_3a.Thm_P2M_Formalism_L2_LocGap_Gal__E_pow_coe_48c1f211f1e4
import Theorems.hex_40.hex_de.Thm_Formalism_L2_LocGap_Gal_exists_GQ_of_algHom
import Theorems.hex_18.hex_0d.Thm_Formalism_L2_LocGap_Gal_exists_pow_of_GQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (K : FinExt l) (τ : ↥(K0 K) →ₐ[ℚ_[l]] Om l) :
    ∃ i < Module.finrank ℚ_[l] ↥(K0 K), ∀ x, τ x = (((σE K ^ i) x : ↥(K0 K)) : Om l) := by
  obtain ⟨g, hg⟩ := exists_GQ_of_algHom τ
  obtain ⟨i, hi, h⟩ := exists_pow_of_GQ (finiteDimensional_unramified_subfield K) (unramified_subfield_le_maxUnramified K) g
  exact ⟨i, hi, fun x => by rw [← hg, σE_pow_coe, h x x.2]⟩
end Formalism.L2.LocGap.Gal
