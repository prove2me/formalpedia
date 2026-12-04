-- Prove2me | solution 1 for Formalism.L2.SG.DetUU.aaF_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:30.872659+00:00
-- url     : https://prove2.me/submissions/81e02aa9-e69a-4392-b7a5-23b1febe4af7

import Mathlib
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_38.hex_68.Thm_Formalism_HermitianLattices_Ext_L3_StandardSymmetricSums_star_int
import Theorems.hex_2b.hex_5c.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_int
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_60.hex_b1.Thm_PI_SRW_star_int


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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DetUU
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
  Formalism.L2.SG.LoopsFinal Formalism.L2.SG.LoopsTies Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.DetUU
theorem _root_.solution (a : Fin (D.R.rS + 1)) : ∀ x ∈ aaF D a, star x ∈ aaF D a := by
  intro x hx
  unfold aaF at hx ⊢
  split_ifs at hx ⊢ with h
  · have ha : (a : ℕ) ≤ D.R.rS := h.le
    have e : ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ))) =
        (((dI D ^ (D.R.rS - (a : ℕ)) : Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E))⁻¹ := by
      rw [show (-((D.R.rS : ℤ) - (a : ℕ))) = -(((D.R.rS - (a : ℕ) : ℕ) : ℤ)) by push_cast [Nat.cast_sub ha]; ring,
        _root_.zpow_neg, zpow_natCast, FractionalIdeal.coeIdeal_pow]
      rfl
    rw [e] at hx ⊢
    exact star_mem_inv _ hx
  · obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hx
    obtain ⟨o', ho'⟩ := star_int o
    exact (FractionalIdeal.mem_one_iff _).2 ⟨o', by rw [← ho']⟩
end Formalism.L2.SG.DetUU
