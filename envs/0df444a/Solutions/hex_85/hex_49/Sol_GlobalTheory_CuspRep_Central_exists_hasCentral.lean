-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.exists_hasCentral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:06.946181+00:00
-- url     : https://prove2.me/submissions/cba8dfb2-3be3-4325-bf09-8115677dd2da

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_a2.hex_2a.Thm_GlobalTheory_CuspRep_Central_rs_diag
import Theorems.hex_f4.hex_80.Thm_GlobalTheory_CuspRep_Central_mem_scal
import Theorems.hex_2c.hex_dc.Thm_GlobalTheory_CuspRep_Central_continuous_char
import Theorems.hex_0e.hex_e6.Thm_GlobalTheory_CuspRep_RankOne_continuous_char
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_CuspRep_RankOne_mem_scal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (π : GlobalTheory.CuspRep.CuspSub E a), ∃ ω : Formalism.L2.Host.HChar E, π.HasCentral ω := by
  intro E _ _ _ a π
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  choose c hc using mem_scal π
  let ω : Ideles E →* ℂ :=
    { toFun := c
      map_one' := smul_left_injective ℂ h0 (by beta_reduce; rw [← hc 1 φ hφ, rs, map_one, map_one, one_smul]; rfl)
      map_mul' := fun g h => smul_left_injective ℂ h0 (by
        beta_reduce
        rw [← hc _ φ hφ, rs, map_mul, map_mul, Module.End.mul_apply, hc h φ hφ, map_smul, hc g φ hφ, smul_smul,
          mul_comm]) }
  refine ⟨⟨ω.toHomUnits, continuous_char π _ hc, fun γ => Units.ext (smul_left_injective ℂ h0 ?_)⟩, hc⟩
  exact (hc _ φ hφ).symm.trans ((rs_diag π γ hφ).trans (one_smul _ _).symm)
end GlobalTheory.CuspRep.Central
