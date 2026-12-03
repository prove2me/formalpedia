-- Prove2me | solution 1 for Formalism.L2.SG.LemmaN.natCast_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:14.502166+00:00
-- url     : https://prove2.me/submissions/1cbdaa5d-4cdb-44ab-9a0a-d656f2a9af94

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
namespace Formalism.L2.SG.LemmaN
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (hp : (p : 𝓞 E) ∈ P.asIdeal) :
    ((p : ℕ) : OP E P) ∈ IsLocalRing.maximalIdeal (OP E P) := by
  have hv : Valued.v (((p : ℕ) : OP E P) : P.adicCompletion E) < 1 := by
    have h1 := P.valuedAdicCompletion_eq_valuation (K := E) ((p : ℕ) : 𝓞 E)
    have h2 := (P.valuation_lt_one_iff_mem (K := E) ((p : ℕ) : 𝓞 E)).mpr hp
    simp only [map_natCast] at h1 h2
    push_cast
    rw [h1]; exact h2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have hmul : ((u.val : OP E P) : P.adicCompletion E) * ((u.inv : OP E P) : P.adicCompletion E) = 1 := by
    have := congrArg (fun x : OP E P => (x : P.adicCompletion E)) u.val_inv
    push_cast at this
    exact this
  have hinv : Valued.v ((u.inv : OP E P) : P.adicCompletion E) ≤ 1 := u.inv.2
  rw [hu] at hmul
  have := congrArg Valued.v hmul
  rw [map_mul, map_one] at this
  have hlt := mul_lt_one_of_lt_of_le hv hinv
  rw [this] at hlt
  exact lt_irrefl _ hlt
end Formalism.L2.SG.LemmaN
