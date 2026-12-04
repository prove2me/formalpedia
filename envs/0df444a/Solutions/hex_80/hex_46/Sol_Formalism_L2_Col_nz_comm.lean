-- Prove2me | solution 1 for Formalism.L2.Col.nz_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:42.632501+00:00
-- url     : https://prove2.me/submissions/c519cef4-b420-48de-b615-c6524b3a38c0

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_d0.hex_e0.Thm_Formalism_L2_Col_nz_ge_of_fix
import Theorems.hex_01.hex_b9.Thm_Formalism_L2_Col_nz_mono_mul_nzN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable (κ : Type) [CommRing κ]
variable {κ}
namespace Formalism.L2.Col
theorem _root_.solution {r : ℕ} (i0 : Fin n) (hi : i0.val < r) (s : Equiv.Perm (Fin n))
    (hfix : ∀ b : Fin n, b.val < r → s b = b) : permGL κ s * nzA κ i0 hi = nzA κ i0 hi * permGL κ s := by
  apply Units.ext
  show pM κ s * (1 + nzN κ n r i0) = (1 + nzN κ n r i0) * pM κ s
  rw [mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext a c
  rw [nzN_mul, nz_mono_mul_nzN κ i0 s (fun _ => 1) (pM κ s) (fun a b => pM_apply κ s a b), pM_apply]
  have h1 : r ≤ (s⁻¹ a).val ↔ r ≤ a.val := by
    have := nz_ge_of_fix s hfix (s⁻¹ a)
    rw [show s (s⁻¹ a) = a by simp] at this
    exact this.symm
  have h2 : i0 = s c ↔ c = i0 := by
    constructor
    · intro h
      have h3 := hfix i0 hi
      rw [h] at h3
      have := s.injective h3
      rw [h, this]
    · intro h
      rw [h, hfix i0 hi]
  by_cases ha : r ≤ a.val
  · by_cases hc : c = i0
    · rw [if_pos ⟨h1.mpr ha, hc⟩, if_pos ha, if_pos (h2.mpr hc)]
    · rw [if_neg (fun h => hc h.2), if_pos ha, if_neg (fun h => hc (h2.mp h))]
  · rw [if_neg (fun h => ha (h1.mp h.1)), if_neg ha]
end Formalism.L2.Col
