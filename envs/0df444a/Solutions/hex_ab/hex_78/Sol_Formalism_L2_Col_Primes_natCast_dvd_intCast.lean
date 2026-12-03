-- Prove2me | solution 1 for Formalism.L2.Col.Primes.natCast_dvd_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:23:32.268299+00:00
-- url     : https://prove2.me/submissions/f2dd49f6-3f99-44cd-a8fd-d5f114b86840

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d2.hex_38.Def_Formalism_LocalToGlobal_UnitaryNorms_RealCyclotomicTwoPower
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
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
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
attribute [instance] Fields.fieldF Fields.nfF Fields.fieldE Fields.nfE Fields.fieldK Fields.nfK Fields.algFE
  Fields.starE Fields.starK Fields.ftTau Fields.deTau
attribute [instance] Primes.ftWord Primes.deWord
open Formalism.L2.Col.Primes
variable {X : Fields} (Pr : Primes X)
namespace Formalism.L2.Col.Primes
theorem _root_.solution {E : Type} [Field E] [NumberField E] {c : ℕ} {n : ℤ} (h : ((c : ℕ) : 𝓞 E) ∣ ((n : ℤ) : 𝓞 E)) :
    (c : ℤ) ∣ n := by
  classical
  let b := NumberField.RingOfIntegers.basis E
  have hd := map_dvd (Algebra.norm ℤ) h
  have e1 : ((c : ℕ) : 𝓞 E) = algebraMap ℤ (𝓞 E) (c : ℤ) := by simp
  have e2 : ((n : ℤ) : 𝓞 E) = algebraMap ℤ (𝓞 E) n := by simp
  rw [e1, e2, Algebra.norm_algebraMap_of_basis b, Algebra.norm_algebraMap_of_basis b] at hd
  have hpos : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis b]
    exact Module.finrank_pos.ne'
  exact (Int.pow_dvd_pow_iff hpos).1 hd
end Formalism.L2.Col.Primes
