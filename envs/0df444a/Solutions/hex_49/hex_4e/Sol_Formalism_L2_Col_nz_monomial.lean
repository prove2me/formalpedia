-- Prove2me | solution 1 for Formalism.L2.Col.nz_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:55.690213+00:00
-- url     : https://prove2.me/submissions/7a207f53-69ee-409f-91d7-b2e5a1c844cf

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_19.Thm_Formalism_L2_Col_nz_mono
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    (G : Matrix (Fin n) (Fin n) (𝓞 E))
    (hU : ∀ j k, ∑ i, star (algebraMap (𝓞 E) E (G i j)) * algebraMap (𝓞 E) E (G i k) = if j = k then 1 else 0) :
    ∃ s : Equiv.Perm (Fin n), (∀ j, star ((G (s j) j : 𝓞 E) : E) * ((G (s j) j : 𝓞 E) : E) = 1) ∧
      ∀ i j, i ≠ s j → G i j = 0 := by
  have h1 : ∀ j, ∃ i, star ((G i j : 𝓞 E) : E) * ((G i j : 𝓞 E) : E) = 1 ∧ ∀ i', i' ≠ i → G i' j = 0 := fun j =>
    nz_mono hconj (fun i => G i j) (by
      have := hU j j
      rw [if_pos rfl] at this
      exact this)
  choose s0 hs1 hs2 using h1
  have hinj : Function.Injective s0 := by
    intro j k hjk
    by_contra hne
    have h2 := hU j k
    rw [if_neg hne, Finset.sum_eq_single (s0 j)] at h2
    · have h3 : algebraMap (𝓞 E) E (G (s0 j) j) ≠ 0 := by
        intro h0
        have := hs1 j
        change star (algebraMap (𝓞 E) E (G (s0 j) j)) * algebraMap (𝓞 E) E (G (s0 j) j) = 1 at this
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      have h4 : algebraMap (𝓞 E) E (G (s0 j) k) ≠ 0 := by
        intro h0
        have := hs1 k
        rw [← hjk] at this
        change star (algebraMap (𝓞 E) E (G (s0 j) k)) * algebraMap (𝓞 E) E (G (s0 j) k) = 1 at this
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      exact mul_ne_zero (star_ne_zero.mpr h3) h4 h2
    · intro i _ hi
      rw [hs2 j i hi, map_zero, star_zero, zero_mul]
    · simp
  exact ⟨Equiv.ofBijective s0 (Finite.injective_iff_bijective.mp hinj), hs1, fun i j hij => hs2 j i hij⟩
end Formalism.L2.Col
