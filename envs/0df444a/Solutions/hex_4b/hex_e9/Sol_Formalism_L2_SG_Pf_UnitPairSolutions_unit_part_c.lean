-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnitPairSolutions.unit_part_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:09.496742+00:00
-- url     : https://prove2.me/submissions/b6babc8b-9c6a-4f6b-8120-f79dcc9d4bf7

import Mathlib
import Definitions.hex_08.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_InPOfMemPow
import Definitions.hex_8a.hex_ef.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_StarAlgebraMap
import Definitions.hex_a9.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SmulMemLocFOfSP
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_46.hex_8d.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mem_SP
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_8f.hex_09.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_e5.hex_3f.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_mem_pow_iff
import Theorems.hex_09.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_mul_notMem
import Theorems.hex_8c.hex_14.Thm_Formalism_L2_SG_Pf_G1_mem_pow_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero


section
open NumberField Module
noncomputable section
namespace Formalism.L2.SG.Pf.UnitPairSolutions
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.HermitianLattices.Ext.L3.HU Formalism.L2.SG.Pf.GluingBases
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
private theorem mem_pow_vF_of_ne_zero {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {a : 𝓞 F} (ha : a ≠ 0) :
    a ∈ 𝔭 ^ vF 𝔭 a ∧ a ∉ 𝔭 ^ (vF 𝔭 a + 1) := by
  have hex : ∃ j, a ∉ 𝔭 ^ j := by
    by_contra h
    push_neg at h
    have hi : a ∈ ⨅ i : ℕ, 𝔭 ^ i := (Submodule.mem_iInf _).mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain 𝔭 h𝔭.ne_top] at hi
    exact ha ((Submodule.mem_bot _).mp hi)
  obtain ⟨j, hj⟩ := hex
  have hbdd : BddAbove {e : ℕ | a ∈ 𝔭 ^ e} := by
    refine ⟨j, fun e he => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact hj (Ideal.pow_le_pow_right hlt.le he)
  refine ⟨Nat.sSup_mem ⟨0, by simp⟩ hbdd, fun h => ?_⟩
  have hc := le_csSup hbdd (show vF 𝔭 a + 1 ∈ {e : ℕ | a ∈ 𝔭 ^ e} from h)
  change vF 𝔭 a + 1 ≤ vF 𝔭 a at hc
  omega
private theorem exists_unit_mul_pow_eq_pow_mul_of_isUnif0 {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {π s₀ : 𝓞 F}
    (hu : IsUnif0 𝔭 π s₀) {n : ℕ} {C : 𝓞 F} (hC : C ∈ 𝔭 ^ n) (hC' : C ∉ 𝔭 ^ (n + 1)) :
    ∃ b ∉ 𝔭, b * π ^ n = s₀ ^ n * C := by
  have hle : Ideal.span {s₀ ^ n} * 𝔭 ^ n ≤ Ideal.span {π ^ n} := by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← mul_pow]
    exact Ideal.pow_right_mono hu.le _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
    (hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hC))
  refine ⟨b, fun hb𝔭 => ?_, hb⟩
  have hne : 𝔭 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨π, hu.mem, hu.ne_zero⟩
  have h1 : s₀ ^ n * C ∈ 𝔭 ^ (0 + n + 1) := by
    rw [← hb, zero_add, pow_succ, mul_comm b]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu.mem _) hb𝔭
  refine idealPowerSpanBounds.mul_notMem h𝔭.isPrime hne ?_ hC' h1
  rw [zero_add, pow_one]
  exact fun h => hu.s_notMem (h𝔭.isPrime.mem_of_pow_mem _ h)
section Vec
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Vec
end Formalism.L2.SG.Pf.UnitPairSolutions
end
end

set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnitPairSolutions
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.HermitianLattices.Ext.L3.HU Formalism.L2.SG.Pf.GluingBases
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
namespace Formalism.L2.SG.Pf.UnitPairSolutions
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal)
    {π s₀ : 𝓞 F} (hu : IsUnif0 𝔭 π s₀) {a : 𝓞 F} (ha : a ≠ 0) (he : vF 𝔭 a ≠ 0) {c : F}
    (hac : InP 𝔭 (2 * vF 𝔭 a) (algebraMap F K ((a : F) + c))) :
    algebraMap F K c ≠ 0 ∧ (algebraMap F K c)⁻¹ * algebraMap F K (π : F) ^ vF 𝔭 a ∈ SP K 𝔭 := by
  haveI := h𝔭.isPrime
  obtain ⟨hmem, hnot⟩ := mem_pow_vF_of_ne_zero h𝔭 ha
  have hne : 𝔭 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨π, hu.mem, hu.ne_zero⟩
  obtain ⟨t, ht, z, hz, hzeq⟩ := hac
  have hint : IsIntegral ℤ ((t : F) * ((a : F) + c)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective]
    have hzK : IsScalarTower.toAlgHom ℤ F K ((t : F) * ((a : F) + c)) = algebraMap (𝓞 K) K z := by
      rw [IsScalarTower.coe_toAlgHom', hzeq, map_mul]
      rfl
    rw [hzK]
    exact RingOfIntegers.isIntegral_coe z
  obtain ⟨y, hyF⟩ : ∃ y : 𝓞 F, (y : F) = (t : F) * ((a : F) + c) := ⟨⟨_, hint⟩, rfl⟩
  have hyz : algebraMap (𝓞 F) (𝓞 K) y = z := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [hzeq]
    show algebraMap F K (y : F) = _
    rw [hyF, map_mul]
    rfl
  have hy2 : y ∈ 𝔭 ^ (2 * vF 𝔭 a) := (idealPowerSpanBounds.mem_pow_iff (K := K) _ _ _).mp (hyz ▸ hz)
  have hy1 : y ∈ 𝔭 ^ (vF 𝔭 a + 1) := Ideal.pow_le_pow_right (by omega) hy2
  obtain ⟨C, hCdef⟩ : ∃ C : 𝓞 F, C = y - t * a := ⟨_, rfl⟩
  have hCF : (C : F) = (t : F) * c := by
    rw [hCdef]
    push_cast
    linear_combination hyF
  have hC1 : C ∈ 𝔭 ^ vF 𝔭 a := by
    rw [hCdef]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) hy2) (Ideal.mul_mem_left _ _ hmem)
  have hta : t * a ∉ 𝔭 ^ (0 + vF 𝔭 a + 1) :=
    idealPowerSpanBounds.mul_notMem h𝔭.isPrime hne (by rw [zero_add, pow_one]; exact ht) hnot
  have hC2 : C ∉ 𝔭 ^ (vF 𝔭 a + 1) := by
    intro h
    apply hta
    rw [zero_add]
    have hta' : t * a = y - C := by rw [hCdef]; ring
    rw [hta']
    exact Ideal.sub_mem _ hy1 h
  obtain ⟨b, hb, hbC⟩ := exists_unit_mul_pow_eq_pow_mul_of_isUnif0 h𝔭 hu hC1 hC2
  have hC0 : C ≠ 0 := fun h => hC2 (h ▸ Submodule.zero_mem _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : (C : F) = 0 := by rw [hCF, mul_zero]
    exact hC0 (by exact_mod_cast h0)
  have hcK : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  refine ⟨hcK, mem_SP.mpr ⟨b, hb, algebraMap (𝓞 F) (𝓞 K) (t * s₀ ^ vF 𝔭 a), ?_⟩⟩
  show algebraMap F K ((t * s₀ ^ vF 𝔭 a : 𝓞 F) : F) =
    algebraMap F K (b : F) * ((algebraMap F K c)⁻¹ * algebraMap F K (π : F) ^ vF 𝔭 a)
  have h2 := congrArg (fun x : 𝓞 F => (x : F)) hbC
  push_cast at h2
  have h3 : (b : F) * (π : F) ^ vF 𝔭 a = (s₀ : F) ^ vF 𝔭 a * ((t : F) * c) := by
    rw [← hCF]
    exact_mod_cast h2
  have hbK : algebraMap F K (b : F) * algebraMap F K (π : F) ^ vF 𝔭 a =
      algebraMap F K (s₀ : F) ^ vF 𝔭 a * (algebraMap F K (t : F) * algebraMap F K c) := by
    have h4 := congrArg (algebraMap F K) h3
    simpa [map_mul, map_pow] using h4
  have hc : ((t * s₀ ^ vF 𝔭 a : 𝓞 F) : F) = (t : F) * (s₀ : F) ^ vF 𝔭 a := by simp
  rw [hc, map_mul, map_pow, ← mul_assoc, mul_comm (algebraMap F K (b : F)), mul_assoc, hbK]
  field_simp
end Formalism.L2.SG.Pf.UnitPairSolutions
