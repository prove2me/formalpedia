-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.qK_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:24:49.906285+00:00
-- url     : https://prove2.me/submissions/e47b65ee-a677-4d98-ab28-e2951d7bc148

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_fe.hex_c2.Thm_Formalism_L2_LocGap_Gal_finiteDimensional_Q0_alt
import Theorems.hex_35.hex_74.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_mem_resK_iff
import Theorems.hex_7e.hex_88.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_qK_eq_pow
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff
import Theorems.hex_1f.hex_75.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_resK_iff
import Theorems.hex_7e.hex_bf.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_eq_pow
import Theorems.hex_d1.hex_fb.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_residue_eq_iff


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
theorem _root_.solution : LocalClassField.qK l (Q0 l) = l := by
  obtain ⟨f, hf, hq⟩ := LocalClassField.qK_eq_pow l (Q0 l) finiteDimensional_Q0_alt
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hle : LocalClassField.qK l (Q0 l) ≤ l := by
    have hs : Function.Surjective (fun n : Fin l =>
        (⟨((n : ℕ) : LocalClassField.kbar l), natCast_mem _ _⟩ : LocalClassField.resK l (Q0 l))) := by
      rintro ⟨c, hc⟩
      obtain ⟨x, hx, rfl⟩ := (LocalClassField.mem_resK_iff l (Q0 l) c).1 hc
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hx
      have ha1 : ‖a‖ ≤ 1 := by
        rw [← PadicAlgCl.norm_extends, show ((a : ℚ_[l]) : Om l) = (x : Om l) from ha]
        exact LocalClassField.mem_Obar_iff.1 x.2
      set A : ℤ_[l] := ⟨a, ha1⟩ with hA
      obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range A
      refine ⟨⟨n, hn⟩, Subtype.ext ?_⟩
      change ((n : ℕ) : LocalClassField.kbar l) = _
      rw [← map_natCast (IsLocalRing.residue (LocalClassField.Obar l)) n, eq_comm, LocalClassField.residue_eq_iff]
      have h2 : ‖A - (n : ℤ_[l])‖ < 1 := by
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.not_isUnit_iff] at hmem
      have h3 : ((x : LocalClassField.Obar l) : Om l) - (((n : ℕ) : LocalClassField.Obar l) : Om l)
          = algebraMap ℚ_[l] (Om l) (a - (n : ℚ_[l])) := by
        rw [map_sub, ha, map_natCast]
        rfl
      rw [h3]
      have h4 := PadicAlgCl.norm_extends (p := l) (a - (n : ℚ_[l]))
      rw [show ((a - (n : ℚ_[l]) : ℚ_[l]) : Om l) = algebraMap ℚ_[l] (Om l) (a - (n : ℚ_[l])) from rfl] at h4
      rw [h4]
      rw [PadicInt.norm_def] at h2
      push_cast at h2
      exact h2
    have := Nat.card_le_card_of_surjective _ hs
    exact this.trans_eq ((Nat.card_eq_fintype_card (α := Fin l)).trans (Fintype.card_fin l))
  rw [hq] at hle ⊢
  have : f ≤ 1 := by
    by_contra hcon
    have h2 : l ^ 2 ≤ l ^ f := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hf1 : f = 1 := by omega
  rw [hf1, pow_one]
end Formalism.L2.LocGap.Gal
