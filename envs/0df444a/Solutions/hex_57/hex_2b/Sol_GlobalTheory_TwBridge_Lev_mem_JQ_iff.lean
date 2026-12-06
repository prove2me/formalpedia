-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.mem_JQ_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:20.175487+00:00
-- url     : https://prove2.me/submissions/25b6b76a-9609-4efb-b771-4e9527b58a67

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_b1.hex_e6.Thm_GlobalTheory_StabRef_intAt_sum
import Theorems.hex_0d.hex_1f.Thm_GlobalTheory_StabRef_intAt_zero
import Theorems.hex_ae.hex_28.Thm_GlobalTheory_StabRef_mem_sclLat
import Theorems.hex_87.hex_25.Thm_GlobalTheory_TwBridge_Lev_apply_sum
import Theorems.hex_77.hex_9e.Thm_GlobalTheory_TwBridge_Lev_stdAt_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem mem_stabL_iff {N : ℕ} (L : Submodule (𝓞 E) (Sp E N)) (κ : Sp E N ≃ₗ[E] Sp E N) :
    κ ∈ stabL E N L ↔ (∀ v ∈ L, κ v ∈ L) ∧ ∀ v ∈ L, κ⁻¹ v ∈ L := by
  refine ⟨fun h => ⟨fun v hv => (h v).2 hv, fun v hv => ((inv_mem h : κ⁻¹ ∈ stabL E N L) v).2 hv⟩, fun h v => ⟨fun hv => ?_, h.1 v⟩⟩
  have := h.2 _ hv
  rwa [show κ⁻¹ (κ v) = v from LinearEquiv.symm_apply_apply κ v] at this
end Lat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem map_sclLat_iff (hq0 : (q : E) ≠ 0) {N : ℕ} (ex : ℕ → ℤ) (κ : Sp E N ≃ₗ[E] Sp E N) :
    (∀ v ∈ LocE.sclLat P q N ex, κ v ∈ LocE.sclLat P q N ex) ↔
      ∀ l l' : Fin N, IntAt P (κ (Pi.single l' 1) l * (q : E) ^ (ex l'.1 - ex l.1)) := by
  constructor
  · intro h l l'
    have h1 := h (((q : E) ^ ex l'.1) • (Pi.single l' (1 : E) : Sp E N)) (by
      rw [StabRef.mem_sclLat]
      intro l
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases h : l = l'
      · subst h
        rw [Pi.single_eq_same, mul_one, inv_mul_cancel₀ (zpow_ne_zero _ hq0)]
        simpa using IntAt.coe P 1
      · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
        exact StabRef.intAt_zero)
    have h2 := (StabRef.mem_sclLat _ _).1 h1 l
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h2
    convert h2 using 1
    rw [zpow_sub₀ hq0]
    ring
  · intro hκ v hv
    rw [StabRef.mem_sclLat] at hv ⊢
    intro l
    rw [apply_sum κ v l, Finset.mul_sum]
    refine StabRef.intAt_sum _ _ fun l' _ => ?_
    convert (hκ l l').mul (hv l') using 1
    rw [zpow_sub₀ hq0]
    have h1 : (q : E) ^ ex l'.1 ≠ 0 := zpow_ne_zero _ hq0
    field_simp
end Lat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem par_iff (hq0 : (q : E) ≠ 0) (kj n c : ℕ) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    Par P q kj n c κ ↔ (∀ v ∈ stdAt E (n + c) P, κ v ∈ stdAt E (n + c) P) ∧
      ∀ v ∈ LocE.parL P q kj n c, κ v ∈ LocE.parL P q kj n c := by
  rw [stdAt_eq (q := q), LocE.parL, map_sclLat_iff hq0, map_sclLat_iff hq0, Par]
  simp only [Pi.zero_apply, sub_self, zpow_zero, mul_one]
  refine and_congr_right fun h => ⟨fun h' l l' => ?_, fun h' l l' h1 h2 => ?_⟩
  · split_ifs with h1 h2 h2
    · simpa using h l l'
    · simpa using (h l l').mul (IntAt.coe P (q : 𝓞 E))
    · simpa [div_eq_mul_inv] using h' l l' h2 h1
    · simpa using h l l'
  · have := h' l l'
    rw [if_pos h1, if_neg h2] at this
    simpa [div_eq_mul_inv] using this
end Lat
end GlobalTheory.TwBridge.Lev
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem solution [StarRing E] (hq0 : (q : E) ≠ 0) (kj n c : ℕ) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    κ ∈ LocE.JQ P q kj n c ↔ Par P q kj n c κ ∧ Par P q kj n c κ⁻¹ := by
  rw [LocE.JQ, Subgroup.mem_inf, mem_stabL_iff, mem_stabL_iff, par_iff hq0, par_iff hq0]
  tauto
