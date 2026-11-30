-- Prove2me | solution 1 for GlobalTheory.NTr.normTrace_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:30:24.504456+00:00
-- url     : https://prove2.me/submissions/de5354b2-f055-4d3c-9082-f7658852d1fe

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Theorems.hex_dd.hex_70.Thm_GlobalTheory_NTr_zt_prim
import Theorems.hex_a9.hex_de.Thm_GlobalTheory_NTr_zt_pow
import Theorems.hex_87.hex_d2.Thm_GlobalTheory_NTr_exists_aut
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_NTr_trace_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.NTr
open Classical
namespace GlobalTheory.NTr
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (p : ℕ) [Fact p.Prime] (L m : ℕ), 1 ≤ m → m ≤ L → ∀ F : Ω, InZl ε p L F → ∃ F' : Ω, IsNT ε p L m F F' ∧ InZl ε p m F' ∧ ∀ F'' : Ω, IsNT ε p L m F F'' → F'' = F' := by
  intro Ω _ _ _ ε p hpf L m hm1 hm F hF
  have hp : p.Prime := hpf.out
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have hζ := zt_prim ε p L hp.pos
  have hpow := zt_pow ε p L m hp.pos hm
  have hcop : ∀ a : (ZMod (p ^ L))ˣ, ((a : ZMod (p ^ L)).val).Coprime (p ^ L) := fun a => ZMod.val_coe_unit_coprime a
  choose τ hτ using fun a : (ZMod (p ^ L))ˣ => exists_aut (zt ε p L) (p ^ L) (pow_pos hp.pos _) hζ _ (hcop a)
  obtain ⟨D, hD, hDF⟩ := hF
  have hD0 : (D : Ω) ≠ 0 := by
    have : D ≠ 0 := by rintro rfl; exact hD (dvd_zero p)
    exact_mod_cast this
  have hpN : (p : Ω) ^ (L - m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨z, hz, hT⟩ := trace_closure p L m hm1 hm (zt ε p L) hζ τ hτ _ hDF
  rw [hpow] at hz
  simp only [map_mul, map_natCast, ← Finset.mul_sum] at hT
  have hsum : ∀ σ : (ZMod (p ^ L))ˣ → (Ω ≃ₐ[ℚ] Ω), (∀ a, σ a (zt ε p L) = zt ε p L ^ (a : ZMod (p ^ L)).val) →
      ∀ a, σ a F = τ a F := by
    intro σ hσ a
    have hagree : Set.EqOn ((σ a : Ω ≃+* Ω) : Ω →+* Ω) ((τ a : Ω ≃+* Ω) : Ω →+* Ω) (Subring.closure {zt ε p L}) := by
      apply RingHom.eqOn_set_closure
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      show σ a (zt ε p L) = τ a (zt ε p L)
      rw [hσ, hτ]
    have h2 : σ a ((D : Ω) * F) = τ a ((D : Ω) * F) := hagree hDF
    rw [map_mul, map_mul, map_natCast, map_natCast] at h2
    exact mul_left_cancel₀ hD0 h2
  have hE : (p : Ω) ^ (L - m) * (z / D) = ∑ a ∈ Finset.univ.filter (fun a : (ZMod (p ^ L))ˣ => (a : ZMod (p ^ L)).val ≡ 1 [MOD p ^ m]), τ a F := by
    rw [← mul_div_assoc, ← hT, mul_div_cancel_left₀ _ hD0]
  refine ⟨z / D, ⟨τ, hτ, hE⟩, ⟨D, hD, ?_⟩, ?_⟩
  · have : (D : Ω) * (z / D) = z := by field_simp
    rw [this]; exact hz
  · rintro F'' ⟨σ, hσ, hF''⟩
    rw [Finset.sum_congr rfl (fun a _ => hsum σ hσ a), ← hE] at hF''
    exact mul_left_cancel₀ hpN hF''
end GlobalTheory.NTr
