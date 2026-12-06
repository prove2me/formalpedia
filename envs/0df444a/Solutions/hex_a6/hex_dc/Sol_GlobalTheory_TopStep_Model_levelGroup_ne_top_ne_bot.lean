-- Prove2me | solution 1 for GlobalTheory.TopStep.Model.levelGroup_ne_top_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:20:46.237793+00:00
-- url     : https://prove2.me/submissions/4e7541d2-43ee-4839-b71d-ad8c1733256d

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_TopStep_Model_not_intAt_inv_q
import Theorems.hex_7a.hex_9a.Thm_GlobalTheory_TopStep_levelGroup_lastColumn_congruence
import Theorems.hex_b8.hex_87.Thm_GlobalTheory_TopStep_mem_prinCong
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_TopStep_prinCong_anti
import Theorems.hex_92.hex_3f.Thm_GlobalTheory_TopStep_principalCongruence_le_levelGroup
import Theorems.hex_f8.hex_43.Thm_GlobalTheory_TopStep_qOf_mem
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Red
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
end Red
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
variable [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)}
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.TopStep
section Sum
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
end Sum
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep.Model
section Depth
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
private lemma exists_prinCong_not_mem_stdAt {c : ℕ} (hc : 0 < c) :
    ∃ g ∈ prinCong N P c,
      ((qOf P : E) ^ (c + 1))⁻¹ • (g.1 (Pi.single (Br.iL hN) 1) - Pi.single (Br.iL hN) 1) ∉ stdAt E N P := by
  have hq : ((qOf P : ℕ) : E) ≠ 0 := qOf_ne_zero
  have hqc : ((qOf P : ℕ) : 𝓞 E) ^ c ∈ P.asIdeal := Ideal.pow_mem_of_mem _ qOf_mem c hc
  have hs : (1 + ((qOf P : ℕ) : 𝓞 E) ^ c) ∉ P.asIdeal := fun h =>
    one_notMem P (by simpa using P.asIdeal.sub_mem h hqc)
  have ht0 : (1 + (qOf P : E) ^ c) ≠ 0 := by
    have : ((1 + qOf P ^ c : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simpa using this
  have hti : IntAt P (1 + (qOf P : E) ^ c) := by
    simpa using IntAt.coe P (1 + ((qOf P : ℕ) : 𝓞 E) ^ c)
  have hinv : IntAt P (1 + (qOf P : E) ^ c)⁻¹ := by
    unfold IntAt
    refine ⟨1, 1 + ((qOf P : ℕ) : 𝓞 E) ^ c, hs, ?_⟩
    simp only [map_add, map_one, map_pow, map_natCast]
    exact mul_inv_cancel₀ ht0
  obtain ⟨g, hg⟩ : ∃ g : GLint E N P, g.1 = sumE hN 1 (Units.mk0 (1 + (qOf P : E) ^ c) ht0) :=
    ⟨⟨sumE hN 1 (Units.mk0 (1 + (qOf P : E) ^ c) ht0), fun x => by
      rw [mem_stdAt_succ hN, mem_stdAt_succ hN, prH_sumE, sumE_last, Units.val_mk0]
      simp only [LinearEquiv.coe_one, id_eq]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => hti.mul h⟩
      have h' := hinv.mul h
      rwa [inv_mul_cancel_left₀ ht0] at h'⟩, rfl⟩
  refine ⟨g, mem_prinCong.2 fun x hx => ?_, fun h => ?_⟩
  · rw [mem_stdAt_succ hN] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [map_smul, map_sub, hg, prH_sumE]
      simp only [LinearEquiv.coe_one, id_eq, sub_self, smul_zero]
      exact zero_mem _
    · rw [Pi.smul_apply, Pi.sub_apply, hg, sumE_last, Units.val_mk0, smul_eq_mul,
        show (1 + (qOf P : E) ^ c) * x (Br.iL hN) - x (Br.iL hN) = (qOf P : E) ^ c * x (Br.iL hN) by ring,
        inv_mul_cancel_left₀ (pow_ne_zero _ hq)]
      exact hx.2
  · have h2 := ((mem_stdAt_succ hN).1 h).2
    rw [Pi.smul_apply, Pi.sub_apply, hg, sumE_last, Units.val_mk0, Pi.single_eq_same, smul_eq_mul,
      mul_one, add_sub_cancel_left, pow_succ, mul_inv, mul_comm ((qOf P : E) ^ c)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hq), mul_one] at h2
    exact not_intAt_inv_q h2
end Depth
end GlobalTheory.TopStep.Model
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep.Model
section Depth
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
theorem levelGroup_succ_lt {c : ℕ} (hc : 0 < c) : K1 hN l (c + 1) < K1 hN l c := by
  obtain ⟨g, hg, hg'⟩ := exists_prinCong_not_mem_stdAt (E := E) (P := P) hN hc
  have hle : K1 hN l (c + 1) ≤ K1 hN l c := by
    unfold K1
    exact sup_le_sup_left (prinCong_anti (Nat.le_succ c)) _
  refine lt_of_le_of_ne hle fun e => hg' ?_
  have : g ∈ K1 hN l (c + 1) := by
    rw [e]
    exact principalCongruence_le_levelGroup hN l c hg
  exact levelGroup_lastColumn_congruence hN l (c + 1) this
end Depth
end GlobalTheory.TopStep.Model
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
theorem solution {c : ℕ} (hc : 0 < c) : K1 hN l (c + 1) ≠ ⊤ ∧ K1 hN l c ≠ ⊥ := by
  exact ⟨ne_top_of_lt (levelGroup_succ_lt hN l hc), ne_bot_of_gt (levelGroup_succ_lt hN l hc)⟩
