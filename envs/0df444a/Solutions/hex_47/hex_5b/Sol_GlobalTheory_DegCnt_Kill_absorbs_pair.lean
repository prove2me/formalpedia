-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.absorbs_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:18.724149+00:00
-- url     : https://prove2.me/submissions/7795aac9-4a1f-4ebd-be5a-c1ca9643bf07

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Theorems.hex_8d.hex_3c.Thm_GlobalTheory_DegCnt_Kill_Dl_eq
import Theorems.hex_90.hex_30.Thm_GlobalTheory_DegCnt_Kill_unit_ne
import Theorems.hex_d6.hex_13.Thm_GlobalTheory_DegCnt_Kill_unit_sq
import Theorems.hex_be.hex_e8.Thm_P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74
import Theorems.hex_0b.hex_25.Thm_GlobalTheory_DegCnt_Kill_sum_block
import Theorems.hex_f9.hex_c4.Thm_GlobalTheory_DegCnt_Kill_mem_one_of_pow
import Theorems.hex_f1.hex_29.Thm_GlobalTheory_DegCnt_BlockMinor_exists_block
import Theorems.hex_72.hex_53.Thm_GlobalTheory_DegCnt_FrameCramer_cramer
import Theorems.hex_c1.hex_c6.Thm_GlobalTheory_DegCnt_IdealPow_mem_of_forall
import Theorems.hex_5d.hex_58.Thm_GlobalTheory_DegCnt_IdealPow_mul_mem
import Theorems.hex_f1.hex_6e.Thm_GlobalTheory_DegCnt_IdealPow_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (N : NF H r) {Λ : Submodule (𝓞 K) V}
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K)) (hF : IsFrame N.F Λ N.aa) (hF' : IsFrame N.F' Λ N.aa)
    {𝔠 : Ideal (𝓞 K)}
    (hD : ∀ (l : ℕ) (hl : l ≤ r + 1), l ≤ N.j → Dl N.F N.F' l hl ≠ 0 → ∀ x ∈ 𝔠,
      ∀ y ∈ ipow N.𝔡 (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)),
        (x : K) * y / Dl N.F N.F' l hl ∈ (1 : Submodule (𝓞 K) K) ∧
        (x : K) * y / star (Dl N.F N.F' l hl) ∈ (1 : Submodule (𝓞 K) K))
    (a b : Fin r) (ha : a.val < N.j) (hb : b.val < N.j) :
    Absorbs N.𝔡 𝔠 (-((r : ℤ) - a.val) + -((r : ℤ) - b.val)) (H.B (N.F.e a.castSucc) (N.F'.e b.castSucc)) := by
  intro h0 γ hγ
  obtain ⟨l, s, t, ε, h1, h2, h3, h4, h5, h6⟩ := exists_block N.w.blocks a (by rw [N.w.size]; exact ha)
  rw [N.w.size] at h3
  rw [pair' N a b ha hb, h4] at h0 ⊢
  have hab : a.val + b.val + 1 = l + (l + s) := by
    by_contra hc
    exact h0 (by rw [if_neg hc, zero_mul])
  rw [if_pos hab] at h0 ⊢
  obtain ⟨ε₁, e1⟩ := Dl_eq N l (by omega)
  obtain ⟨ε₂, e2⟩ := Dl_eq N (l + s) h3
  have n1 := e1 ▸ mul_ne_zero (unit_ne (K := K) ε₁) h5
  have n2 := e2 ▸ mul_ne_zero (unit_ne (K := K) ε₂)
    (h6 ▸ mul_ne_zero (mul_ne_zero (unit_ne (K := K) ε) (pow_ne_zero s t.ne_zero)) h5)
  have m1 := mem_of_forall N.𝔡_ne (neg_add_cancel _) (x := (γ : K) / Dl N.F N.F' l _)
    fun y hy => by rw [div_mul_eq_mul_div]; exact (hD l _ (by omega) n1 γ hγ y hy).1
  have m2 := mem_of_forall N.𝔡_ne (neg_add_cancel _) (x := (γ : K) / Dl N.F N.F' (l + s) _)
    fun y hy => by rw [div_mul_eq_mul_div]; exact (hD (l + s) _ h3 n2 γ hγ y hy).1
  have hab' : (a.val : ℤ) + b.val + 1 = l + (l + s) := by exact_mod_cast hab
  have hsum := sum_block r l s
  set g := (t : K) * ((N.sgn ⟨b, hb⟩ : ℤ) : K) with hg
  set η : ℤˣ := ε₂ * ε * ε₁ * N.sgn ⟨b, hb⟩ ^ s with hη
  have e3 : Dl N.F N.F' (l + s) ((h3.trans N.j_le).trans (Nat.le_succ r)) = ((η : ℤ) : K) * g ^ s *
      Dl N.F N.F' l (((Nat.le_add_right l s).trans (h3.trans N.j_le)).trans (Nat.le_succ r)) := by
    rw [e1, e2, h6, hη, hg]
    have q1 := unit_sq (K := K) ε₁
    have q2 : ((N.sgn ⟨b, hb⟩ : ℤ) : K) ^ s * ((N.sgn ⟨b, hb⟩ : ℤ) : K) ^ s = 1 := by
      rw [← mul_pow, unit_sq, one_pow]
    push_cast
    rw [mul_pow]
    linear_combination (-(((ε₂ : ℤ) : K) * ((ε : ℤ) : K) * (t : K) ^ s * minor N.w.blocks l)) * q1 -
      (((ε₂ : ℤ) : K) * ((ε : ℤ) : K) * (t : K) ^ s * minor N.w.blocks l * ((ε₁ : ℤ) : K) * ((ε₁ : ℤ) : K)) * q2
  have q := unit_sq (K := K) η
  have qn := unit_ne (K := K) η
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have := (cramer N.F N.F' Λ hint N.𝔡_ne N.𝔡_star hF.1 hF'.1 (h3.trans N.j_le)
      (mul_mem N.𝔡_ne (by rw [hsum]; linear_combination (s : ℤ) * hab') m1 (pow_mem N.𝔡_ne hu s))).1
    rw [mul_assoc]
    refine mem_one_of_pow γ (s := s) (by omega) η this ?_
    rw [e3]
    field_simp
    linear_combination (-((γ : K) * (u * g) ^ s)) * q
  · have := (cramer N.F N.F' Λ hint N.𝔡_ne N.𝔡_star hF.1 hF'.1 ((Nat.le_add_right l s).trans (h3.trans N.j_le))
      (mul_mem N.𝔡_ne (by rw [hsum]; linear_combination (-s : ℤ) * hab') m2 (pow_mem N.𝔡_ne hu s))).1
    rw [mul_div_assoc]
    refine mem_one_of_pow γ (s := s) (by omega) η this ?_
    rw [e3, div_pow]
    field_simp
end GlobalTheory.DegCnt.Kill
