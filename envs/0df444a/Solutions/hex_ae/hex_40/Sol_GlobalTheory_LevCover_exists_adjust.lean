-- Prove2me | solution 1 for GlobalTheory.LevCover.exists_adjust
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:42.03536+00:00
-- url     : https://prove2.me/submissions/7598d0ec-a4d1-4dfe-87be-000993023d95

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_b3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsoDifferBySimilitude
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCoprimeZpow
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_9d.hex_2d.Thm_GlobalTheory_LevCover_modN_of_mem_both
import Theorems.hex_4b.hex_de.Thm_GlobalTheory_LevCover_zeta_pow_div
import Theorems.hex_5e.hex_f8.Thm_GlobalTheory_LevCover_exists_coprime_zpow
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LevelTwist.twist_ev



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
namespace GlobalTheory.LevCover
theorem _root_.solution
    (hν : ∀ (g : Sim D) (n m : ℕ), 0 < n → 0 < m → (n : ℤ) ∣ g.ν (n * m) - g.ν n ∧ IsCoprime (g.ν n) (n : ℤ))
    (l : Level H) (N : ℕ)
    (hM : ∀ ν : ℤ, 0 < N → IsCoprime ν (N : ℤ) → (l.A : ℤ) ∣ ν - 1 → ∃ g : Sim D, (N : ℤ) ∣ g.ν N - ν ∧
      (l.A : ℤ) ∣ g.ν l.A - 1 ∧ (∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) ∧
      ∀ a, D.ModN l.A (g.f l.A a - a))
    (I : TateIso D k Q act e) (hN : 0 < N) (hA : l.A ∣ N) {ξ : kˣ} (hξ : IsPrimitiveRoot ξ N)
    (h : ξ ^ (N / l.A) = I.ζ l.A) :
    ∃ I' : TateIso D k Q act e, I'.ζ N = ξ ∧ (∀ a, I'.ev l.A a = I.ev l.A a) ∧
      ∀ a ∈ Mc l • (⊤ : Submodule (𝓞 E) D.La), I'.ev l.M a = I.ev l.M a := by
  obtain ⟨ν, hνc, hξν⟩ := exists_coprime_zpow hN (I.ζ_prim N hN) hξ
  have hA0 := l.A_pos
  have h1 : I.ζ l.A ^ ν = I.ζ l.A := by
    calc I.ζ l.A ^ ν = ((I.ζ N) ^ (N / l.A)) ^ ν := by rw [zeta_pow_div I hN hA]
      _ = ((I.ζ N) ^ ν) ^ (N / l.A) := by simp only [← zpow_natCast, ← zpow_mul, mul_comm]
      _ = I.ζ l.A := by rw [← hξν, h]
  have hA1 : (l.A : ℤ) ∣ ν - 1 := by
    refine ((I.ζ_prim l.A hA0).zpow_eq_one_iff_dvd _).1 ?_
    rw [zpow_sub, zpow_one, h1, mul_inv_cancel]
  obtain ⟨g, hgN, -, hgM, hgA⟩ := hM ν hN hνc hA1
  refine ⟨LevelTwist.twist I g (hν g), ?_, fun a => ?_, fun a ha => ?_⟩
  · rw [LevelTwist.twist_ζ, hξν]
    exact LevelTwist.zeta_zpow_congr I hN hgN
  · rw [LevelTwist.twist_ev]
    exact LevelTwist.ev_congr I hA0 (hgA a)
  · rw [LevelTwist.twist_ev]
    refine LevelTwist.ev_congr I (M_pos l) (modN_of_mem_both l (hgM a) ?_)
    exact Submodule.sub_mem _ (LevelTwist.map_mem_smul_top _ _ ha) ha
end GlobalTheory.LevCover
