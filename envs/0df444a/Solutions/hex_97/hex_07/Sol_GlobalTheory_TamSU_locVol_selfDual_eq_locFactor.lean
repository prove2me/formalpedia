-- Prove2me | solution 1 for GlobalTheory.TamSU.locVol_selfDual_eq_locFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:14:30.469167+00:00
-- url     : https://prove2.me/submissions/0b0c5d73-b4e3-4b81-b0ae-47809a289d09

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_7b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountRecursionStatement
import Definitions.hex_4e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrderStatement
import Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactor
import Theorems.hex_62.hex_0d.Thm_GlobalTheory_T_local_count_one_eq_residue_order
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_T_local_count_recursion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamSU
namespace GlobalTheory.TamSU
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ →
    ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      locVol (IsCMField.complexConj E).toAlgHom Gᵀ Λ v = locFactor E r v := by
  intro E _ _ _ r G Λ hr hU hS v
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hq
  have hq0 : q ≠ 0 := by
    rw [hq, Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have hconst : ∀ k, 1 ≤ k →
      (locCount (IsCMField.complexConj E).toAlgHom Gᵀ Λ v k : ℝ) / q ^ (k * (r ^ 2 - 1)) = locFactor E r v := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [GlobalTheory.T.local_count_one_eq_residue_order E r G Λ hr hU hS v, one_mul]
      rfl
    | succ k hk ih =>
      rw [← ih, GlobalTheory.T.local_count_recursion E r G Λ hr hU hS v k hk, Nat.cast_mul, Nat.cast_pow, ← hq, add_mul, one_mul, pow_add]
      field_simp
  unfold locVol
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (hconst k hk).symm
end GlobalTheory.TamSU
