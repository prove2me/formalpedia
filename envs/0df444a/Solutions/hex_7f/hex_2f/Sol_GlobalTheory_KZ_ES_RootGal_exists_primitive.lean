-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:20.412978+00:00
-- url     : https://prove2.me/submissions/607bdfea-b9b8-4e04-a78e-11397583148a

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_52.hex_8b.Thm_GlobalTheory_KZ_ES_RootGal_exists_adjoin_eq_of_natDegree_le
import Theorems.hex_2b.hex_3f.Thm_GlobalTheory_KZ_ES_RootGal_mem_levF
import Theorems.hex_8a.hex_6c.Thm_GlobalTheory_KZ_ES_RootGal_charZero_levF
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_KZ_ES_RootGal_exists_orbit_poly
import Theorems.hex_fb.hex_48.Thm_GlobalTheory_KZ_ES_CongruenceDescent_Gamma_le_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) (M₀ M : ℕ) (hM : 0 < M) (hd : M₀ ∣ M) :
    ∃ f₀, Lev X M f₀ ∧ ∀ f, Lev X M f → algebraMap X.K (AlgebraicClosure X.K) f ∈
      (levF X M₀)⟮algebraMap X.K (AlgebraicClosure X.K) f₀⟯ := by
  obtain ⟨B, hB⟩ := exists_orbit_poly X M₀ M hM
  have hle : levF X M₀ ≤ levF X M := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := (mem_levF X M₀ y).1 hy
    exact (mem_levF X M _).2 ⟨f, fun γ hγ => hf γ (CongruenceDescent.Gamma_le_of_dvd hd hγ), rfl⟩
  haveI := charZero_levF X M₀
  obtain ⟨θ, hθ, h⟩ := exists_adjoin_eq_of_natDegree_le (extendScalars hle) (B * 1) (by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := (mem_levF X M y).1 hy
    obtain ⟨Q, hQ, hdeg, hroot⟩ := hB 1 one_pos f hf
    have h0 := (hroot (algebraMap X.K (AlgebraicClosure X.K) f)).2
      ⟨1, Subgroup.one_mem _, by rw [pow_one, map_one, X.sl_one]⟩
    exact ⟨⟨Q, hQ, h0⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) hQ.ne_zero).trans hdeg⟩)
  obtain ⟨f₀, hf₀, rfl⟩ := (mem_levF X M θ).1 hθ
  exact ⟨f₀, hf₀, fun f hf => h ((mem_levF X M _).2 ⟨f, hf, rfl⟩)⟩
end GlobalTheory.KZ.ES.RootGal
