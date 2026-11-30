-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:06:17.323434+00:00
-- url     : https://prove2.me/submissions/7c368a86-c7d1-43c4-9f44-7517cd9868eb

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_fc.hex_5a.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_exists_conj_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution {ϖ : O} {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) (y : Matrix (Fin n) (Fin n) O)
    (γ : GL (Ix n) O) (hγ : γ ∈ Gam2 (n := n) ϖ) :
    ∃ γ' : GL (Ix n) O, (inL γ' : GL (Ix n) L) =
      (nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)))⁻¹ * inL γ *
        nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) := by
  obtain ⟨B, hB⟩ := exists_conj_mat (L := L) hw y γ hγ
  obtain ⟨B', hB'⟩ := exists_conj_mat (L := L) hw y γ⁻¹ (inv_mem hγ)
  have inj : Function.Injective ((algebraMap O L).mapMatrix (m := Ix n)) :=
    Matrix.map_injective (IsFractionRing.injective O L)
  refine ⟨⟨B, B', inj ?_, inj ?_⟩, Units.ext hB⟩
  · rw [map_mul, hB, hB', ← Units.val_mul, map_one, map_inv]
    have : ∀ X g : GL (Ix n) L, X⁻¹ * g * X * (X⁻¹ * g⁻¹ * X) = 1 := fun X g => by group
    rw [this]
    rfl
  · rw [map_mul, hB, hB', ← Units.val_mul, map_one, map_inv]
    have : ∀ X g : GL (Ix n) L, X⁻¹ * g⁻¹ * X * (X⁻¹ * g * X) = 1 := fun X g => by group
    rw [this]
    rfl
end GlobalTheory.CompanionTheory.Jp.AltPf
