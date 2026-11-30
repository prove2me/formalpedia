-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.h_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:20.849353+00:00
-- url     : https://prove2.me/submissions/201d00bc-fa4c-496c-9926-44985b6f64c6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_64.hex_ae.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_mul_inL
import Theorems.hex_84.hex_d5.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_exists_conj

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
theorem _root_.solution (hIw : JpIw) {ϖ : O} {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) {nv : Lˣ →* ℝ≥0}
    {h : GL (Ix n) L → ℝ≥0} (hh : IsHgt (O := O) nv h) (y : Matrix (Fin n) (Fin n) O)
    (κ γ : GL (Ix n) O) (hγ : γ ∈ Gam2 (n := n) ϖ) :
    h (inL (κ * γ) * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L))) =
      h (inL κ * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L))) := by
  obtain ⟨γ', hγ'⟩ := exists_conj (L := L) hw y γ hγ
  have : (inL (κ * γ) * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) : GL (Ix n) L) =
      inL κ * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L)) * inL γ' := by
    rw [hγ', map_mul]
    group
  rw [this, h_mul_inL hIw hh]
end GlobalTheory.CompanionTheory.Jp.AltPf
