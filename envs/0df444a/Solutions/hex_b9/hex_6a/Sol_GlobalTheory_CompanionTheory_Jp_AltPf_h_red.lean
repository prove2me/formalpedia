-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.h_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:41:34.323156+00:00
-- url     : https://prove2.me/submissions/dde89d35-28ac-4179-a2e6-e7e48f619c46

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_af.hex_7b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_map_nU
import Theorems.hex_34.hex_82.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_key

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
theorem _root_.solution (hIw : JpIw) (hHgt : JpHgt) [Fintype (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) {nv : Lˣ →* ℝ≥0} (hnv : NvOK (O := O) nv w)
    {h : GL (Ix n) L → ℝ≥0} (hh : IsHgt (O := O) nv h) {ℓ : IsLocalRing.ResidueField O → O}
    (hℓ : ∀ a, IsLocalRing.residue O (ℓ a) = a) (κ : GL (Ix n) O)
    (hb : GL (Ix n) (IsLocalRing.ResidueField O)) (hr : IsRed (O := O) w κ hb)
    (Y : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField O)) :
    h (inL κ * nU ((w⁻¹ : Lˣ).1 • liftM (L := L) ℓ Y)) *
        (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD hb) =
      (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD (hb * nU Y)) := by
  obtain ⟨a, d, b, κ', e, rfl⟩ := hr
  have key := h_key hIw hHgt hϖ hw hnv hh κ κ' a d b e (Y.map ℓ)
  have hY : (Y.map ℓ).map (IsLocalRing.residue O) = Y := by
    ext i j
    simp [hℓ]
  have hres : resK (κ' * nU (Y.map ℓ)) = resK κ' * nU Y := by
    rw [map_mul, map_nU, hY]
  rw [hres] at key
  exact key
end GlobalTheory.CompanionTheory.Jp.AltPf
