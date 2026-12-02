-- Prove2me | solution 1 for LateralTheory.E.TowerFinPf.claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:04:57.794428+00:00
-- url     : https://prove2.me/submissions/fa3ccdf2-a4c1-4b6a-b9f6-556e57b4c2d0

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
import Theorems.hex_8f.hex_ac.Thm_LateralTheory_E_TowerFinPf_relK_zero
import Theorems.hex_c7.hex_b9.Thm_LateralTheory_E_TowerFinPf_relK_piece_zero
import Theorems.hex_02.hex_5c.Thm_LateralTheory_E_TowerFinPf_relK_piece_iso
import Theorems.hex_b6.hex_1d.Thm_LateralTheory_E_TowerFinPf_dist
import Theorems.hex_22.hex_43.Thm_LateralTheory_E_DescIntPf_RelZS_of_iso
import Theorems.hex_00.hex_d3.Thm_LateralTheory_E_FiltPf_Tri_relY_mid
import Theorems.hex_5f.hex_63.Thm_LateralTheory_E_FiltPf_relK_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.TowerFinPf
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
namespace LateralTheory.E.TowerFinPf
theorem _root_.solution : ∀ (N : ℕ) {K L : Cx R} (f : K ⟶ L),
    (∀ i : ℤ, (0 < i ∨ i < -(N : ℤ) + 1) → IsZero (K.X i) ∧ IsZero (L.X i)) →
    (∀ p : ℕ, RelK R F n (pieceC R f p)) → RelK R F n f
  | 0, K, L, f, hz, _ => relK_zero R F n f (fun i => (hz i (by omega)).1) (fun i => (hz i (by omega)).2)
  | N + 1, K, L, f, hz, hp => by
    have hK : ∀ i, i < -(N : ℤ) → IsZero (K.X i) := fun i hi => (hz i (by push_cast; omega)).1
    have hL : ∀ i, i < -(N : ℤ) → IsZero (L.X i) := fun i hi => (hz i (by push_cast; omega)).2
    have ih := solution N (sf f (-(N : ℤ)) hK hL) (fun i hi => ?_) (fun p => ?_)
    · have h3 := hp N
      rw [relK_iff] at ih h3 ⊢
      exact Tri.relY_mid _ _ (dist K _ hK) (dist L _ hL) ((Q R).mapTriangle.map (triMap f _ hK hL))
        (Yres R F) (yresIso R F) n ih h3
    · by_cases hia : i = -(N : ℤ)
      · subst hia; exact ⟨ker_zero K _ hK, ker_zero L _ hL⟩
      · have h1 := ι_iso K _ hK i hia
        have h2 := ι_iso L _ hL i hia
        have hz' := hz i (by push_cast; omega)
        exact ⟨hz'.1.of_iso (asIso ((kernel.ι (qK K _ hK)).f i)), hz'.2.of_iso (asIso ((kernel.ι (qK L _ hL)).f i))⟩
    · by_cases hpa : -(p : ℤ) = -(N : ℤ)
      · exact relK_piece_zero R F n _ p (by rw [hpa]; exact ker_zero K _ hK) (by rw [hpa]; exact ker_zero L _ hL)
      · exact relK_piece_iso R F n f _ p (@asIso _ _ _ _ ((kernel.ι (qK K _ hK)).f _) (ι_iso K _ hK _ hpa))
          (@asIso _ _ _ _ ((kernel.ι (qK L _ hL)).f _) (ι_iso L _ hL _ hpa))
          (HomologicalComplex.congr_hom (hι f _ hK hL) _) (hp p)
end LateralTheory.E.TowerFinPf
