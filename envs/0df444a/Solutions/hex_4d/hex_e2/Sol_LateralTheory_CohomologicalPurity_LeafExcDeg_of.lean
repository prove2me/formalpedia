-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafExcDeg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:01:28.067261+00:00
-- url     : https://prove2.me/submissions/a42ed38b-f293-4e73-8abc-39b4a87670cf

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
import Theorems.hex_16.hex_22.Thm_LateralTheory_CohomologicalPurity_cokPO_transfer
import Theorems.hex_0f.hex_5e.Thm_LateralTheory_CohomologicalPurity_cokF
import Theorems.hex_a9.hex_fc.Thm_LateralTheory_CohomologicalPurity_cokNat
import Theorems.hex_ba.hex_c8.Thm_P2M_LateralTheory_CohomologicalPurity_dbl_inl_map__ec23d9ada42c
import Theorems.hex_95.hex_4f.Thm_LateralTheory_CohomologicalPurity_hPO
import Theorems.hex_6f.hex_29.Thm_LateralTheory_CohomologicalPurity_chains_zero
import Theorems.hex_e6.hex_62.Thm_LateralTheory_CohomologicalPurity_cok_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : LeafExcDeg := by
  intro q P' P φ h
  have key : ∀ j, IsIso ((cokC q φ).f j) := by
    intro j
    by_cases hj : ∃ p : ℕ, j = -(p : ℤ)
    · obtain ⟨p, rfl⟩ := hj
      show IsIso ((HomologicalComplex.eval _ _ _).map (cokC q φ))
      refine cokF (HomologicalComplex.eval _ _ (-(p : ℤ))) _ _ _ _ _ ?_
      refine cokNat (chains (ZMod q) ⋙ HomologicalComplex.eval _ _ (-(p : ℤ))) _ (chIso (ZMod q) p)
        (dbl.inr P') (dbl.inr P) φ.right (dbl.map φ) (dbl.inr_map φ) ?_
      exact cokPO_transfer _ _ _ (hPO (ZMod q) P' _) _ _ _ (hPO (ZMod q) P _) _ _ _ (freeSq _ φ _)
        (by
          show (free (ZMod q)).map (NatTrans.app (dbl.inl P') (op (SimplexCategory.mk p))) ≫
            (free (ZMod q)).map (NatTrans.app (dbl.map φ) (op (SimplexCategory.mk p))) = _
          rw [← Functor.map_comp, ← NatTrans.comp_app, dbl.inl_map', NatTrans.comp_app, Functor.map_comp])
        (by
          show (free (ZMod q)).map (NatTrans.app (dbl.inr P') (op (SimplexCategory.mk p))) ≫
            (free (ZMod q)).map (NatTrans.app (dbl.map φ) (op (SimplexCategory.mk p))) = _
          rw [← Functor.map_comp, ← NatTrans.comp_app, dbl.inr_map, NatTrans.comp_app, Functor.map_comp]) (h _)
    · exact isIso_of_source_target_iso_zero _ (cok_zero _ _ j (chains_zero _ hj _)).isoZero
        (cok_zero _ _ j (chains_zero _ hj _)).isoZero
  exact HomologicalComplex.Hom.isIso_of_components _
end LateralTheory.CohomologicalPurity
