-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.exists_iso_pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:29.802178+00:00
-- url     : https://prove2.me/submissions/0f31ab7b-2e9a-4af1-934c-0f7823964a34

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_02.hex_66.Thm_GlobalTheory_CompanionTheory_FormalAlg_exists_iso_of_chart
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_CompanionTheory_FormalAlg_resG_secPull_secPull_coord
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {R : Type} [CommRing R] {M : ℕ} {Y C : Scheme.{0}} {L : LB Y}
    (f : Y ⟶ Spec (CommRingCat.of R)) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
    (j : C ⟶ PSpace R M) (b : Y ⟶ C) (h : b ≫ j = toProj f s hs) :
    ∃ w : LB.Iso (((O1 R M).pull j).pull b) L, w.IsGen ∧
      ∀ l, SecMaps w (Cartier.secPull (Cartier.secPull (coord R M l) j) b) (s l) := by
  have hU : ∀ a : PUnit → PUnit → Fin (M + 1),
      (((O1 R M).pull j).pull b).U a ≤ (b ≫ j) ⁻¹ᵁ chart R M (a ⟨⟩ ⟨⟩) := fun a y hy => by
    have h1 := mem_pull.1 hy
    exact mem_pull.1 h1
  have hc : ∀ i, (b ≫ j) ⁻¹ᵁ chart R M i = nonzeroLocus (s i) := fun i => by
    rw [h, toProj_preimage_chart]
  have hsec : ∀ (i l : Fin (M + 1)) (k : L.ι) {W : Y.Opens} (hW : W ≤ (b ≫ j) ⁻¹ᵁ chart R M i)
      (hk : W ≤ L.U k), resG Y hk ((s l).f k) = pullRatio (b ≫ j) W i hW l * resG Y hk ((s i).f k) := by
    intro i l k W hW hk
    revert hW
    rw [h]
    intro hW
    exact sec_eq_pullRatio_toProj_mul f s hs i l k hW hk
  refine exists_iso_of_chart (A := ((O1 R M).pull j).pull b) _ s (fun a => a ⟨⟩ ⟨⟩) (fun a => ?_) (fun a => ?_) (fun a k l => ?_)
  · exact (resG_self _ _).symm.trans ((resG_secPull_secPull_coord j b _ a le_rfl (hU a)).trans pullRatio_self)
  · exact (hU a).trans (hc _).le
  · have hW : L.U k ⊓ (((O1 R M).pull j).pull b).U a ≤ (b ≫ j) ⁻¹ᵁ chart R M (a ⟨⟩ ⟨⟩) :=
      inf_le_right.trans (hU a)
    exact (hsec _ l k hW inf_le_left).trans ((mul_comm _ _).trans
      (congrArg _ (resG_secPull_secPull_coord j b l a inf_le_right hW).symm))
end GlobalTheory.CompanionTheory.FormalAlg
