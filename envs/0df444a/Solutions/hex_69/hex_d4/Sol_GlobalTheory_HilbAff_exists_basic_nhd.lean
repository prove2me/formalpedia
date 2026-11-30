-- Prove2me | solution 1 for GlobalTheory.HilbAff.exists_basic_nhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:40:16.178385+00:00
-- url     : https://prove2.me/submissions/895e9a51-f706-4e0e-89b1-30eefeae03c8

import Mathlib
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_07.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapBasicOpenBijectiveStatement
import Definitions.hex_56.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertCoordinateMapBijectiveOfLeAffineStatement
import Definitions.hex_03.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertCoordinateMapRestrictBijectiveStatement
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsFiniteFlatStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsRankAtStalkStatement
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSectionsBasisSpanEqTopStatement
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingBijectiveLocalizedModuleMapOfRankStatement
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHilbertChartBasicNeighbourhood
import Theorems.hex_85.hex_6c.Thm_GlobalTheory_HilbAff_basic_iff
import Theorems.hex_49.hex_b7.Thm_GlobalTheory_T_affineHilbertCoordinateMap_basicOpen_bijective
import Theorems.hex_75.hex_e1.Thm_GlobalTheory_T_affineHilbertCoordinateMap_restrict_bijective
import Theorems.hex_a9.hex_a7.Thm_GlobalTheory_T_affineHilbertSections_basis_span_eq_top
import Theorems.hex_65.hex_65.Thm_GlobalTheory_T_affineHilbertSections_finite_flat
import Theorems.hex_62.hex_31.Thm_GlobalTheory_T_affineHilbertSections_rankAtStalk
import Theorems.hex_cd.hex_38.Thm_GlobalTheory_T_exists_localizedModule_map_bijective_of_rankAtStalk_eq
import Theorems.hex_2e.hex_3e.Thm_GlobalTheory_T_hilbertCoordinateMap_bijective_of_le_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff
namespace GlobalTheory.HilbAff
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (z : Z), ∃ (σ : Fin r ↪ Fin N) (U : Z.Opens), z ∈ U ∧ GlobalTheory.HilbAff.Basic A B e σ ((GlobalTheory.HilbAff.functor A B r).map U.ι.op y) := by
  intro A B _ _ _ N r e Z y z
  obtain ⟨W₀, hW₀, hzW₀, -⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Z.Opens) from trivial)
  let W : Z.affineOpens := ⟨W₀, hW₀⟩
  obtain ⟨hfin, hflat⟩ := GlobalTheory.T.affineHilbertSections_finite_flat A B r Z y W
  obtain ⟨σ, f, hf, hbij⟩ := GlobalTheory.T.exists_localizedModule_map_bijective_of_rankAtStalk_eq Γ(Z, W₀) (GlobalTheory.HilbAff.Sec A B y W) N r
    (fun j => GlobalTheory.HilbAff.gen A B y W (e j)) (GlobalTheory.T.affineHilbertSections_basis_span_eq_top A B N r e Z y W) (GlobalTheory.T.affineHilbertSections_rankAtStalk A B r Z y W)
    (hW₀.primeIdealOf ⟨z, hzW₀⟩)
  have hD := (GlobalTheory.T.affineHilbertCoordinateMap_basicOpen_bijective A B N r e σ Z y W f).2 hbij
  have hzf : z ∈ Z.basicOpen f := by
    have h1 : hW₀.primeIdealOf ⟨z, hzW₀⟩ ∈ hW₀.fromSpec ⁻¹ᵁ Z.basicOpen f := by
      rw [hW₀.fromSpec_preimage_basicOpen]; exact hf
    have h2 := hW₀.fromSpec_primeIdealOf ⟨z, hzW₀⟩
    have h3 : hW₀.fromSpec (hW₀.primeIdealOf ⟨z, hzW₀⟩) ∈ Z.basicOpen f := h1
    rw [h2] at h3
    exact h3
  refine ⟨σ, Z.basicOpen f, hzf, ?_⟩
  rw [GlobalTheory.HilbAff.basic_iff]
  intro W'
  apply GlobalTheory.T.affineHilbertCoordinateMap_restrict_bijective
  exact GlobalTheory.T.hilbertCoordinateMap_bijective_of_le_affine A B N r e σ Z y ⟨Z.basicOpen f, hW₀.basicOpen f⟩
    ⟨_, W'.2.image_of_isOpenImmersion (Z.basicOpen f).ι⟩ (Scheme.Opens.ι_image_le _ _) hD
end GlobalTheory.HilbAff
