-- Prove2me | solution 1 for GlobalTheory.T.exists_cmHomGramMatrix_det_ne_zero_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:37:19.66561+00:00
-- url     : https://prove2.me/submissions/319aa698-0440-4052-84e0-054f79c2ffa2

import Mathlib
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmHomGramMatrixDetNeZeroDefinite
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_f5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmHomGramMatrixDetNeZeroDefiniteStatement
import Theorems.hex_5f.hex_49.Thm_GlobalTheory_FlatCM_HomLat_exists_isGram_det_ne_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0),
    ∃ (gP : Matrix (Fin p) (Fin p) (𝓞 E)) (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)),
      GlobalTheory.FlatCM.IsGram X gP gQ ∧ gP.det ≠ 0 := by
  first | exact @GlobalTheory.FlatCM.HomLat.exists_isGram_det_ne_zero | exact GlobalTheory.FlatCM.HomLat.exists_isGram_det_ne_zero | (intros; apply GlobalTheory.FlatCM.HomLat.exists_isGram_det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
