-- Prove2me | solution 1 for GlobalTheory.T.exists_projectiveBundleOfLattice_isProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:38:23.647754+00:00
-- url     : https://prove2.me/submissions/a66b0411-8d76-48e4-8393-1ef1edcd648b

import Mathlib
import Definitions.hex_f7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjectiveBundleOfLatticeIsProjOver
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjectiveBundleOfLatticeIsProjOverStatement
import Theorems.hex_3c.hex_7f.Thm_GlobalTheory_FlagBundle_exists_projBundle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (M : RatModel F Ω) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (EE : M.Lat J), IsProjOver M.s → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra F Ω') (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (s : J → Ω'), ProjBundle M EE M' φ f s ∧ IsProjOver M'.s := by
  first | exact @GlobalTheory.FlagBundle.exists_projBundle | exact GlobalTheory.FlagBundle.exists_projBundle | (intros; apply GlobalTheory.FlagBundle.exists_projBundle <;> assumption)
end _root_.GlobalTheory.T
