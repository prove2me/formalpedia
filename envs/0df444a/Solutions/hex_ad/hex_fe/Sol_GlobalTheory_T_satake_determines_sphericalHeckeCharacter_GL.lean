-- Prove2me | solution 1 for GlobalTheory.T.satake_determines_sphericalHeckeCharacter_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:16.89413+00:00
-- url     : https://prove2.me/submissions/8a399fa7-d3e0-4f1d-93f5-073aa465115e

import Mathlib
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGLStatement
import Theorems.hex_85.hex_4f.Thm_GlobalTheory_ChainOnto_SatHeckeChar_heckeVec_eq_smul_of_isSatVecGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (B : Multiset ℂˣ), ∀ φ ∈ Hecke ℂ (KGL w n), ∃ z : ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (x : V), IsSatVecGL w ρ x B → heckeVec ρ (KGL w n) φ x = z • x := by
  first | exact @GlobalTheory.ChainOnto.SatHeckeChar.heckeVec_eq_smul_of_isSatVecGL | exact GlobalTheory.ChainOnto.SatHeckeChar.heckeVec_eq_smul_of_isSatVecGL | (intros; apply GlobalTheory.ChainOnto.SatHeckeChar.heckeVec_eq_smul_of_isSatVecGL <;> assumption)
end _root_.GlobalTheory.T
