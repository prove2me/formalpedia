-- Prove2me | solution 1 for GlobalTheory.T.weil_deligne_weight_space_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:55:52.452394+00:00
-- url     : https://prove2.me/submissions/001b6ce9-65b9-435a-b913-7a8a3ee29d99

import Mathlib
import Definitions.hex_d9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneWeightSpaceStable
import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_5d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneWeightSpaceStableStatement
import Theorems.hex_23.hex_1a.Thm_GlobalTheory_WeilDeligne_PrimDecomp_wtSpace_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V), (∀ (k : ℤ) (σ : Weil h), ∀ v ∈ wtSpace a k, a.ρ σ v ∈ wtSpace a k) ∧ ∀ (k : ℤ), ∀ v ∈ wtSpace a k, a.N v ∈ wtSpace a (k + 2) := by
  first | exact @GlobalTheory.WeilDeligne.PrimDecomp.wtSpace_stable | exact GlobalTheory.WeilDeligne.PrimDecomp.wtSpace_stable | (intros; apply GlobalTheory.WeilDeligne.PrimDecomp.wtSpace_stable <;> assumption)
end _root_.GlobalTheory.T
