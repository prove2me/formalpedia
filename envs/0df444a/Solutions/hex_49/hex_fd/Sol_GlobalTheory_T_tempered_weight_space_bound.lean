-- Prove2me | solution 1 for GlobalTheory.T.tempered_weight_space_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:04:35.991637+00:00
-- url     : https://prove2.me/submissions/84997a37-a4c1-4641-89a2-8255aa1bb44a

import Mathlib
import Definitions.hex_36.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedWeightSpaceBound
import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedWeightSpaceBoundStatement
import Theorems.hex_93.hex_90.Thm_GlobalTheory_WeilDeligne_PrimDecomp_exists_top_weight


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
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V), a.Tempered → Nontrivial V → ∃ m : ℕ, wtSpace a (-(m : ℤ)) ≠ ⊥ ∧ ∀ k : ℤ, (m : ℤ) < k → wtSpace a k = ⊥ := by
  first | exact @GlobalTheory.WeilDeligne.PrimDecomp.exists_top_weight | exact GlobalTheory.WeilDeligne.PrimDecomp.exists_top_weight | (intros; apply GlobalTheory.WeilDeligne.PrimDecomp.exists_top_weight <;> assumption)
end _root_.GlobalTheory.T
