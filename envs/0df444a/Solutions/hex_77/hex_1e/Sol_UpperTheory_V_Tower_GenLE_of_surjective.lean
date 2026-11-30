-- Prove2me | solution 1 for UpperTheory.V.Tower.GenLE.of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:56:01.593505+00:00
-- url     : https://prove2.me/submissions/0628cf1f-8dbf-4e19-a22f-d0aa1a5260fc

import Definitions.hex_1a.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FunRepMem
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.Tower
namespace UpperTheory.V.Tower
namespace GenLE
theorem _root_.solution {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {n : ℕ} (h : GenLE R M n) (f : M →ₗ[R] M') (hf : Function.Surjective f) : GenLE R M' n := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨f ∘ₗ π, hf.comp hπ⟩
end GenLE
end UpperTheory.V.Tower
