-- Prove2me | solution 1 for GlobalTheory.T.greenSeriesIdempotent_eq_classFunctionIdempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:23:11.775372+00:00
-- url     : https://prove2.me/submissions/8181491c-a91a-4b23-9c4e-3493198cd410

import Mathlib
import Definitions.hex_ec.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GreenSeriesIdempotentEqClassFunctionIdempotent
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_5f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GreenSeriesIdempotentEqClassFunctionIdempotentStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_55.hex_85.Thm_GlobalTheory_SerCmp_eSerC_eq_eSerO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GreenCuspidal → ∀ (g : ℕ) [Fact g.Prime] (L : GlobalTheory.GLq.LabelDatum g) (t : Formalism.CyclotomicNorms.Fbar g →* ℂ) (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) (hζ : IsGenSys L.gen), t = L.teich → ∀ O : Formalism.IrreducibleCountingLemmas.TYPES.LabelMap (ZMod g) (convC t ht L.gen hζ), (∀ (d : ℕ) (τ : FDRep ℂ (GL (Fin d) (ZMod g))), 1 ≤ d → CategoryTheory.Simple τ → Formalism.IrreducibleCountingLemmas.TYPES.IsCuspidal (ZMod g) τ → Formalism.IrreducibleCountingLemmas.TYPES.HasCuspLabel (convC t ht L.gen hζ) τ (O.lab d τ)) → ∀ (r : ℕ) (f : (ZMod g)[X]), 1 ≤ r → GlobalTheory.GLq.eSerC L r f = eSerO O r f := by
  first | exact @GlobalTheory.SerCmp.eSerC_eq_eSerO | exact GlobalTheory.SerCmp.eSerC_eq_eSerO | (intros; apply GlobalTheory.SerCmp.eSerC_eq_eSerO <;> assumption)
end _root_.GlobalTheory.T
