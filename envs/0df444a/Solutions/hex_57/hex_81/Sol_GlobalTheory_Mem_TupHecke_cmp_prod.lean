-- Prove2me | solution 1 for GlobalTheory.Mem.TupHecke.cmp_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:49:42.165794+00:00
-- url     : https://prove2.me/submissions/ab836880-6e75-4493-8203-182601e0bb2a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Theorems.hex_18.hex_17.Thm_GlobalTheory_Mem_TupHecke_cmp_sing_self
import Theorems.hex_9a.hex_24.Thm_GlobalTheory_Mem_TupHecke_cmp_sing_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TupHecke
variable {L : Type} [Field L] [NumberField L]
open Classical
namespace GlobalTheory.Mem.TupHecke
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 L))) (x : ∀ Q : HeightOneSpectrum (𝓞 L), (Q.adicCompletion L)ˣ)
    (P : HeightOneSpectrum (𝓞 L)) : cmp P (∏ Q ∈ T, sing Q (x Q)) = if P ∈ T then x P else 1 := by
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem P h fun Q _ hQ => cmp_sing_ne hQ.symm _, cmp_sing_self]
  · exact Finset.prod_eq_one fun Q hQ => cmp_sing_ne (by rintro rfl; exact h hQ) _
end GlobalTheory.Mem.TupHecke
