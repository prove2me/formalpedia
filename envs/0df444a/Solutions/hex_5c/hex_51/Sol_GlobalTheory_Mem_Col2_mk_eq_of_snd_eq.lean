-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.mk_eq_of_snd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:32.673622+00:00
-- url     : https://prove2.me/submissions/b369a7c1-80c3-46f1-bfba-a4e5a7f7c255

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeLatticeDeterminantClassLawsStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90USurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open Formalism.L2.DIV Formalism.UG
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {a a' : Ideles H.E} (h : (a : AdeleRing (𝓞 H.E) H.E).2 = (a' : AdeleRing (𝓞 H.E) H.E).2) :
    (QuotientGroup.mk a : DtQ H SQ) = QuotientGroup.mk a' := by
  have e : ∀ w, compAt w (a⁻¹ * a') = 1 := fun w => by
    have e' : compAt w a' = compAt w a := congrArg (fun z : FiniteAdeleRing (𝓞 H.E) H.E => z w) h.symm
    rw [map_mul, e', ← map_mul, inv_mul_cancel, map_one]
  refine QuotientGroup.eq.2 (mem_KDq_of_congQ H SQ (mem_congQ_of_eq_one H SQ (fun w => ?_) fun w _ => e w))
  show Valued.v (compAt w (a⁻¹ * a')) = 1
  rw [e, map_one]
end GlobalTheory.Mem.Col2
