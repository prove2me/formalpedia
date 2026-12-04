-- Prove2me | solution 1 for GlobalTheory.EtaJoin.Side.lenUW_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:41:35.748496+00:00
-- url     : https://prove2.me/submissions/c2382b8e-9950-4a5f-a96c-7956a6ac4cd2

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcreteProjectorEqOrthogonalProjectionStatement
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormLengthEqDefiniteFamily
import Theorems.hex_30.hex_f4.Thm_GlobalTheory_EtaJoin_Side_length_quot_map
import Theorems.hex_7b.hex_79.Thm_Formalism_L2_Col_atW_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.EtaJoin GlobalTheory.EtaJoin.Side
open scoped Formalism.L2.Col
namespace GlobalTheory.EtaJoin.Side
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V V' : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
    (φ : V →ₗ[K] V') (hφ : Function.Injective φ) (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) :
    Formalism.L2.Col.lenUW w (A.map (φ.restrictScalars (𝓞 K))) (B.map (φ.restrictScalars (𝓞 K))) = Formalism.L2.Col.lenUW w A B := by
  unfold Formalism.L2.Col.lenUW Formalism.L2.Col.lenW
  rw [Formalism.L2.Col.atW_map, Formalism.L2.Col.atW_map,
    length_quot_map (φ.restrictScalars (Formalism.L2.Col.Ow w)) hφ]
end GlobalTheory.EtaJoin.Side
