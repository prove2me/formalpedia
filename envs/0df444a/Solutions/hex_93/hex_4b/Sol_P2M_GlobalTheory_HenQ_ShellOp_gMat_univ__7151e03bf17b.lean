-- Prove2me | solution 1 for P2M_GlobalTheory_HenQ_ShellOp_gMat_univ__7151e03bf17b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:53:04.333635+00:00
-- url     : https://prove2.me/submissions/80b83efc-e66e-43b1-8814-83dced497dd7

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_02.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCosetsDetFiniteSum
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetEqOne
import Theorems.hex_e3.hex_31.Thm_P2M_GlobalTheory_HenQ_ShellOp_lamS_univ__63b8d4d8339c
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial MeasureTheory GroundTheory.Automorphic UpperTheory.V.Af GlobalTheory.HenQ
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.ShellOp
open GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
namespace GlobalTheory.HenQ.ShellOp
theorem _root_.solution (c : Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F]) :
    gMat Finset.univ c = torusPow F n (fun _ => 1) := by
  have h : unipC (F := F) Finset.univ c = 1 := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [coe_unipC, Matrix.add_apply, cMat_apply_of_not c (fun h => h.2.1 (Finset.mem_univ _)), add_zero]
    rfl
  rw [gMat, h, one_mul, lamS_univ']
end GlobalTheory.HenQ.ShellOp
