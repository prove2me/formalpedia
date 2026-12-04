-- Prove2me | solution 1 for GlobalTheory.DivTransport.evVec_newBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:55.33684+00:00
-- url     : https://prove2.me/submissions/8d39f2f9-c729-48e5-8621-e7b7ce94fee4

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
import Theorems.hex_8c.hex_95.Thm_GlobalTheory_DivTransport_evVec_mulVec
import Theorems.hex_b0.hex_8e.Thm_GlobalTheory_PlaceComp_evF_sgT_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.DivTransport
theorem _root_.solution {m n : ℕ} (hr : m = n) (v : HeightOneSpectrum (𝓞 F))
    (φ : Matrix (Fin m) (Fin n) (Fv F v ⊗[F] E)) (B : Matrix (Fin n) (Fin n) (Af F ⊗[F] E))
    (z : Fin m → Af F ⊗[F] E) :
    evVec v (((φ.map (sgT E v) * B).submatrix id (Fin.cast hr)).mulVec z) =
      φ.mulVec (evVec v (B.mulVec fun i => z (Fin.cast hr.symm i))) := by
  subst hr
  have h : (φ.map (sgT E v)).map (evF E v) = φ := by
    ext i j : 1
    exact evF_sgT_self _ _
  show evVec v ((φ.map (sgT E v) * B).mulVec z) = φ.mulVec (evVec v (B.mulVec z))
  rw [← Matrix.mulVec_mulVec, evVec_mulVec, h]
end GlobalTheory.DivTransport
