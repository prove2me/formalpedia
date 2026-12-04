-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.tc_hsVec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:31:12.701359+00:00
-- url     : https://prove2.me/submissions/0ed1a190-435d-43ac-a0a3-758854e18a1f

import Definitions.hex_b7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConst
import Definitions.hex_c4.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
theorem _root_.solution {A : Wq →L[ℂ] Wp} (h : B.hsVec A = 0) : A = 0 := by
  have h' : ∀ i, A (stdOrthonormalBasis ℂ Wq i) = 0 := fun i => by
    have := congrArg (fun w => w i) h
    simpa [B.hsVec] using this
  have hl : A.toLinearMap = (0 : Wq →ₗ[ℂ] Wp) :=
    (stdOrthonormalBasis ℂ Wq).toBasis.ext fun i => by simpa using h' i
  ext v
  exact LinearMap.congr_fun hl v
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC
