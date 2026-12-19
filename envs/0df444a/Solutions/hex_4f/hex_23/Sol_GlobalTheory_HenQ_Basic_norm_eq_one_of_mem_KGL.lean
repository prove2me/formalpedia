-- Prove2me | solution 1 for GlobalTheory.HenQ.Basic.norm_eq_one_of_mem_KGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:42:38.516048+00:00
-- url     : https://prove2.me/submissions/4922cdb7-cc92-4dec-b95d-27f45b20722c

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Theorems.hex_f1.hex_41.Thm_GlobalTheory_HenQ_Basic_mem_KGL_iff
import Theorems.hex_3e.hex_2f.Thm_GlobalTheory_HenQ_Basic_det_mem_Ov
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.HenQ.Basic
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {a : GL (Fin n) (w.adicCompletion K)}
    (ha : a ∈ GlobalTheory.LFun.KGL w n) : ‖a.val.det‖ = 1 := by
  obtain ⟨h1, h2⟩ := (mem_KGL_iff w a).1 ha
  have d1 : ‖a.val.det‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 (det_mem_Ov w _ h1)
  have d2 : ‖(a⁻¹).val.det‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 (det_mem_Ov w _ h2)
  have hp : ‖a.val.det‖ * ‖(a⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg a.val.det, norm_nonneg (a⁻¹).val.det]
end GlobalTheory.HenQ.Basic
