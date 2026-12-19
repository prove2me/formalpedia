-- Prove2me | solution 1 for GlobalTheory.HenQ.Basic.shell_mul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:48:06.456276+00:00
-- url     : https://prove2.me/submissions/08196b81-7fab-476b-bf80-f80770689c3b

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Theorems.hex_f1.hex_41.Thm_GlobalTheory_HenQ_Basic_mem_KGL_iff
import Theorems.hex_07.hex_ae.Thm_GlobalTheory_HenQ_Basic_mul_mem_Ov
import Theorems.hex_4f.hex_23.Thm_GlobalTheory_HenQ_Basic_norm_eq_one_of_mem_KGL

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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (k : ℕ) (y a b : GL (Fin n) (w.adicCompletion K))
    (ha : a ∈ GlobalTheory.LFun.KGL w n) (hb : b ∈ GlobalTheory.LFun.KGL w n) (hy : y ∈ Shell w n k) : a * y * b ∈ Shell w n k := by
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact mul_mem_Ov w _ _ (mul_mem_Ov w _ _ ((mem_KGL_iff w a).1 ha).1 hy.1) ((mem_KGL_iff w b).1 hb).1
  · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      norm_eq_one_of_mem_KGL w ha, norm_eq_one_of_mem_KGL w hb, one_mul, mul_one]
    exact hy.2
end GlobalTheory.HenQ.Basic
