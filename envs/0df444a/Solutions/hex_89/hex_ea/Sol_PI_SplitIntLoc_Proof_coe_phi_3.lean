-- Prove2me | solution 3 for PI.SplitIntLoc.Proof.coe_phi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:50.235488+00:00
-- url     : https://prove2.me/submissions/f4862296-d302-4181-8f01-0b1310f64e59

import Mathlib
import Definitions.hex_86.hex_da.Def_Formalism_PeriodIntegrals_SplitIntLoc
import Definitions.hex_9a.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitPrimeIntegers_EmbMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open PI PI.SplitIntLoc PI.SplitIntLoc.Proof
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {v} (spl : E ⊗[F] (v.adicCompletion F) ≃+* (v.adicCompletion F) × (v.adicCompletion F))
theorem solution (p : (v.adicCompletion F) × (v.adicCompletion F) →+* (v.adicCompletion F)) (z : 𝓞 E) :
    (phi spl p z : (v.adicCompletion F)) = emb spl p (algebraMap (𝓞 E) E z) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold v.adicCompletion; try unfold emb; try unfold spl; first | rfl | simp_all | ring | omega | grind | aesop)
