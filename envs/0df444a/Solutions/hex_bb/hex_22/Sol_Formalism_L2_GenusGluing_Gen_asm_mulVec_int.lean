-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.asm_mulVec_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:52.050417+00:00
-- url     : https://prove2.me/submissions/33028a8d-2d13-4bf3-9240-58441b2e2ecb

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Theorems.hex_d8.hex_e3.Thm_Formalism_L2_GenusGluing_Gen_placeIndicator_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution {n : ℕ} (hI : IdemCalc) (P : HeightOneSpectrum (𝓞 F) → Prop)
    (M : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (w : Fin n → E ⊗[F] Formalism.L2.Herm.Af F)
    (hM : ∀ i j, eP E P * M i j ∈ Formalism.L2.Herm.intAf F E) (hw : ∀ j, eP E P * w j ∈ Formalism.L2.Herm.intAf F E)
    (i : Fin n) : eP E P * (M *ᵥ w) i ∈ Formalism.L2.Herm.intAf F E := by
  have he := placeIndicator_mul_self (E := E) hI P
  change eP E P * (∑ j, M i j * w j) ∈ Formalism.L2.Herm.intAf F E
  rw [Finset.mul_sum]
  refine sum_mem (fun j _ => ?_)
  have hj : eP E P * (M i j * w j) = (eP E P * M i j) * (eP E P * w j) := by
    calc eP E P * (M i j * w j) = (eP E P * eP E P) * (M i j * w j) := by rw [he]
      _ = (eP E P * M i j) * (eP E P * w j) := by ring
  rw [hj]
  exact mul_mem (hM i j) (hw j)
end Formalism.L2.GenusGluing.Gen
