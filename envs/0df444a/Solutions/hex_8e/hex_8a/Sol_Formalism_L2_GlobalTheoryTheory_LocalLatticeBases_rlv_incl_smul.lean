-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_incl_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:06:09.916096+00:00
-- url     : https://prove2.me/submissions/8a4d8461-909f-4c6d-b0fc-d96a6a2a664c

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) (y : E) :
    inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) r) • y) =
      inclE (F := F) (v.adicCompletion F) y * ((1 : E) ⊗ₜ[F] (algebraMap F (v.adicCompletion F) (r : F))) := by
  have e1 : (algebraMap (𝓞 F) (𝓞 E) r) • y = (r : F) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  rw [e1]
  show ((r : F) • y) ⊗ₜ[F] (1 : v.adicCompletion F) = (y ⊗ₜ[F] (1 : v.adicCompletion F)) * _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
