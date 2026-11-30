-- Prove2me | solution 1 for GlobalTheory.AdelicU.Model.height_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:51:02.851464+00:00
-- url     : https://prove2.me/submissions/3c774e33-ca04-4e45-98ce-bee69bd1d00d

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.height_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Model
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
namespace GlobalTheory.AdelicU.Model
theorem _root_.solution (J : Matrix (Fin 0) (Fin 0) E) (g : GAd σ J) : height σ J g = 1 := by
  have : g = 1 := matHom_injective _ σ J (Units.ext (Subsingleton.elim _ _))
  rw [this, height_one]
end GlobalTheory.AdelicU.Model
