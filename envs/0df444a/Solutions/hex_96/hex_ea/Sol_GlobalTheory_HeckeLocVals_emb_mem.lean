-- Prove2me | solution 1 for GlobalTheory.HeckeLocVals.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:54:49.416483+00:00
-- url     : https://prove2.me/submissions/809f7726-7c12-4a67-8025-ce8e1d7ef1f0

import Mathlib
import Definitions.hex_f1.hex_87.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExVal
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemField
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_62.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInterOfSubfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeLocVals
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeLocVals
theorem _root_.solution (ψ : E →+* ℂ) (k : E) : ψ k ∈ embField E :=
  le_iSup (fun ψ : E →+* ℂ => ψ.toRatAlgHom.fieldRange) ψ ⟨k, rfl⟩
end GlobalTheory.HeckeLocVals
