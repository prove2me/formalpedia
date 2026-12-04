-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.mem_intV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:26:06.079096+00:00
-- url     : https://prove2.me/submissions/f18e5070-77ac-4580-a602-afd17008cf74

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_a8.hex_90.Thm_GlobalTheory_Mem_Dil_psi_prV
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_6d.hex_a2.Thm_GlobalTheory_Mem_Col2_AdComp_prV_zero_int_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Dil
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (x : E ⊗[F] v.adicCompletion F) :
    x ∈ intV E v ↔ ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) = v), Valued.v (psi v w hw x) ≤ 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, prV (E := E) v z = x := ⟨_, Formalism.UG.P.afsplit_prV_IE v x⟩
  rw [(GlobalTheory.Mem.Col2.AdComp.prV_zero_int_iff F E v z).2]
  exact forall₂_congr fun w hw => by rw [psi_prV]
end GlobalTheory.Mem.Dil
