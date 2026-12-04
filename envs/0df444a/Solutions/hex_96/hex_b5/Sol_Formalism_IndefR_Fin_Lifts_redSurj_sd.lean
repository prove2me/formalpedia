-- Prove2me | solution 1 for Formalism.IndefR.Fin.Lifts.redSurj_sd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:21.19161+00:00
-- url     : https://prove2.me/submissions/95e35933-3bc7-4619-b320-89262ed656ff

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f9.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsGen
import Theorems.hex_ac.hex_89.Thm_Formalism_IndefR_Fin_Lifts_exists_gramS_sd
import Theorems.hex_25.hex_66.Thm_Formalism_L2_DIV_exists_unitary_lift
import Theorems.hex_06.hex_7c.Thm_Formalism_L2_DIV_frGL_mem_UA_iff
import Theorems.hex_69.hex_20.Thm_Formalism_L2_DIV_gramS_herm
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Lifts
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.IndefR.Fin.Lifts
theorem _root_.solution (hc : CMData F E) {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
    {β : GL (Fin n) (E ⊗[F] Af F)} (T : Finset (Pl E)) (hJh : Formalism.UG.IsHerm (hc.sig : E →+* E) J) (hJ : IsUnit J.det)
    (hspan : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (hsd : dualSet (hc.sig : E →+* E) J L = (L : Set (Fin n → E))) (hβ : IsFrame β L) (hT : IsSplitSet T)
    (y : ∀ PP : ↥T, GL (Fin n) (kP PP.1)) : ∃ x ∈ UA hc J ⊓ St β, ∀ PP : ↥T, redFn β PP.1 x = y PP := by
  obtain ⟨G, hG⟩ := exists_gramS_sd hc hJ hspan hsd hβ
  obtain ⟨z, hz, hzy⟩ := exists_unitary_lift hc G (gramS_herm hc hJh hG) T hT y
  refine ⟨frGL β z, ⟨(frGL_mem_UA_iff hc hG z).2 hz, ⟨z, rfl⟩⟩, fun PP => ?_⟩
  rw [redFn_frGL]
  exact hzy PP
end Formalism.IndefR.Fin.Lifts
