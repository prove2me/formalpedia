-- Prove2me | solution 1 for GlobalTheory.PlaceConjQ.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:56:54.075444+00:00
-- url     : https://prove2.me/submissions/343f66d0-3ddf-4919-8760-c7563f805057

import Mathlib
import Definitions.hex_a2.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_HatTripleRepresentations_GradedDegreeZeroLocal
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
import Theorems.hex_46.hex_ae.Thm_GlobalTheory_PlaceConjQ_eq_of_prime_mem
import Theorems.hex_fe.hex_f9.Thm_GlobalTheory_PlaceConjQ_mem_Ine_smul_iff
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_PlaceConjQ_mem_Dec_smul_iff
import Theorems.hex_69.hex_6a.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Pointwise
open GlobalTheory GlobalTheory.PlaceConjQ
namespace GlobalTheory.PlaceConjQ
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (V : Formalism.BasicNotions.VData D), Formalism.MainNotions.V.Pf.V3.P4.F_PlcConj V := by
  intro D V q hq A hA
  have : IsAlgClosure ℚ Formalism.BasicNotions.TV.QbarQ := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨v, hv, hqv⟩ := hA
  obtain ⟨w, hw, hqw⟩ := V.plc_above q hq
  obtain rfl := eq_of_prime_mem hq hqv hqw
  obtain ⟨x, hx⟩ := ReciprocityTheory.Gal.exists_smul_eq_of_over (F := ℚ) hw hv
  refine ⟨x, fun σ => ?_, fun σ => ?_⟩
  · rw [← hx]; exact mem_Ine_smul_iff _ x σ
  · rw [← hx]; exact mem_Dec_smul_iff _ x σ
end GlobalTheory.PlaceConjQ
