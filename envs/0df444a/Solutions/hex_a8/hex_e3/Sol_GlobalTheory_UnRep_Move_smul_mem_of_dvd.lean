-- Prove2me | solution 1 for GlobalTheory.UnRep.Move.smul_mem_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:16:36.736488+00:00
-- url     : https://prove2.me/submissions/0a75d99d-4690-4e57-884f-a95984dcfd96

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_5e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitantStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLatticeStatement
import Definitions.hex_85.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalUnitarySplitDenominatorStatement
import Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.Move
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.UnRep.Move
theorem _root_.solution {s t : 𝓞 E} (h : s ∣ t) {B : Submodule (𝓞 E) (Fin n → E)} {v : Fin n → E}
    (hv : s • v ∈ B) : t • v ∈ B := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact B.smul_mem c hv
end GlobalTheory.UnRep.Move
