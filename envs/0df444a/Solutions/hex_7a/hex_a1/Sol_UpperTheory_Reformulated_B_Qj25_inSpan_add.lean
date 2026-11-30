-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qj25.inSpan_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:34:00.746674+00:00
-- url     : https://prove2.me/submissions/e1cca25a-7e75-4b1a-9484-b70b5ac318dd

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qj25
theorem _root_.solution :
    ∀ {R : Formalism.BasicNotions.Ranks} {H : Formalism.BasicNotions.Host R} {what₂ : Formalism.BasicNotions.Rows.Data R}
    (N : Formalism.BasicNotions.NData R H what₂) {i : N.Loc} {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i))
    (rep : X' → Formalism.MainNotions.N.GE N →* Formalism.MainNotions.N.MatN N i) {a b : X' → Formalism.MainNotions.N.MatN N i},
    Formalism.MainNotions.N.InSpan N i T' rep a →
      Formalism.MainNotions.N.InSpan N i T' rep b →
        Formalism.MainNotions.N.InSpan N i T' rep
          (a +
            b) := by
  intro R H what₂ N i X' T' rep a b ha hb
  obtain ⟨m, f, g, hf, rfl⟩ := ha
  obtain ⟨n, f', g', hf', rfl⟩ := hb
  refine ⟨m + n, Fin.append f f', Fin.append g g', fun k => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact hf j
    · rw [Fin.append_right]; exact hf' j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
end UpperTheory.Reformulated.B.Qj25
