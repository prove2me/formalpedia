-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumB.base_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:08:52.594301+00:00
-- url     : https://prove2.me/submissions/0b480632-a89b-41e6-b2f0-2387ab21b728

import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Theorems.hex_36.hex_93.Thm_Formalism_L2_SG_LsDatumB_fL_eq
import Theorems.hex_0b.hex_aa.Thm_Formalism_L2_SG_LsDatumB_gL_eq
import Theorems.hex_59.hex_39.Thm_Formalism_L2_SG_LsDatumB_eL_zero_or_one
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {T T' : ℕ}
namespace Formalism.L2.SG.LsDatumB
theorem _root_.solution {p : PlF D} {w : Point D.host.E (D.R.rS + 1)} {θ : Option ((M p).Cls D.R.rS)}
    (hf : ∀ τ O, fL M δ T T' p w τ O = if O = x0L M δ T T' p w ∧ τ = θ then 1 else 0)
    (hg : ∀ τ O, gL M δ T T' p w τ O = if O = x0L M δ T T' p w ∧ τ = θ then 1 else 0) :
    hL M δ T T' p w (x0L M δ T T' p w) = 1 ∧ kL M δ T T' p w θ (x0L M δ T T' p w) = 1 ∧
      eL M δ T T' p w θ (x0L M δ T T' p w) = 1 := by
  have g1 := hg θ (x0L M δ T T' p w)
  rw [if_pos ⟨rfl, rfl⟩, gL_eq] at g1
  have he : eL M δ T T' p w θ (x0L M δ T T' p w) = 1 := by
    rcases eL_zero_or_one (M := M) (δ := δ) (T := T) (T' := T') p w θ (x0L M δ T T' p w) with h | h
    · rw [h, mul_zero] at g1
      exact absurd g1 zero_ne_one
    · exact h
  rw [he, mul_one] at g1
  have f1 := hf θ (x0L M δ T T' p w)
  rw [if_pos ⟨rfl, rfl⟩, fL_eq, g1, one_mul] at f1
  exact ⟨g1, f1, he⟩
end Formalism.L2.SG.LsDatumB
