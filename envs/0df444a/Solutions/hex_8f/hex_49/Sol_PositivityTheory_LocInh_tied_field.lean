-- Prove2me | solution 1 for PositivityTheory.LocInh.tied_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:59.409186+00:00
-- url     : https://prove2.me/submissions/1e108388-c688-4615-90e4-a4e2a3ec79e3

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_d0.hex_7a.Thm_PositivityTheory_LocInh_tiedA_inv
import Theorems.hex_a3.hex_59.Thm_P2M_PositivityTheory_LocInh_tiedA___injective_8ad67b1cee9d
import Theorems.hex_0d.hex_bf.Thm_P2M_PositivityTheory_LocInh_tiedA___injective_fd0345ea7f0a
import Theorems.hex_33.hex_b1.Thm_PositivityTheory_LocInh_tiedA_isField
import Theorems.hex_21.hex_66.Thm_PositivityTheory_LocInh_filq_tie_fil
import Theorems.hex_da.hex_cc.Thm_PositivityTheory_LocInh_tie_fil_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
namespace PositivityTheory.LocInh
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied6 l P AI →
    IsField P.R.BdR ∧ IsDomain P.R.B ∧ Function.Injective P.ιB ∧ Function.Injective P.φB ∧
      ∀ (K : FinExt l) (x : P.R.BdR), x ∈ (P.PD K).Fil 0 → x ∉ (P.PD K).Fil 1 →
        ∃ y ∈ (P.PD K).Fil 0, x * y = 1 := by
  intro l _ P AI T
  have hF := tiedA_isField T
  have hD : IsDomain P.R.BdR := hF.isDomain
  refine ⟨hF, (tiedA_ι_injective P).isDomain P.ιB.toRingHom, tiedA_ι_injective P,
    tiedA_φ_injective P, fun K x h0 h1 => ?_⟩
  obtain ⟨y, hy⟩ := (tie_fil_zero T K x).1 h0
  refine tiedA_inv T K hy fun h => h1 ((filq_tie_fil T K 1 hy).2 ?_)
  rw [pow_one]
  exact h
end PositivityTheory.LocInh
