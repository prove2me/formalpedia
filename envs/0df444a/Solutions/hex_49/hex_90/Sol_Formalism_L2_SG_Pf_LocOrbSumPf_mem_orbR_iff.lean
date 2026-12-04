-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.mem_orbR_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:02:05.714608+00:00
-- url     : https://prove2.me/submissions/39e38b15-b878-4595-a52c-8b064b408945

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_b0.hex_37.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_low
import Theorems.hex_37.hex_10.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_up
import Theorems.hex_3d.hex_53.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_shM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (Y Z : MatP D p) :
    Z ∈ orbR (M p) (Y + shM δ T T' p w) ↔ Z - shM δ T T' p w ∈ kkOrb M p Y := by
  constructor
  · rintro ⟨l, ρ, hl, hρ, rfl⟩
    refine ⟨l, ρ, hl, hρ, ?_⟩
    rw [mul_add, add_mul, mul_shM l ρ (last_of_low l hl.1 hl.2.1) (last_of_up ρ hρ.1 hρ.2.1), add_sub_cancel_right]
  · rintro ⟨l, ρ, hl, hρ, h⟩
    refine ⟨l, ρ, hl, hρ, ?_⟩
    rw [mul_add, add_mul, mul_shM l ρ (last_of_low l hl.1 hl.2.1) (last_of_up ρ hρ.1 hρ.2.1), ← h, sub_add_cancel]
end Formalism.L2.SG.Pf.LocOrbSumPf
