-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.Incl.iota_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:48:11.334788+00:00
-- url     : https://prove2.me/submissions/ac0e6b55-eb7d-4206-874d-a64f0e1a35b6

import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IotaBounded
import Theorems.hex_4d.hex_cd.Thm_P2M_GroundTheory_PAdicHodge_ACris_eval__iota_3d791609d947


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.BasicNotions.CmpTie.Incl
theorem _root_.solution (n : ℕ) : ∃ N : ℕ, ∀ x : ACris.ACris ℂ_[l] l, ∃ a : Reformulated.AutPerF.Ainf l (NC l),
    Reformulated.AutPerF.BdRPlus.eval l (NC l) n (((l : ℕ) : Reformulated.AutPerF.BdRPlus l (NC l)) ^ N * iotaF l x) =
      Ideal.Quotient.mk _ (algebraMap (Reformulated.AutPerF.Ainf l (NC l)) (Reformulated.AutPerF.AinfInv l (NC l)) a) := by
  refine ⟨(n - 1).factorial.factorization l, fun x => ?_⟩
  obtain ⟨w, hw⟩ := ACris.pow_mul_mem_latticeQ n _ (ACris.embedding₂ ℂ_[l] l n x).2
  refine ⟨w, ?_⟩
  have h1 : Reformulated.AutPerF.BdRPlus.eval l (NC l) n (iotaF l x) =
      ((ACris.embedding₂ ℂ_[l] l n x : ACris.acrisQ ℂ_[l] l n) : Localization.Away ((l : ℕ) : AInf ℂ_[l] l) ⧸ ACris.kerAway ℂ_[l] l ^ n) := by
    have := ACris.evalₐ_iota (K := ℂ_[l]) (p := l) n x
    rw [ACris.iotaQ.eq_1] at this
    exact this
  rw [map_mul, map_pow, map_natCast, h1]
  exact hw.symm
end Formalism.BasicNotions.CmpTie.Incl
