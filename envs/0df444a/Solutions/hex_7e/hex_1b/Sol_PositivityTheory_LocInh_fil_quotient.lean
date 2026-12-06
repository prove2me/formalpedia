-- Prove2me | solution 1 for PositivityTheory.LocInh.fil_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:42:41.501859+00:00
-- url     : https://prove2.me/submissions/f269f743-223a-4b6d-8de9-7ff3c8edcca2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_3b.hex_1b.Thm_PositivityTheory_LocInh_filq_exists_aD
import Theorems.hex_e5.hex_da.Thm_PositivityTheory_LocInh_filq_aD_mem_iff
import Theorems.hex_12.hex_ab.Thm_PositivityTheory_LocInh_filq_t_eq
import Theorems.hex_21.hex_66.Thm_PositivityTheory_LocInh_filq_tie_fil
import Theorems.hex_fd.hex_9b.Thm_P2M_PositivityTheory_LocInh_filq___eq_1828a7942459
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e6.hex_50.Thm_PositivityTheory_LocInh_tie_a
import Theorems.hex_da.hex_cc.Thm_PositivityTheory_LocInh_tie_fil_zero
import Theorems.hex_83.hex_91.Thm_PositivityTheory_LocInh_tie_t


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
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
namespace PositivityTheory.LocInh
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P),
    LocTied6 l P AI → ∀ (J : ThetaL P AI) (n : ℕ),
    (∀ x ∈ (P.PD (botExt l)).Fil 0, ∃ (k : ℕ) (a : Ainf l),
      (l : P.R.BdR) ^ k * x - P.ιB (AI.ιA a) ∈ (P.PD (botExt l)).Fil (n : ℤ)) ∧
    (∀ a : Ainf l, P.ιB (AI.ιA a) ∈ (P.PD (botExt l)).Fil (n : ℤ) ↔ AI.ξ ^ n ∣ a) ∧
    (∃ w ∈ (P.PD (botExt l)).Fil 0, P.ιB P.tB = P.ιB (AI.ιA AI.ξ) * w ∧
      J.θ w = ((AI.ζ 1 : OC l) : PadicComplex l) - 1) := by
  intro l _ P AI T J n
  refine ⟨fun x hx => ?_, fun a => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (tie_fil_zero T _ x).1 hx
    obtain ⟨k, a, h⟩ := filq_exists_aD y n
    refine ⟨k, a, (filq_tie_fil T _ n ?_).2 h⟩
    rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, hy, tie_a]
  · exact (filq_tie_fil T _ n (tie_a T a)).trans (filq_aD_mem_iff AI a n)
  · obtain ⟨w, hw, hθ⟩ := filq_t_eq AI
    have h := T.eD.apply_symm_apply (algebraMap (Per6.BdRp l) (Per6.BdR l) w)
    refine ⟨_, (tie_fil_zero T _ _).2 ⟨w, h⟩, T.eD.injective ?_, ?_⟩
    · rw [map_mul, h, tie_t, tie_a, hw, map_mul]
    · have e : ((AI.ζ 1 : OC l) : PadicComplex l) - 1 = ((P.ζQ 1 - 1 : Om l) : PadicComplex l) := by
        rw [AI.ζ_eq, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_one]
      rw [e] at hθ ⊢
      exact filq_θ_eq T J h hθ
end PositivityTheory.LocInh
