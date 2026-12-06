-- Prove2me | solution 2 for GlobalTheory.LevelVecNorm.NormFac.norm_omegaG_mul_omegaQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:37.20852+00:00
-- url     : https://prove2.me/submissions/53c090b2-cea4-4347-b68d-31d292f332a0

import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_94.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormFiniteThetaDatumEqIndicatorProduct
import Theorems.hex_b7.hex_cc.Thm_GlobalTheory_LevelVecNorm_NormFac_exists_GL_iff
import Theorems.hex_a7.hex_c0.Thm_GlobalTheory_LevelVecNorm_NormFac_locH_of_mem
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_LevelVecNorm_NormFac_locH_of_not
import Theorems.hex_28.hex_3a.Thm_GlobalTheory_LevelVecNorm_NormFac_norm_omegaQ
import Theorems.hex_1e.hex_9c.Thm_GlobalTheory_LevelVecNorm_NormFac_norm_omegaG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
open GlobalTheory GlobalTheory.LevelVecNorm GlobalTheory.LevelVecNorm.NormFac
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LevelVecNorm.NormFac
theorem _root_.solution {D : D7} {b a r t : ℕ} (hr : r ≤ a) (har : a = r) (Pg Q : Finset (Pl D.host.E))
    (Hl : ∀ PP : ↥Pg, Subgroup (GL (Fin r) (kP PP.1))) (cl : ∀ PP : ↥Pg, Hl PP →* ℂˣ)
    (m : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (y : ∀ PP : Pl D.host.E, Matrix (Fin b) (Fin a) (kP PP)) :
    ‖omegaG (Lev.datY a r t 0 hr Pg ∅ (LevelP.ofLocal Hl cl) (fun _ _ => 1) (fun _ => 1) Lev.Frm.B) m y *
        omegaQ Q a m (-1) y‖ = ∏ PP ∈ Pg ∪ Q, suppInd r (locH Pg Hl PP) (y PP) := by
  subst a
  rw [norm_mul, norm_omegaG, norm_omegaQ, ite_zero_mul_ite_zero, mul_one]
  unfold suppInd
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  by_cases hc : ∀ PP ∈ Pg ∪ Q, LowZero r (y PP) ∧
      ∃ g ∈ locH Pg Hl PP, ((g : GL (Fin r) (kP PP)) : Matrix (Fin r) (Fin r) (kP PP)) = topL r (y PP)
  · rw [if_pos hc, if_pos]
    refine ⟨fun PP hP => ?_, fun PP hP => ?_⟩
    · have h1 := hc PP (Finset.mem_union_left _ hP)
      rwa [locH_of_mem Pg Hl hP] at h1
    · have h1 := hc PP (Finset.mem_union_right _ hP)
      refine ⟨h1.1, ?_⟩
      obtain ⟨g, -, hg⟩ := h1.2
      exact (exists_GL_iff _).1 ⟨g, hg⟩
  · rw [if_neg hc, if_neg]
    rintro ⟨hA, hB⟩
    apply hc
    intro PP hP
    by_cases hg : PP ∈ Pg
    · rw [locH_of_mem Pg Hl hg]
      exact hA PP hg
    · rw [locH_of_not Pg Hl hg]
      have hq : PP ∈ Q := (Finset.mem_union.1 hP).resolve_left hg
      obtain ⟨g, hg'⟩ := (exists_GL_iff _).2 (hB PP hq).2
      exact ⟨(hB PP hq).1, g, Subgroup.mem_top _, hg'⟩
end GlobalTheory.LevelVecNorm.NormFac
