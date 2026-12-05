-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.pSt_same
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:26.55148+00:00
-- url     : https://prove2.me/submissions/872afab8-7923-48dd-aaf3-617bcce37017

import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [Zero K]
theorem solution (bs : List (K × ℕ)) (hbs : ∀ b ∈ bs, 1 ≤ b.2) (i j : ℕ) (hi : i < (bs.map Prod.snd).sum)
    (hj : j < (bs.map Prod.snd).sum) (h : pSt bs i = pSt bs j) :
    pSz bs i = pSz bs j ∧ pTau bs i = pTau bs j := by
  induction bs generalizing i j with
  | nil => simp at hi
  | cons b bs ih =>
    obtain ⟨t, s⟩ := b
    have hs : 1 ≤ s := hbs (t, s) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hi hj
    by_cases hi' : i < s <;> by_cases hj' : j < s
    · simp [pSz, pTau, hi', hj']
    · simp only [pSt, hi', hj', if_true, if_false] at h; omega
    · simp only [pSt, hi', hj', if_true, if_false] at h; omega
    · simp only [pSt, hi', hj', if_false] at h
      obtain ⟨e1, e2⟩ := ih (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) (i - s) (j - s) (by omega) (by omega)
        (by omega)
      simp [pSz, pTau, hi', hj', e1, e2]
