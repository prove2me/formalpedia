-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.col_sym_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:49:12.213277+00:00
-- url     : https://prove2.me/submissions/05b58353-a4f0-4cd5-8afb-4213c7333c0d

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_2c.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProd
import Theorems.hex_ec.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_monomial_sum_eq_prod
import Theorems.hex_36.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_colPsiS_X
import Theorems.hex_18.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_col_tan_eq
import Theorems.hex_2f.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_symbol_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ) (I'' : ℤ → Finset (Fin X.m))
variable {vecc : Fin (2 * segS X.TT j + 1) → Bool} {B : Fin (2 * segS X.TT j + 1) → ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h : PH vecc B ka (nuS C0 CE1 CE2 mu X β j)) (c : ℤ) :
    rename (phiS X j) (powSubst X.p (LLseg X j) (zS X j)
        (plTanCol O (muP (nuS C0 CE1 CE2 mu X β j) ka) c (Jc (nuS C0 CE1 CE2 mu X β j) (2 * segS X.TT j + 1) c (I'' c)))) =
      monomial (plS C0 CE1 CE2 mu X β j c) 1 *
        ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (Kcol (KK O) ka c (2 * segS X.TT j + 1) (I'' c))) := by
  have e := symbol_eq h O (colPsiS X O j) c (I'' c)
  have e' : rename (phiS X j) (powSubst X.p (LLseg X j) (zS X j)
        (plTanCol O (muP (nuS C0 CE1 CE2 mu X β j) ka) c (Jc (nuS C0 CE1 CE2 mu X β j) (2 * segS X.TT j + 1) c (I'' c)))) = _ := e
  rw [e', col_tan_eq]
  congr 1
  unfold plS
  rw [monomial_sum_eq_prod, Finset.prod_range]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hc : nuS C0 CE1 CE2 mu X β j t.val < c ∧ c ≤ nuS C0 CE1 CE2 mu X β j (t.val + 1)
  · rw [if_pos hc, if_pos hc]
    unfold xOf
    rw [dif_pos t.isLt, colPsiS_X, X_pow_eq_monomial]
  · rw [if_neg hc, if_neg hc]
    rfl
end Formalism.MainNotions.ColumnSystems.Pf
