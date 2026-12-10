-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.ioD_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:25.011776+00:00
-- url     : https://prove2.me/submissions/9b46925a-f652-4f08-8975-3859b1147977

import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDChain
import Theorems.hex_92.hex_6e.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_ioD_X
import Theorems.hex_53.hex_15.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lev_succ
import Theorems.hex_09.hex_18.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_phiS_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]
  {β : GlobalTheory X} (j : Fin (numSeg X.TT)) (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution (a : Fin (2 * segS X.TT j + 1)) (b : Fin X.m) :
    ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (MvPolynomial.X (a, b))) =
      monomial (Finsupp.single (phiS X j (a.succ, Fin.natAdd 1 b)) (PS X j a.succ)) 1 := by
  rw [phiS_succ X j C0 CE1 CE2 a b,
    show PS X j a.succ = symLev X.p C0 CE1 CE2 X j (Sum.inl (a.castSucc, b)) from lev_succ X j C0 CE1 CE2 a b,
    ← X_pow_eq_monomial, rename_X]
  exact ioD_X j _
end Formalism.MainNotions.ColumnSystems.Pf.ColF
