-- Prove2me | solution 1 for GlobalTheory.SeeConjReord.reord_rTup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:36:38.872623+00:00
-- url     : https://prove2.me/submissions/eb4814ba-43d2-4164-8f10-87afa65e5dbd

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameReorderingLevelData
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_SeeConjReord_bc_pmat
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_SeeConjReord_conj_pmat
import Theorems.hex_7f.hex_de.Thm_GlobalTheory_SeeConjReord_fperm_castLE
import Theorems.hex_f1.hex_74.Thm_GlobalTheory_SeeConjReord_rankBlock_val_eq_submatrix_of_le_rank
import Theorems.hex_08.hex_f2.Thm_GlobalTheory_SeeConjReord_redFn_mul_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeConjReord
open Matrix Formalism.L2.Herm
variable {D : D7}
theorem solution {n : ℕ} (L : LevDat D.host.E ℂ n) (hn : n ≤ L.r) (β : GL (Fin n) (EAf D))
    (π : Equiv.Perm (Fin L.r)) (x : GL (Fin n) (EAf D)) :
    reord π (rTup (β * intGL _ _ n (pmat _ (fperm L.hr hn π))) L x) = rTup β L x := by
  funext PP
  apply Units.ext
  ext a b
  show (upperLeftBlock L.hr (redFn (β * intGL _ _ n (pmat _ (fperm L.hr hn π))) PP.1 x)).1 (π a) (π b) =
    (upperLeftBlock L.hr (redFn β PP.1 x)).1 a b
  rw [rankBlock_val_eq_submatrix_of_le_rank L.hr hn, rankBlock_val_eq_submatrix_of_le_rank L.hr hn, redFn_mul_int, bc_pmat]
  simp only [Matrix.submatrix_apply]
  rw [conj_pmat, fperm_castLE, fperm_castLE]
