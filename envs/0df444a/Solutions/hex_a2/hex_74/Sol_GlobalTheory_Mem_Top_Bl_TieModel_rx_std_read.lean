-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.TieModel.rx_std_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:01:11.966499+00:00
-- url     : https://prove2.me/submissions/3c9fd192-88c6-469a-b54b-3195f1fafda2

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Theorems.hex_9d.hex_e4.Thm_GlobalTheory_Mem_Top_Bl_TieModel_exists_matEq
import Theorems.hex_6c.hex_97.Thm_P2M_GlobalTheory_Mem_Top_Bl_TieModel_gram_X__7b8465317619
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TieModel
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2 NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.Top.Bl.TieModel
theorem _root_.solution {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
    {p0 : BaseLevelRowSide (w.D Z)} {t : RowsT K w Z Wt p0} (x : RXs t) :
    ∃ c : VV B.LL B.wts.sgTrue → t.r.z.R.cX.W, ∀ (h : Bridge.Gf (w.st Z).toD7.sp.X'), ∃ y : UAd B.sp.cm (B.R.N B.R.m - 1),
      ∀ (s : R3.TupU w.I (R3.usedOf w.I T Wt)) (φ : (mtildeKGSD (Pr := B.primes w.px) B.wts w.I.Ch w.I.sel s.1).EqFun),
        t.r.z.R.B.jR s ((mtildeKGSD (Pr := B.primes w.px) B.wts w.I.Ch w.I.sel s.1).res (mtildeKOk _ _ _ _ t.hX) φ) h =
          c (φ.1 (decoPt (F := B.fields.F) (E := B.fields.E) B.sp.cm _ ∅ (rowSG (B.primes w.px) w.I.sel s.1) (QuotientGroup.mk y))) := by
  obtain ⟨c, -, hc, -⟩ := x.std.1
  refine ⟨c, fun h => ?_⟩
  have hr : (w.st Z).toD7.sp.X'.rank = B.R.N B.R.m - 1 := by rw [(w.st Z).toD7.sp.X'_rank, rank_X'_eq]; rfl
  obtain ⟨y, hy⟩ := exists_matEq (D := (w.st Z).toD7) _ hr (gram_X' w) h
  refine ⟨y, fun s φ => hc B.sp.cm s (⟨mtildeKOk _ _ _ _ t.hX⟩, φ) h y ?_⟩
  rw [t.r.z.lev.beta.2]
  exact hy
end GlobalTheory.Mem.Top.Bl.TieModel
