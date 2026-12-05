-- Prove2me | solution 1 for GlobalTheory.LvT.Built.Model.KerInh.kk_rep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:16:02.109235+00:00
-- url     : https://prove2.me/submissions/7a07dcd5-459c-4e61-b2d0-7afe957663dd

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_65.hex_5c.Thm_GlobalTheory_LvT_Built_Model_KerInh_mv_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
variable {D : D7} {u : D.what₂.Word} (B : Dat D u)
theorem solution (i : ℕ) (h0 : (B.I.S i).Free) (h1 : (B.I.S (i+1)).Free) (c : (B.I.S i).Cl) (c' : (B.I.S (i+1)).Cl) (F : B.V i) :
    kk B i c.1 c'.1 ((B.I.S i).rep c) ((B.I.S (i + 1)).rep c') F = MvPolynomial.aeval (id1 (R := D.what₂.LL)) F.1 • extV D.what₂.LL (B.lam (i+1)) := by
  unfold kk
  rw [mv_rep _ h0, mv_rep _ h1, inv_one, map_one, map_one]
  rfl
