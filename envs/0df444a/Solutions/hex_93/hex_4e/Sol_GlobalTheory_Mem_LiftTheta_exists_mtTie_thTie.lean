-- Prove2me | solution 1 for GlobalTheory.Mem.LiftTheta.exists_mtTie_thTie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:41:14.829789+00:00
-- url     : https://prove2.me/submissions/919f4f57-168f-40e1-b722-0523adbae069

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_35.hex_46.Thm_GlobalTheory_Mem_LiftForms_exists_mtTie_coord
import Theorems.hex_29.hex_6a.Thm_GlobalTheory_Mem_LiftTheta_exists_thTie_of_coord
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A)
theorem solution {s : ℕ} (X0 : BaseLevelRowSide D) (hC : R.Char F) (hOk : A.fam.Ok s) (hZ : R.LRatZ F) (hS : R.LStable F)
    (hU : R.LUnif) (hL : R.LLevelW F) (hT : R.LTheta F) (hR : R.LRatTh F) (Y : RowsTie R F X0) :
    ∃ eMt jW, MtTie D A F.P0 F.ψ0 (R.toCx F).zs Y.tup eMt ∧
      ThTie D A (P0 := F.P0) (ψ0 := F.ψ0) (Zs := (R.toCx F).zs) ((R.toCx F).data F.cr false) Y.tup eMt jW ∧
      (∀ (i : Fin D.R.m) (t : T) x, Y.eV i t (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (eMt i t x)) =
        R.jV i t (LiftForms.lvlForm (A.fam.L i t).S (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ x)) ∧
      ∀ i y, Y.eW i (jW i y) = goodForm R F false i y := by
  have h := LiftForms.exists_mtTie_coord R F X0 hC hOk hZ hS Y
  refine h.elim fun e he => ?_
  have h' := exists_thTie_of_coord R F X0 hOk hU hL hT hR Y e he.1 fun i t => (he.2 i t).1
  exact h'.elim fun jW hj => ⟨e, jW, he.1, hj.1, fun i t => (he.2 i t).1, hj.2⟩
