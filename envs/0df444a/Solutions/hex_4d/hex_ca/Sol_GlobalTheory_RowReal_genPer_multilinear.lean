-- Prove2me | solution 1 for GlobalTheory.RowReal.genPer_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:27:09.683712+00:00
-- url     : https://prove2.me/submissions/56b50b61-68f7-4e2f-a120-c76b27ee87fd

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_0a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPerMultilinear
import Theorems.hex_c7.hex_92.Thm_GlobalTheory_RowReal_genPer_col_add
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_RowReal_genPer_col_smul
import Theorems.hex_b3.hex_3a.Thm_GlobalTheory_RowReal_genPer_row_add
import Theorems.hex_f0.hex_fb.Thm_GlobalTheory_RowReal_genPer_row_smul
import Theorems.hex_31.hex_67.Thm_GlobalTheory_RowReal_genPer_xi_add
import Theorems.hex_5a.hex_4a.Thm_GlobalTheory_RowReal_genPer_xi_smul
import Theorems.hex_6d.hex_05.Thm_GlobalTheory_RowReal_genPer_eta_add
import Theorems.hex_e6.hex_4f.Thm_GlobalTheory_RowReal_genPer_eta_smul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)
  (t : T) (a : Fin ch.n) (M : Vol ch.G) (d : PureDat ch.G t) (y : (R.HX t).H)
namespace GlobalTheory.RowReal
theorem _root_.solution (hc : ∀ Q ξ η, GenConv ch t a M d y Q ξ η) :
    ∃ Φ : MultilinearMap ℂ (fun j : Fin D.R.m => PolF D (ch.G.V (.top ((j : ℕ) + 1))).rank (ch.G.V (.top j)).rank)
      (MultilinearMap ℂ (fun i : Fin D.R.m => PolF D (ch.G.V (.grid i D.R.m)).rank (ch.G.V (.grid ((i : ℕ) + 1) D.R.m)).rank)
        (Module.Dual ℂ (GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.coefPlus ch.G ch.W.θ).W →ₗ[ℂ] Module.Dual ℂ R.cX.W →ₗ[ℂ] ℂ)),
      ∀ Q ξ η, Φ Q.1 Q.2 ξ η = genPer ch t a M d y Q ξ η := by
  refine ⟨
    { toFun := fun Q1 =>
        { toFun := fun Q2 => LinearMap.mk₂ ℂ (fun ξ η => genPer ch t a M d y (Q1, Q2) ξ η)
            (fun ξ ξ' η => genPer_xi_add ch t a M d y hc _ ξ ξ' η)
            (fun c ξ η => genPer_xi_smul ch t a M d y _ c ξ η)
            (fun ξ η η' => genPer_eta_add ch t a M d y hc _ ξ η η')
            (fun c ξ η => genPer_eta_smul ch t a M d y _ c ξ η)
          map_update_add' := fun Q2 i x x' => LinearMap.ext fun ξ => LinearMap.ext fun η =>
            genPer_row_add ch t a M d y hc Q1 Q2 i x x' ξ η
          map_update_smul' := fun Q2 i c x => LinearMap.ext fun ξ => LinearMap.ext fun η =>
            genPer_row_smul ch t a M d y Q1 Q2 i c x ξ η }
      map_update_add' := fun Q1 i x x' => MultilinearMap.ext fun Q2 => LinearMap.ext fun ξ => LinearMap.ext fun η =>
        genPer_col_add ch t a M d y hc Q1 Q2 i x x' ξ η
      map_update_smul' := fun Q1 i c x => MultilinearMap.ext fun Q2 => LinearMap.ext fun ξ => LinearMap.ext fun η =>
        genPer_col_smul ch t a M d y Q1 Q2 i c x ξ η }, fun Q ξ η => rfl⟩
end GlobalTheory.RowReal
