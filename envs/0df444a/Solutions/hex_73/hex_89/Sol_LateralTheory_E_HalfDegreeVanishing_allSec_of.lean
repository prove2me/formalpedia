-- Prove2me | solution 1 for LateralTheory.E.HalfDegreeVanishing.allSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:00.917611+00:00
-- url     : https://prove2.me/submissions/0283b909-be06-43c8-a3f3-2fd24696c31c

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
import Theorems.hex_68.hex_95.Thm_LateralTheory_E_HalfDegreeVanishing_cond
import Theorems.hex_4f.hex_20.Thm_LateralTheory_E_HalfDegreeVanishing_wb_mulVec
import Theorems.hex_2e.hex_4d.Thm_LateralTheory_E_HalfDegreeVanishing_um_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))
namespace LateralTheory.E.HalfDegreeVanishing
theorem _root_.solution {n : ℕ} {X : Scheme.{0}} (x : Sx (PB (bsumOf V W)) n X) (h : Second V W x) : AllSec V W x := by
  intro i
  have f : (0 : Fin (n + 1)) ⟶ i := homOfLE (Fin.zero_le i)
  have e := ((pv V W x).map f).2
  rw [cond] at e
  have e2 := congrArg (wb (a := a)) e
  rw [wb_mulVec] at e2
  let gh : GL (Fin b) (Scheme.Γ.obj (op X)) := (pw W (pe V W x)).map f
  refine um_of _ _ (gh⁻¹.val * (((pv V W x).map f).1.2 : Scheme.Γ.obj (op X)) • (1 : Matrix (Fin b) (Fin b) _)) ?_ h
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e3 : gh.val.mulVec (wb (a := a) ((pv V W x).obj 0).1) =
      (((pv V W x).map f).1.2 : Scheme.Γ.obj (op X)) • wb (a := a) ((pv V W x).obj i).1 := e2
  rw [← e3, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rfl
end LateralTheory.E.HalfDegreeVanishing
