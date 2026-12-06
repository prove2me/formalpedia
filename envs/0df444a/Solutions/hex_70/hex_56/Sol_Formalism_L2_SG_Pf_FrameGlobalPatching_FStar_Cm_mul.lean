-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Cm_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T01:52:44.899691+00:00
-- url     : https://prove2.me/submissions/6c1b9745-78b6-4a23-8d7c-37abeed4097d

import Mathlib
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.BBTie Formalism.L2.SG.Pf.GeneratorChange
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem solution (ξ η : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E)) :
    Cm Zd p ξ * Cm Zd p η = Cm Zd p (ξ * η) := by
  have hmul : ∀ b, uF Zd p b * uFi Zd p b = 1 := fun b => by
    simpa [uFi] using (uF_unit Zd p b).unit.val_inv
  have hdiag : Matrix.diagonal (uF Zd p) * Matrix.diagonal (uFi Zd p) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun b => uF Zd p b * uFi Zd p b) = fun _ => 1 := funext hmul
    rw [h1, Matrix.diagonal_one]
  let f : 𝓞 D.host.E →+* (D.s.atP p).Ep := (D.s.atP p).ιE.comp (algebraMap (𝓞 D.host.E) D.host.E)
  have hf : ∀ M : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E),
      M.map (fun x => (D.s.atP p).ιE (x : D.host.E)) = M.map f := fun _ => rfl
  simp only [Cm, hf, Matrix.map_mul]
  calc Matrix.diagonal (uFi Zd p) * ξ.map f * Matrix.diagonal (uF Zd p) *
        (Matrix.diagonal (uFi Zd p) * η.map f * Matrix.diagonal (uF Zd p))
      = Matrix.diagonal (uFi Zd p) * ξ.map f *
          (Matrix.diagonal (uF Zd p) * Matrix.diagonal (uFi Zd p)) *
          η.map f * Matrix.diagonal (uF Zd p) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (uFi Zd p) * (ξ.map f * η.map f) * Matrix.diagonal (uF Zd p) := by
          rw [hdiag, Matrix.mul_one]; simp only [Matrix.mul_assoc]
