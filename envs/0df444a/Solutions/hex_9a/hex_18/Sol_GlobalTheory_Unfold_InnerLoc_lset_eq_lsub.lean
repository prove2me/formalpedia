-- Prove2me | solution 1 for GlobalTheory.Unfold.InnerLoc.lset_eq_lsub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:13:45.777598+00:00
-- url     : https://prove2.me/submissions/abd8166e-c0a5-435c-a064-a1a70e0194b4

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Theorems.hex_2f.hex_16.Thm_GlobalTheory_FrameProj_localLattice_mono
import Theorems.hex_9b.hex_bd.Thm_GlobalTheory_FrameProj_localLattice_sup
import Theorems.hex_89.hex_e2.Thm_GlobalTheory_Unfold_InnerLoc_X_le_perp
import Theorems.hex_1a.hex_5b.Thm_GlobalTheory_Unfold_InnerLoc_bcP_mem_X
import Theorems.hex_f2.hex_fc.Thm_GlobalTheory_Unfold_InnerLoc_lrep_le_lsub
import Theorems.hex_6d.hex_07.Thm_GlobalTheory_Unfold_InnerLoc_mem_localLattice_lrep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
theorem solution {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Fr : LocNG.FrameD (locH Z p) D.R.rS)
    (hf : Fr.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) (Λ : LV D)
    (hΛ : Submodule.IsLattice D.host.E Λ) :
    (locH Z p).Lset (lattice₂ D Z.M p Λ) Fr.f = (locH Z p).Lset (lattice₂ D Z.M p (Lsub Λ G)) Fr.f := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, GlobalTheory.FrameProj.localLattice_mono Z p (lrep_le_lsub G Λ) (mem_localLattice_lrep Z p G Λ hΛ Fr hf x hx x.2), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 : (x : Vp D p) ∈ lattice₂ D Z.M p (Lrep Λ G) ⊔ lattice₂ D Z.M p (toO (VS D) (Xsp G)) := by
      rw [← GlobalTheory.FrameProj.localLattice_sup]
      exact GlobalTheory.FrameProj.localLattice_mono Z p (by unfold Lsub; exact inf_le_left) hx
    obtain ⟨y, hy, t, ht, hyt⟩ := Submodule.mem_sup.1 h1
    have htX : t ∈ (locH Z p).X Fr.f := by
      have hle : lattice₂ D Z.M p (toO (VS D) (Xsp G)) ≤ ((locH Z p).X Fr.f).restrictScalars (Z.M p).L.O := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u, hu, rfl⟩
        exact bcP_mem_X Z p G Fr hf u hu
      exact hle ht
    have hyx : y = (x : Vp D p) - t := by rw [← hyt]; abel
    have hyperp : y ∈ (locH Z p).perp ((locH Z p).X Fr.f) := by
      rw [hyx]
      exact Submodule.sub_mem _ x.2 (X_le_perp Z p Fr htX)
    refine ⟨⟨y, hyperp⟩, GlobalTheory.FrameProj.localLattice_mono Z p (by unfold Lrep; exact inf_le_left) hy, ?_⟩
    unfold Loc.HermSp.mkW
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
    have e : (((⟨y, hyperp⟩ : ↥((locH Z p).perp ((locH Z p).X Fr.f))) - x :
        ↥((locH Z p).perp ((locH Z p).X Fr.f))) : Vp D p) = -t := by
      rw [Submodule.coe_sub]
      show y - (x : Vp D p) = -t
      rw [hyx]; abel
    rw [Submodule.subtype_apply, e]
    exact Submodule.neg_mem _ htX
