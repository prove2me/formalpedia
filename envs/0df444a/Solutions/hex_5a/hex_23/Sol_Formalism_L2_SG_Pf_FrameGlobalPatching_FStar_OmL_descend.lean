-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmL.descend
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:57.370112+00:00
-- url     : https://prove2.me/submissions/4b5064e3-724d-48eb-820b-d7d2c45479a2

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Theorems.hex_04.hex_c6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmP_fvec_cs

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
open Formalism.L2.SG.Pf.ScalarFramePf (sF sF' isUnit_sF isUnit_sF')
theorem solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (c : Fin D.R.rS → (D.s.atP p).Ep) {v : (VS D).V}
    (h : baseChange₂ D p v ∈ Submodule.span (D.s.atP p).Ep (Set.range fun i => c i • baseChange₂ D p (F0.fvec i.castSucc))) :
    v ∈ F0.X := by
  by_contra hv
  obtain ⟨ℓ, hℓv, hℓX⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let Lp : Vp D p →ₗ[(D.s.atP p).Ep] (D.s.atP p).Ep :=
    { toFun := fun y => ∑ i, y i * (D.s.atP p).ιE (ℓ ((VS D).frame i))
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a y => by simp [Finset.mul_sum, mul_assoc] }
  have hb : ∀ x, Lp (baseChange₂ D p x) = (D.s.atP p).ιE (ℓ x) := by
    intro x
    have e : ℓ x = ∑ i, (VS D).frame.repr x i * ℓ ((VS D).frame i) := by
      conv_lhs => rw [← (VS D).frame.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [e, map_sum]
    simp only [Lp, LinearMap.coe_mk, AddHom.coe_mk, baseChange₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have hℓe : ∀ i : Fin D.R.rS, ℓ (F0.fvec i.castSucc) = 0 := by
    intro i
    have : ℓ (F0.fvec i.castSucc) ∈ F0.X.map ℓ :=
      Submodule.mem_map_of_mem (by rw [fvec_cs]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [hℓX] at this
    exact (Submodule.mem_bot _).1 this
  have hle : Submodule.span (D.s.atP p).Ep (Set.range fun i : Fin D.R.rS => c i • baseChange₂ D p (F0.fvec i.castSucc)) ≤
      LinearMap.ker Lp := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hb, hℓe, map_zero, smul_zero]
  have hz := hle h
  rw [LinearMap.mem_ker, hb] at hz
  exact hℓv ((D.s.atP p).ιE.injective (by rw [hz, map_zero]))
