-- Prove2me | solution 1 for GlobalTheory.HL.GCoordEx.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:08:06.723951+00:00
-- url     : https://prove2.me/submissions/62871f8b-9bca-46e5-a3b1-4bbe22f7b78d

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Definitions.hex_b3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDifferentEqLocalGenerator
import Definitions.hex_08.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPair
import Theorems.hex_ec.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_R1_dual_of_flag
import Theorems.hex_9c.hex_60.Thm_GlobalTheory_HL_GCoordEx_cval_E
import Theorems.hex_3e.hex_d7.Thm_GlobalTheory_HL_GCoordEx_cval_ne
import Theorems.hex_b5.hex_b6.Thm_GlobalTheory_HL_GCoordEx_cval_unit_fin
import Theorems.hex_ee.hex_4a.Thm_GlobalTheory_HL_GCoordEx_eL_bcP
import Theorems.hex_2f.hex_48.Thm_GlobalTheory_HL_GCoordEx_frFac_mul
import Theorems.hex_12.hex_fc.Thm_GlobalTheory_HL_GCoordEx_gram_bL
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_HL_GCoordEx_h_eqG
import Theorems.hex_50.hex_8d.Thm_GlobalTheory_HL_GCoordEx_loc_dual
import Theorems.hex_fe.hex_94.Thm_GlobalTheory_HL_GCoordEx_loc_ex
import Theorems.hex_b6.hex_92.Thm_GlobalTheory_HL_GCoordEx_loc_iso
import Theorems.hex_06.hex_05.Thm_GlobalTheory_HL_GCoordEx_split_fin
import Theorems.hex_bf.hex_70.Thm_GlobalTheory_HL_GCoordEx_split_isSome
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GCoordEx
open ValuativeRel
variable {D : D7}
theorem solution (D : D7) (Z : LocDat D) (N N' : ℕ) (hN : 0 < N) (hN' : 0 < N')
    (F00 : LFlag (VS D) D.R.rS (N : D.host.E)) (F'0 : LFlag (VS D) D.R.rS (N' : D.host.E))
    (FP : ∀ p : PlF D, Formalism.MainNotions.S.LocNG.FPair (locH Z p) D.R.rS)
    (hFP : ∀ p, AtBase Z p F00 F'0 N N' (FP p) ∧ (FP p).RelG (Formalism.MainNotions.S.LocNG.theta (Z.M p))) :
    ∃ G : GFrames (placesOf Z) D.R.rS D.R.k, Nonempty (GCoord Z F00 F'0 FP G) := by
  obtain ⟨y, hy⟩ := Formalism.L2.SG.Pf.Cnt.R1.dual_of_flag D hN F00.fl
  obtain ⟨y', hy'⟩ := Formalism.L2.SG.Pf.Cnt.R1.dual_of_flag D hN' F'0.fl
  have hloc : ∀ p, ∃ S : Frames (Z.M p).L D.R.rS D.R.k,
      S.Hm = Matrix.of (fun i j => (locH Z p).h (bL D p i) (bL D p j)) ∧
      S.es = (fun j : Fin D.R.rS => (bL D p).equivFun
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (j : ℕ))) • baseChange₂ D p (y j))) ∧
      S.es' = (fun j : Fin D.R.rS => (bL D p).equivFun
        (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (j : ℕ))) • baseChange₂ D p (y' j))) ∧
      S.gg = (Z.M p).split.isSome ∧ ∃ c : WCoord (FP p) S, c.e = (bL D p).equivFun := by
    intro p
    obtain ⟨⟨hA, hB, -, -⟩, hR⟩ := hFP p
    refine loc_ex (Z.agree p).1 (locH Z p) D.R.rS D.R.k (FP p) hR (bL D p) _ _ ?_ ?_ ?_ ?_
    · intro a j; rw [hA]; exact loc_dual Z p F00.fl y hy a j
    · intro a j; rw [hB]; exact loc_dual Z p F'0.fl y' hy' a j
    · intro i j; exact loc_iso Z p _ _ F00.fl y hy i j
    · intro i j; exact loc_iso Z p _ _ F'0.fl y' hy' i j
  choose S hS using hloc
  choose W hW using fun p => (hS p).2.2.2.2
  have heq : ∀ p, (bL D p).equivFun = eL D p := fun p => Module.Basis.equivFun_ofEquivFun _
  refine ⟨
    { Hm := HmG D
      f := fun a => eG D (frame F00 a)
      f' := fun a => eG D (frame F'0 a)
      es := fun a => eG D (y a)
      es' := fun a => eG D (y' a)
      c := fun p => Units.mk0 (cval Z p) (cval_ne Z p)
      S := S
      Hm_eq := fun p => by rw [(hS p).1, gram_bL]; rfl
      f_eq := ?_
      f'_eq := ?_
      es_eq := ?_
      es'_eq := ?_
      c_unit := ?_
      gg_fin := ?_ }, ⟨
    { e := eG D
      h_eq := h_eqG
      f_eq := fun a => rfl
      f'_eq := fun a => rfl
      c := W
      compat := ?_
      c_eq := ?_ }⟩⟩
  · intro p a
    obtain ⟨⟨hA, -, -, -⟩, -⟩ := hFP p
    rw [(W p).f_eq, hW p, hA, heq, ← eL_bcP Z]
    show algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (a : ℕ))) •
      eL D p (frFac Z.δ p a • baseChange₂ D p (frame F00 a)) = eL D p (baseChange₂ D p (frame F00 a))
    rw [LinearEquiv.map_smul, smul_smul, frFac_mul, one_smul]
  · intro p a
    obtain ⟨⟨-, hB, -, -⟩, -⟩ := hFP p
    rw [(W p).f'_eq, hW p, hB, heq, ← eL_bcP Z]
    show algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (cval Z p ^ (D.R.rS - (a : ℕ))) •
      eL D p (frFac Z.δ p a • baseChange₂ D p (frame F'0 a)) = eL D p (baseChange₂ D p (frame F'0 a))
    rw [LinearEquiv.map_smul, smul_smul, frFac_mul, one_smul]
  · intro p a
    rw [(hS p).2.1]
    show (bL D p).equivFun _ = _
    rw [heq, LinearEquiv.map_smul, eL_bcP Z]
    rfl
  · intro p a
    rw [(hS p).2.2.1]
    show (bL D p).equivFun _ = _
    rw [heq, LinearEquiv.map_smul, eL_bcP Z]
    rfl
  · exact cval_unit_fin Z
  · refine (split_fin D).subset ?_
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    rw [← split_isSome Z p, ← (hS p).2.2.2.1]
    exact hp
  · intro p x
    have h1 := congrArg (fun e : Vp D p ≃ₗ[(D.s.atP p).Ep] (Fin (D.R.k + 2 * D.R.rS + 1) → (D.s.atP p).Ep) =>
      e (baseChange₂ D p x)) ((hW p).trans (heq p))
    exact h1.trans (eL_bcP Z p x)
  · intro p
    show algebraMap _ _ (cval Z p) = _
    rw [cval_E]
