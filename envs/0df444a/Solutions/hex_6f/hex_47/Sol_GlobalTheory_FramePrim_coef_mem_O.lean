-- Prove2me | solution 1 for GlobalTheory.FramePrim.coef_mem_O
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:41.941995+00:00
-- url     : https://prove2.me/submissions/8a585351-9ad7-40e1-b7a2-b75d063700d7

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLocGlob
import Definitions.hex_bf.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicFrameVectorPrimitiveInInnerLattice
import Theorems.hex_37.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_X_le_perp
import Theorems.hex_e2.hex_20.Thm_Formalism_MainNotions_BridgeLemma_z_mem_perp
import Theorems.hex_53.hex_44.Thm_GlobalTheory_FramePrim_exists_shift_inv
import Theorems.hex_4d.hex_c7.Thm_GlobalTheory_FramePrim_mkW_mem_of_mem_img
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FramePrim
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
  [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V]
  [Module E V] {H : HermSp M V} {r : ℕ}
theorem solution (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f)) (hL : Fr.IsInner L)
    (n : V ≃ₗ[E] V) (hn : n ∈ Fr.N) (d : E) (x : V) (hx : x ∈ H.X Fr.f)
    (h : d • Fr.z + x ∈ img n (Fr.LamStd L)) : d ∈ M.L.O := by
  obtain ⟨xz, hxz, hxzL, hprim⟩ := hL.2.2
  have hvp : d • Fr.z + x ∈ H.perp (H.X Fr.f) :=
    Submodule.add_mem _ (Submodule.smul_mem _ d (Formalism.MainNotions.BridgeLemma.z_mem_perp Fr))
      (Formalism.MainNotions.BridgeLemma.X_le_perp Fr hx)
  have hB := mkW_mem_of_mem_img Fr L n hn ⟨_, hvp⟩ h
  have e : H.mkW Fr.f ⟨_, hvp⟩ = d • H.mkW Fr.f xz := by
    rw [← map_smul]
    unfold HermSp.mkW
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    show ((d • Fr.z + x) - d • (xz : V)) ∈ H.X Fr.f
    rw [hxz, add_sub_cancel_left]
    exact hx
  by_contra hd
  obtain ⟨s, hs, w, hw, hsw⟩ := exists_shift_inv M.L d hd
  have hyL : H.mkW Fr.f ((d + s) • xz) ∈ L := by
    rw [map_smul, add_smul, ← e]
    exact L.add_mem hB (L.smul_mem (⟨s, hs⟩ : M.L.O) hxzL)
  have hmk : H.mkW Fr.f xz = ((⟨w, hw⟩ : M.L.O) : E) • H.mkW Fr.f ((d + s) • xz) := by
    rw [map_smul, smul_smul, mul_comm, hsw, one_smul]
  obtain ⟨b, hb⟩ := (hprim ⟨w, hw⟩ ((d + s) • xz) hyL hmk).exists_right_inv
  have hb' : w * (b : E) = 1 := by simpa using congrArg Subtype.val hb
  have hds : d + s = (b : E) := by
    calc d + s = (d + s) * (w * (b : E)) := by rw [hb', mul_one]
      _ = ((d + s) * w) * (b : E) := by ring
      _ = (b : E) := by rw [hsw, one_mul]
  apply hd
  have : d = (b : E) - s := by rw [← hds]; ring
  rw [this]
  exact M.L.O.sub_mem b.2 hs
