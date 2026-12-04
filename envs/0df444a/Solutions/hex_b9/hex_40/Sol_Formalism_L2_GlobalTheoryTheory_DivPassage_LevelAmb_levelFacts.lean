-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.levelFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:14:12.812948+00:00
-- url     : https://prove2.me/submissions/2070843c-0753-4656-b231-c28462fd3e5d

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_8e.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_partLat_le
import Theorems.hex_05.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_span_partLat
import Theorems.hex_8b.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_nat_smul_ne_zero
import Theorems.hex_4e.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_frame_scale_unit
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_eb.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_dual_numbers
import Theorems.hex_3a.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_emb_numbers
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
open Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
theorem _root_.solution [IsTotallyComplex K] {D : ℕ} (ι : Matrix (Fin A.Dg) (Fin D) K) (ep : Matrix (Fin A.Dg) (Fin A.Dg) K)
    (h : ℕ) (XE : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ) (RR : Submodule (𝓞 K) (Fin D → K))
    (hF : A.FramesG) (hL : A.LatG) (hE : A.EmbAt ι ep h XE) (hS : A.SandAt ι ep h RR) (hh : 0 < h)
    (hne : A.partLat ep ≠ ⊥) :
    A.img ι RR ≠ ⊥ ∧
    Formalism.HN.muDef (Pi.basisFun K (Fin D)) XE RR =
      Formalism.HN.muDef (Pi.basisFun K (Fin A.Dg)) (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg) (A.img ι RR) ∧
    Formalism.HN.muMaxDef (Pi.basisFun K (Fin D)) XE RR =
      Formalism.HN.muMaxDef (Pi.basisFun K (Fin A.Dg)) (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg) (A.img ι RR) ∧
    Formalism.HN.muDef (Pi.basisFun K (Fin D)).dualBasis (Formalism.HN.dualFrame XE) (Formalism.HN.dualLat RR) =
      - Formalism.HN.muDef (Pi.basisFun K (Fin D)) XE RR := by
  obtain ⟨hinj, hrange, hmaj⟩ := hE
  obtain ⟨hle, hsm⟩ := hS

  have himg : A.img ι RR ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    intro hb
    have := hsm y hy
    rw [hb, Submodule.mem_bot] at this
    exact nat_smul_ne_zero hh hy0 this

  have hfgI : (A.img ι RR).FG := by
    have : IsNoetherian (𝓞 K) A.Rg := isNoetherian_of_fg_of_noetherian A.Rg hL.fg
    exact Submodule.FG.of_le_of_isNoetherian (le_trans hle (A.partLat_le ep))
  have hinj' : Function.Injective (ι.mulVecLin.restrictScalars (𝓞 K)) := hinj
  have hfg : RR.FG := Submodule.fg_of_fg_map_injective _ hinj' hfgI

  have hspan : Submodule.span K (RR : Set (Fin D → K)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : ι *ᵥ x ∈ Submodule.span K (A.partLat ep : Set (Fin A.Dg → K)) := by
      rw [A.span_partLat hL ep, ← hrange]; exact ⟨x, rfl⟩
    have h2 : Submodule.span K (A.partLat ep : Set (Fin A.Dg → K)) ≤
        Submodule.span K (A.img ι RR : Set (Fin A.Dg → K)) := by
      rw [Submodule.span_le]
      intro y hy
      have hyy := hsm y hy
      have hhK : (h : K) ≠ 0 := by exact_mod_cast hh.ne'
      have : y = (h : K)⁻¹ • ((h : 𝓞 K) • y) := by
        rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hhK, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hyy)
    have h3 := h2 h1
    have himgset : (A.img ι RR : Set (Fin A.Dg → K)) = ι.mulVecLin '' (RR : Set (Fin D → K)) := by
      unfold img; rw [Submodule.map_coe]; rfl
    rw [himgset, Submodule.span_image] at h3
    obtain ⟨z, hz, hzx⟩ := h3
    have : z = x := hinj hzx
    rw [← this]; exact hz

  let B : Formalism.BasicNotions.HLat K :=
    { V := Fin A.Dg → K, ι := Fin A.Dg, b := Pi.basisFun K (Fin A.Dg),
      X := Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg, L := ⊥ }
  let C : Formalism.BasicNotions.HLat K :=
    { V := Fin D → K, ι := Fin D, b := Pi.basisFun K (Fin D), X := XE, L := RR }
  have hB : HLatOps.FrameOK B := A.frame_scale_unit h hh hF
  have hn : ∀ v x, Formalism.HermitianLatticesTheory.normAt C.b C.X v x = Formalism.HermitianLatticesTheory.normAt B.b B.X v (ι.mulVecLin x) := by
    intro v x
    rw [HLatOps.normAt_eq_sqrt, HLatOps.normAt_eq_sqrt]
    show Real.sqrt (Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin D)) XE v x x).re =
      Real.sqrt (Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin A.Dg)) (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg) v
        (ι *ᵥ x) (ι *ᵥ x)).re
    rw [hmaj v x x]
  obtain ⟨hCf, hnum⟩ := HLatOps.emb_numbers K C B ι.mulVecLin hB hinj hn
  obtain ⟨-, hnum2⟩ := hnum RR
  obtain ⟨hmu, hmax, _hmin, _hlcv⟩ := hnum2 hfg

  have hgood : C.Good := ⟨hCf, hfg, hspan⟩
  have hrk : 0 < C.rank := by
    show 0 < Formalism.HN.rkK RR
    unfold Formalism.HN.rkK
    rw [hspan, finrank_top, Module.finrank_fin_fun]
    rcases Nat.eq_zero_or_pos D with hD | hD
    · exfalso
      subst hD
      apply himg
      rw [eq_bot_iff]
      rintro y ⟨x, -, rfl⟩
      have : x = 0 := Subsingleton.elim _ _
      rw [this, map_zero]; exact Submodule.zero_mem _
    · exact hD
  obtain ⟨hdual, -, -⟩ := HLatOps.dual_numbers K C hgood hrk
  exact ⟨himg, hmu, hmax, hdual⟩
end Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
