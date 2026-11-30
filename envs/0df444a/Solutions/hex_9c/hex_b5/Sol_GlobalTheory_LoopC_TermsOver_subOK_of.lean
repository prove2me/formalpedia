-- Prove2me | solution 1 for GlobalTheory.LoopC.TermsOver.subOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:49:46.910003+00:00
-- url     : https://prove2.me/submissions/d9bc750c-77eb-4729-ba59-5149d699cff4

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSqStatement
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBoundStatement
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSqStatement
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice
import Theorems.hex_84.hex_44.Thm_GlobalTheory_T_definiteLattice_discriminantModule_card_det_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.TermsOver
namespace GlobalTheory.LoopC.TermsOver
theorem _root_.solution (D : D7) (L P : LatW D) (hL : L.FG) (hpos : IsPosDef (D.sp.X 0).hT)
    (hint : Formalism.HermitianLatticesTheory.IsIntegralLat (D.sp.X 0).hT L) (hP : P ≤ L) (s : ℕ) (hr : rkW D P = D.R.k - s)
    (De : ℝ) (hd : detW D P ≤ De) : SubOK D L P s De := by
  have hsatL : sat D L P ≤ L := inf_le_left
  have hPsat : P ≤ sat D L P := le_inf hP (fun x hx => Submodule.subset_span hx)

  have hfg : (sat D L P).FG := by
    have := isNoetherian_of_fg_of_noetherian L hL
    have h1 : ((sat D L P).comap L.subtype).FG := IsNoetherian.noetherian _
    have h2 := h1.map L.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hsatL] at h2
  have hspan : Submodule.span D.host.E (sat D L P : Set (D.sp.X 0).V) =
      Submodule.span D.host.E (P : Set (D.sp.X 0).V) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      exact hx.2
    · exact Submodule.span_mono hPsat
  have hrk : rkW D P = rkW D (sat D L P) := by
    unfold rkW
    rw [hspan]
  have hintS : Formalism.HermitianLatticesTheory.IsIntegralLat (D.sp.X 0).hT (sat D L P) :=
    fun x hx y hy => hint x (hsatL hx) y (hsatL hy)
  obtain ⟨hd1, hd2, hsub⟩ := GlobalTheory.T.definiteLattice_discriminantModule_card_det_sq D (sat D L P) hfg hpos hintS
  obtain ⟨hi1, hdet⟩ := hsub P hPsat hrk
  have hdS0 : 0 ≤ detW D (sat D L P) := Real.sqrt_nonneg _
  have hdS1 : 1 ≤ detW D (sat D L P) := by
    have : (1 : ℝ) ≤ detW D (sat D L P) ^ 2 := by
      rw [← hd2]
      exact_mod_cast hd1
    nlinarith
  refine ⟨hP, hr, hi1, ?_, hd⟩
  calc (idxW D (sat D L P) P : ℝ) ≤ detW D (sat D L P) * idxW D (sat D L P) P :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) hdS1
    _ = detW D P := hdet.symm
    _ ≤ De := hd
end GlobalTheory.LoopC.TermsOver
