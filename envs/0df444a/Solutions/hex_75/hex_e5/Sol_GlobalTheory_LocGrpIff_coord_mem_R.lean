-- Prove2me | solution 1 for GlobalTheory.LocGrpIff.coord_mem_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:06.937682+00:00
-- url     : https://prove2.me/submissions/0bf55add-484c-4047-924e-089ecb5c458f

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRootExchangeParabolicAndFourierJacobiIffEntri
import Definitions.hex_45.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizesSelfDualIffFrameMatrixStabilizes
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlace
import Theorems.hex_b4.hex_a8.Thm_GlobalTheory_LocGrpIff_flagFrame_bes
import Theorems.hex_db.hex_62.Thm_GlobalTheory_LocGrpIff_coord_embA
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_86.hex_58.Thm_GlobalTheory_RootEx_ParabolicEntries_embX_mem_R
import Theorems.hex_55.hex_36.Thm_GlobalTheory_RootEx_ParabolicEntries_mem_R_iff_and_mem_RFJ_iff
import Theorems.hex_e4.hex_7d.Thm_GlobalTheory_SeeSaw_eq_coordHom_iff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrpIff
open GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {n : Type} [Fintype n] [DecidableEq n] {c ρ : ℕ}
namespace GlobalTheory.LocGrpIff
theorem _root_.solution (B : BesLev D ρ) (s : k) (FA : Frame k B.A.rank n) (F : Frame k B.V.rank (n ⊕ Fin c))
    (hF : p.IsBesFrame B s FA F) {x : GA D B.V} (hx : x ∈ besGrp B.d B.o) :
    coordHom B.V p.π F.β F.γ F.βγ F.γβ x ∈ R k n c (ρ + 1) := by
  have hle : besGrp B.d B.o ≤ (R k n c (ρ + 1)).comap (coordHom B.V p.π F.β F.γ F.βγ F.γβ) := by
    refine sup_le (fun g hg => ?_) ?_
    · exact ((ParabolicEntries.mem_R_iff_and_mem_RFJ_iff k n c (ρ + 1)).1 _).2
        fun r s' _ hrs => (flagFrame_bes p B s FA F hF).2 g hg r s' hrs
    · rintro _ ⟨h, rfl⟩
      rw [Subgroup.mem_comap, ← (eq_coordHom_iff _ _ _ _ _ _ _ _).1 (coord_embA p B s FA F hF h)]
      exact ParabolicEntries.embX_mem_R _ _
  exact hle hx
end GlobalTheory.LocGrpIff
