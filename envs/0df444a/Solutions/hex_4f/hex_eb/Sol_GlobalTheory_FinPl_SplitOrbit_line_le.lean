-- Prove2me | solution 1 for GlobalTheory.FinPl.SplitOrbit.line_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:32:13.283149+00:00
-- url     : https://prove2.me/submissions/286df71e-d502-4bcc-9973-cab18dca3873

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletionStatement
import Definitions.hex_81.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticesSingleOrbitTamePlaceStatement
import Definitions.hex_60.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatSmulMatrixMulVecCompletedSelfDual
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique
import Definitions.hex_f4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitNormVectorsOneOrbitSelfDualLatticeSplit
import Theorems.hex_55.hex_3d.Thm_GlobalTheory_FinPl_SplitOrbit_mem_pre
import Theorems.hex_7a.hex_e1.Thm_GlobalTheory_FinPl_SplitOrbit_smul_mem_latA
import Theorems.hex_c5.hex_1b.Thm_GlobalTheory_FinPl_SplitOrbit_mem_latV_of_forall
import Theorems.hex_83.hex_5d.Thm_GlobalTheory_FinPl_SplitOrbit_exists_eq_smul
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_FinPl_SplitOrbit_ratV_vecB
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_Translate_mem_pre
import Theorems.hex_92.hex_77.Thm_GlobalTheory_CompactDualUnique_exists_eq_smul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_17.hex_27.Thm_GlobalTheory_ThetaCoordLine_exists_eq_smul
import Theorems.hex_f1.hex_17.Thm_GlobalTheory_ThetaTranslSpan_exists_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory.Grow GlobalTheory.Unf NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SplitOrbit
variable {D : D7}
namespace GlobalTheory.FinPl.SplitOrbit
theorem _root_.solution {S A L : HSp D} (o : OrthDec S A L) {ζ : Fin L.rank → D.host.E} (hζ : IsLineVec L ζ) {L₀ : Lat S} {LA : Lat A}
    {LL : Lat L} {v : Pl D} (hO : OrthAt o L₀ LA LL v) (g : Mx D S.rank S.rank)
    (hz : ∀ a : AE D, a • ratV (vecB o ζ) ∈ latA S L₀ (· = v) → g *ᵥ (a • ratV (vecB o ζ)) ∈ latA S L₀ (· = v))
    (l : Fin L.rank → AE D) (hl : l ∈ latV L LL (· = v)) : o.jB *ᵥ l ∈ pre g (latV S L₀ (· = v)) := by
  have h1 : o.jB *ᵥ l ∈ latV S L₀ (· = v) := by
    refine (hO _).2 ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, o.pA_jB, o.pB_jB, Matrix.zero_mulVec, Matrix.one_mulVec]
    exact ⟨zero_mem _, hl⟩
  obtain ⟨c, rfl⟩ := exists_eq_smul hζ l
  rw [Matrix.mulVec_smul, ← ratV_vecB] at h1 ⊢
  refine mem_pre.2 (mem_latV_of_forall fun a ha => ?_)
  have h2 := smul_mem_latA ha h1
  rw [smul_smul] at h2
  rw [← Matrix.mulVec_smul, smul_smul]
  exact hz _ h2
end GlobalTheory.FinPl.SplitOrbit
