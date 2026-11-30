-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcSmooth.WordBd.word_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:24.058215+00:00
-- url     : https://prove2.me/submissions/24f19246-6785-4339-ba5d-4598f6d4dd13

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
import Definitions.hex_54.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordLaplacianPowerBound
import Theorems.hex_56.hex_bf.Thm_GlobalTheory_CompanionTheory_FcSmooth_WordBd_X_cls
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_b9.Thm_GlobalTheory_CompanionTheory_CurveJ_sob_comb
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_CompanionTheory_SecBd_cls_congr
import Theorems.hex_32.hex_83.Thm_GlobalTheory_CompanionTheory_SecBd_cls_eq
import Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_SecBd_cls_sub
import Theorems.hex_f7.hex_dc.Thm_GlobalTheory_CompanionTheory_SecBd_cls_sum
import Theorems.hex_69.hex_db.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_Rw
import Theorems.hex_5d.hex_ed.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_bs
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_congr
import Theorems.hex_b7.hex_6b.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_smul
import Theorems.hex_50.hex_de.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcSmooth GlobalTheory.CompanionTheory.FcSmooth.WordBd
open GlobalTheory.CompanionTheory.CurveJ (sob_comb)
open GlobalTheory.CompanionTheory.SobOpsPf (sob_bs sob_congr sob_smul sob_sum)
open GlobalTheory.CompanionTheory.SecBd (cls_sum cls_congr cls_eq cls_sub)
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcSmooth.WordBd
theorem _root_.solution (hu : Uniq μ V) (w : List (Bool × Fin n × Fin n)) {f : Mat n → V} (hf : Sob μ f) :
    (((w.map (X hu)).prod ⟨cls μ f, cls_mem hf⟩ : Msob μ V) : Lp V 2 μ) = cls μ (Rw w f) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have hw := GlobalTheory.CompanionTheory.SobOpsPf.sob_Rw w hf
    have e : (w.map (X hu)).prod ⟨cls μ f, cls_mem hf⟩ = ⟨cls μ (Rw w f), cls_mem hw⟩ := Subtype.ext ih
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, e, X_cls hu p hw]
    rfl
end GlobalTheory.CompanionTheory.FcSmooth.WordBd
