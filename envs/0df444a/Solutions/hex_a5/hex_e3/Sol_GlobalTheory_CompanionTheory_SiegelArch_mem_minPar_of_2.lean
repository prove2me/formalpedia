-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SiegelArch.mem_minPar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:19.066599+00:00
-- url     : https://prove2.me/submissions/82e5f983-1271-43b7-a991-516bcd8dec28

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_4d.hex_a0.Thm_GlobalTheory_CompanionTheory_SiegelArch_tens_ext
import Theorems.hex_96.hex_27.Thm_GlobalTheory_CompanionTheory_SiegelArch_frame_coeff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
namespace GlobalTheory.CompanionTheory.SiegelArch
theorem _root_.solution (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {g : GAd σ J} (hg : g ∈ infPts σ J)
    {Q : Matrix (Fin r) (Fin n) E} {X : Matrix (Fin n) (Fin r) E} (hQ : Q * X = 1)
    (h : ∀ w, ∃ Bw : Matrix (Fin r) (Fin r) ℂ, Bw.BlockTriangular id ∧
      archMat σ J (τ w) (projArch σ J w g) * X.map (τ w).1 = X.map (τ w).1 * Bw) : g ∈ minPar σ J X := by
  choose Bw ht he using h
  obtain ⟨B, h1, h2, h3⟩ := frame_coeff J hcm τ hg hQ fun w => ⟨Bw w, he w⟩
  refine ⟨B, fun i j hij => ?_, h1⟩
  refine tens_ext hcm τ (fun w => ?_) ?_
  · have := congrFun (congrFun (h3 w (Bw w) (he w)) i) j
    rw [Matrix.map_apply] at this
    rw [this, ht w hij, map_zero]
  · have := congrFun (congrFun h2 i) j
    rw [Matrix.map_apply] at this
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [this, map_zero, Matrix.one_apply_ne hne]
end GlobalTheory.CompanionTheory.SiegelArch
