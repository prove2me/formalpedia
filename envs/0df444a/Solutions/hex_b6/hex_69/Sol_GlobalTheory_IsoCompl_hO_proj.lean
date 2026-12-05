-- Prove2me | solution 1 for GlobalTheory.IsoCompl.hO_proj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:25.290656+00:00
-- url     : https://prove2.me/submissions/90901ea4-31ab-4847-a766-57e714773cd3

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_80.hex_a9.Thm_GlobalTheory_IsoCompl_adj_f_gram
import Theorems.hex_23.hex_99.Thm_GlobalTheory_IsoCompl_giA_adj_g
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_51.hex_b1.Thm_GlobalTheory_MixModel_hO_eq_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E) (P' : Matrix (Fin a) (Fin W.rank) D.host.E)
  (Q' : Matrix (Fin V.rank) (Fin b) D.host.E)
theorem solution (x γ : WO V W) :
    hO V W (GlobalTheory.IsoMean.emb V W P Q (P'.map (incA D) ⬝ x ⬝ Q'.map (incA D) : Mx D a b)) γ =
      hO V W x ((W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram)).map (incA D) ⬝ γ ⬝ (V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)).map (incA D) : WO V W) := by
  rw [hO_eq_trace, hO_eq_trace, adj_mul, adj_mul]
  have e : (giA V ⬝ (adj ((V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)).map (incA D)) ⬝ (adj γ ⬝
      adj ((W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram)).map (incA D))) ⬝ (gA W ⬝ x)) : Mx D V.rank V.rank) =
      ((giA V ⬝ adj ((V.gram⁻¹ * Qᴴ * (Q'ᴴ * V.gram)).map (incA D)) : Mx D V.rank V.rank) ⬝ (adj γ : Mx D V.rank W.rank) ⬝
        (adj ((W.gram⁻¹ * P'ᴴ * (Pᴴ * W.gram)).map (incA D)) ⬝ gA W : Mx D W.rank W.rank) ⬝ x : Mx D V.rank V.rank) := by
    simp only [Matrix.mul_assoc]
  rw [e, adj_f_gram, giA_adj_g]
  calc _ = (((giA V ⬝ (adj γ : Mx D V.rank W.rank) ⬝ GlobalTheory.MixModel.rat (W.gram * P * P') ⬝ x : Mx D V.rank V.rank)) ⬝ GlobalTheory.MixModel.rat (Q' * Q)).trace := by
        simp only [GlobalTheory.IsoMean.emb, giA, gA, GlobalTheory.MixModel.rat, Matrix.map_mul, Matrix.mul_assoc]
    _ = (GlobalTheory.MixModel.rat (Q' * Q) ⬝ (giA V ⬝ (adj γ : Mx D V.rank W.rank) ⬝ GlobalTheory.MixModel.rat (W.gram * P * P') ⬝ x : Mx D V.rank V.rank)).trace :=
        Matrix.trace_mul_comm _ _
    _ = _ := by simp only [giA, GlobalTheory.MixModel.rat, Matrix.map_mul, Matrix.mul_assoc]
