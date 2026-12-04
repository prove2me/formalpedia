-- Prove2me | solution 1 for GlobalTheory.HeisCoord.aCo_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:36.906204+00:00
-- url     : https://prove2.me/submissions/513ccee5-f00b-4023-81df-10e1dfa911fa

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_HeisCoord_cancel_gen
import Theorems.hex_2e.hex_d0.Thm_GlobalTheory_HeisCoord_mt_unitary
import Theorems.hex_4b.hex_e9.Thm_GlobalTheory_HeisCoord_fix_of_perp
import Theorems.hex_db.hex_28.Thm_GlobalTheory_HeisCoord_actV_conj
import Theorems.hex_be.hex_d5.Thm_GlobalTheory_HeisCoord_gram_aCo
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_37.hex_f1.Thm_GlobalTheory_AutFunCompare_inv_mul_gram
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}
variable {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.HeisCoord
theorem _root_.solution (d : FJDat L A B ι) {g : GA D B} {h : GA D A} (hg : EmbRel B A ι g h) (n : GA D B) :
    d.aCo (g * n * g⁻¹) = Formalism.L2.Theta.mt A h *ᵥ d.aCo n := by
  have hf := fix_of_perp hg fun x => d.hD_fTop _ fun i => d.fA i x
  have h1 : Formalism.UG.cT (cA D) (Formalism.L2.Theta.mt B g * (frameMat B A ι).map (incA D)) =
      Formalism.UG.cT (cA D) ((frameMat B A ι).map (incA D) * Formalism.L2.Theta.mt A h) := congrArg _ hg.1
  rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul] at h1
  have h2 : Formalism.UG.cT (cA D) (Formalism.L2.Theta.mt A h) *ᵥ (gramA A *ᵥ d.aCo (g * n * g⁻¹)) =
      Formalism.UG.cT (cA D) (Formalism.L2.Theta.mt A h) *ᵥ (gramA A *ᵥ (Formalism.L2.Theta.mt A h *ᵥ d.aCo n)) := by
    rw [gram_aCo, Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, actV_conj n hf,
      Matrix.mulVec_mulVec _ _ (gramA B), Matrix.mulVec_mulVec _ _ (Formalism.L2.Theta.mt B g), mt_unitary, ← gram_aCo,
      Matrix.mulVec_mulVec _ _ (gramA A), Matrix.mulVec_mulVec _ _ (Formalism.L2.Theta.mt A h), mt_unitary]
  exact cancel_gen (cA D) (BesselChar.mt_mul_inv A h) (WeilTieCompare.inv_mul_gram A) h2
end GlobalTheory.HeisCoord
