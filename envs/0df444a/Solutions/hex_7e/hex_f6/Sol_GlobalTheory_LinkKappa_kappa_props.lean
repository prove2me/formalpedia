-- Prove2me | solution 1 for GlobalTheory.LinkKappa.kappa_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:00:56.165848+00:00
-- url     : https://prove2.me/submissions/ef3dfbf7-6511-4a5e-a3a2-05b0de048d31

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Theorems.hex_02.hex_b9.Thm_GlobalTheory_LinkKappa_infPart_conj
import Theorems.hex_09.hex_d9.Thm_GlobalTheory_LinkKappa_finPart_conj
import Theorems.hex_aa.hex_f4.Thm_GlobalTheory_LinkKappa_map_ofAdj_eq_zero
import Theorems.hex_42.hex_78.Thm_GlobalTheory_LinkKappa_ofAdj_add
import Theorems.hex_6b.hex_46.Thm_GlobalTheory_LinkKappa_continuous_ofAdj
import Theorems.hex_3b.hex_98.Thm_GlobalTheory_LinkKappa_ofAdj_mem
import Theorems.hex_f6.hex_60.Thm_GlobalTheory_LinkKappa_ofAdj_mul_mt_inv
import Theorems.hex_2d.hex_62.Thm_GlobalTheory_LinkKappa_symplO_ofAdj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ac.hex_75.Thm_GlobalTheory_MixModel_map_mul_eq_zero_right
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.LinkKappa
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7}
namespace GlobalTheory.LinkKappa
theorem _root_.solution : ∀ (D : D7) (L L' S : HSp D) (τ : Matrix (Fin L.rank) (Fin L'.rank) D.host.E) (ε : ℤ), τᴴ ⬝ (L.gram ⬝ τ) = ((ε : D.host.E) * (D.host.xi0 * star D.host.xi0)) • L'.gram → ∀ κ : WO S L' → WO L S, (∀ w, κ w = GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.ofAdj L S ((rat τ : Mx D L.rank L'.rank) ⬝ w)) → (∀ w w', κ (w + w') = κ w + κ w') ∧ Continuous κ ∧ (∀ w ∈ ratMx D L'.rank S.rank, κ w ∈ ratMx D S.rank L.rank) ∧ (∀ (g : GA D S) (w : WO S L'), κ (w ⬝ mt S g⁻¹) = mt S g ⬝ κ w) ∧ (∀ w w', symplO L S (κ w) (κ w') = -((ε : AF D.host.F) * symplO S L' w w')) ∧ (∀ w, (w.map (infPart D) = 0 → (κ w).map (infPart D) = 0) ∧ (w.map (finPart D) = 0 → (κ w).map (finPart D) = 0)) := by
  intro D L L' S τ ε hτ κ hκ
  refine ⟨fun w w' => ?_, ?_, fun w hw => ?_, fun g w => ?_, fun w w' => ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · rw [hκ, hκ, hκ, ← ofAdj_add]
    exact congrArg (ofAdj L S) (Matrix.mul_add (rat τ : Mx D L.rank L'.rank) w w')
  · have h : Continuous fun w : Mx D L'.rank S.rank => ((rat τ : Mx D L.rank L'.rank) ⬝ w : Mx D L.rank S.rank) :=
      continuous_const.matrix_mul continuous_id
    rw [funext hκ]
    exact (continuous_ofAdj L S).comp h
  · rw [hκ]
    exact ofAdj_mem L S (ratMx_mul (rat_mem τ) hw)
  · rw [hκ, hκ, ← ofAdj_mul_mt_inv]
    exact congrArg (ofAdj L S) (Matrix.mul_assoc (rat τ : Mx D L.rank L'.rank) w (mt S g⁻¹)).symm
  · rw [hκ, hκ]
    exact symplO_ofAdj L L' S τ ε hτ w w'
  · rw [hκ]
    exact map_ofAdj_eq_zero (infPart D) (fun z hz => by rw [infPart_conj, hz, map_zero]) L S
      (map_mul_eq_zero_right (infPart D) _ hw)
  · rw [hκ]
    exact map_ofAdj_eq_zero (finPart D) (fun z hz => by rw [finPart_conj, hz, map_zero]) L S
      (map_mul_eq_zero_right (finPart D) _ hw)
end GlobalTheory.LinkKappa
