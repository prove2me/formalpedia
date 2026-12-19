-- Prove2me | solution 1 for GlobalTheory.T.cone_series_representatives_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T13:12:14.919547+00:00
-- url     : https://prove2.me/submissions/a9702856-ffb1-400e-8419-a501d4599e3f

import Mathlib
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesRepresentativesSum
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_ee.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesRepresentativesSumStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ca.hex_13.Thm_GlobalTheory_ConeSmallSerInt_summable_norm_le_of_distinct
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) (T : Set (UA σ J)), GlobalTheory.ConeSmallCT.IsReps T x →
    ∀ f : UA σ J → ℂ, (∀ p ∈ ratU σ J, GlobalTheory.ConeSmallSer.StabLn x p → ∀ h, f (p * h) = f h) →
    ∀ (S : Type) (φ : S → UA σ J), (∀ s, φ s ∈ ratU σ J) → (∀ s s', GlobalTheory.ConeSmallSer.StabLn x (φ s * (φ s')⁻¹) → s = s') →
    ∀ (g : UA σ J) (C : ℝ), Summable (fun t : T => ‖f (t.1 * g)‖) → ∑' t : T, ‖f (t.1 * g)‖ ≤ C →
      Summable (fun s => ‖f (φ s * g)‖) ∧ ∑' s, ‖f (φ s * g)‖ ≤ C := by
  first | exact @GlobalTheory.ConeSmallSerInt.summable_norm_le_of_distinct | exact GlobalTheory.ConeSmallSerInt.summable_norm_le_of_distinct | (intros; apply GlobalTheory.ConeSmallSerInt.summable_norm_le_of_distinct <;> assumption)
end _root_.GlobalTheory.T
