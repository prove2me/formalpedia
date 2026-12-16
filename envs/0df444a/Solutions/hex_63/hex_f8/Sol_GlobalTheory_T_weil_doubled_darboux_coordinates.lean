-- Prove2me | solution 1 for GlobalTheory.T.weil_doubled_darboux_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:53:59.262488+00:00
-- url     : https://prove2.me/submissions/d48c9b36-b08b-4f59-8f3f-5798ae0d3b17

import Mathlib
import Definitions.hex_90.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeLocalChart
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_4d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeLocalChartStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_50.hex_9e.Thm_GlobalTheory_SplitUnique_splitting_unique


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (a b : ℕ) (JA : Matrix (Fin a) (Fin a) E) (JB : Matrix (Fin b) (Fin b) E) (ε : ℤˣ), (∀ i j, σ (JB j i) = ((ε : ℤ) : E) * JB i j) → JB.det ≠ 0 →
    ∀ (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ]
      (dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JA) (GlobalTheory.WeilM.dbl (incM F JB))) κ)
      (omd omd₁ : UG (cA σ) (GlobalTheory.WeilM.dbl (incM F JB)) →* Module.End ℂ ((κ → AF F) → ℂ)),
    IsSplitting (adeleClass F) ψ dd (actB (cA σ)) omd → IsContOn (adeleClass F) omd →
    IsSplitting (adeleClass F) ψ dd (actB (cA σ)) omd₁ → IsContOn (adeleClass F) omd₁ →
    ∀ l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ, (∃ φ ∈ schA F κ, l φ ≠ 0) →
    (∀ (p : UG (cA σ) (GlobalTheory.WeilM.dbl (incM F JB))) (t : GL (Fin b) (AE F E)),
      (p.1.1 : Matrix _ _ (AE F E)) * diagCols (Fin b) = diagCols (Fin b) * t.1 → ∀ φ ∈ schA F κ, l (omd p φ) = l (omd₁ p φ)) →
    ∀ p, ∀ φ ∈ schA F κ, omd p φ = omd₁ p φ := by
  first | exact @GlobalTheory.SplitUnique.splitting_unique | exact GlobalTheory.SplitUnique.splitting_unique | (intros; apply GlobalTheory.SplitUnique.splitting_unique <;> assumption)
end _root_.GlobalTheory.T
