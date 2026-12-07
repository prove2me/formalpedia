-- Prove2me | solution 1 for GlobalTheory.T.darboux_doubling_schrodinger_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:53.730955+00:00
-- url     : https://prove2.me/submissions/160a0458-8337-42ab-bfdd-4e7dee644eff

import Mathlib
import Definitions.hex_dc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoublingSchrodingerFormula
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoublingSchrodingerFormulaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_14.hex_c0.Thm_GlobalTheory_OrthHeisPhase_rho_vecMulVec_add_orth
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ)
    (X : Spc F E n) (W : Spc F E d) (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (dd : Darboux (symp (cA σ) (-1) (incM F W.J) (dbl (incM F X.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d)))
      (ψ : AddChar (AF F) ℂ) (y : Fin n ⊕ Fin n → AE F E) (z : Matrix (Fin d₁) (Fin n ⊕ Fin n) (AE F E))
      (φ : ((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ),
      dd.rho ψ (Matrix.vecMulVec (incV F H'.x) y) (dd.rho ψ (incM F H'.ι * z) φ) =
        dd.rho ψ (Matrix.vecMulVec (incV F H'.x) y + incM F H'.ι * z) φ := by
  first | exact @GlobalTheory.OrthHeisPhase.rho_vecMulVec_add_orth | exact GlobalTheory.OrthHeisPhase.rho_vecMulVec_add_orth | (intros; apply GlobalTheory.OrthHeisPhase.rho_vecMulVec_add_orth <;> assumption)
end _root_.GlobalTheory.T
