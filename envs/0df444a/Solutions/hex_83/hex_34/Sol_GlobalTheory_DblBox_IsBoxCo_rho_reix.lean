-- Prove2me | solution 1 for GlobalTheory.DblBox.IsBoxCo.rho_reix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:28.752345+00:00
-- url     : https://prove2.me/submissions/8746e751-e764-4e8c-a959-555b12f706eb

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaDistributionSumProductFunction
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Theorems.hex_ec.hex_0e.Thm_GlobalTheory_DblBox_schr_reix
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
noncomputable section
open GlobalTheory GlobalTheory.DblBox
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
namespace GlobalTheory.DblBox
namespace IsBoxCo
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin d) (Fin d) E}
    {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
    {co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F J')) (Fin n × Fin d)}
    {cb : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J₂) (incM F J')) (Fin (n + n) × Fin d)} (h : IsBoxCo co cb)
    (ψ : AddChar (AF F) ℂ) (u : Matrix (Fin (n + n)) (Fin d) (AE F E))
    (φ : ((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ) :
    cb.rho ψ u (reix (rIdx n d) φ) = reix (rIdx n d) (schr ψ (Sum.elim (co.e (upB u)).1 (co.e (loB u)).1,
      Sum.elim (co.e (upB u)).2 (-(co.e (loB u)).2)) φ) := by
  rw [Darboux.rho, h u, schr_reix]
end IsBoxCo
end GlobalTheory.DblBox
