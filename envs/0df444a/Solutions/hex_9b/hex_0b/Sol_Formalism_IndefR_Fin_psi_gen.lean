-- Prove2me | solution 1 for Formalism.IndefR.Fin.psi_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:31:39.14005+00:00
-- url     : https://prove2.me/submissions/ca803654-0742-42f9-9a52-ff192aa99583

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Theorems.hex_a9.hex_7d.Thm_Formalism_IndefR_Fin_symplO_smul_right
import Theorems.hex_de.hex_2e.Thm_Formalism_IndefR_Fin_pairing_rank_one_mem_inverse_different
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_48.Thm_P2M_RH_Formalism_IndefR_Fin_intAf_mul_ff4a65628122d8fe
import Theorems.hex_89.hex_0d.Thm_Formalism_IndefR_Fin_psi_invDiff
import Theorems.hex_12.hex_38.Thm_Formalism_IndefR_Fin_symplO_ratW_ratW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
open scoped Pointwise
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (S T : HSp D) {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    {α α' : Af D.host.F} (hα : α ∈ intAf D.host.F) (hα' : α' ∈ intAf D.host.F)
    {c c' : D.host.E} (hc : c ∈ D.host.AA) (hc' : c' ∈ D.host.AA) {s s' : Fin S.rank → D.host.E} (hs : s ∈ ΛS)
    (hs' : s' ∈ ΛS) {t t' : Fin T.rank → D.host.E} (ht : t ∈ ΛT) (ht' : t' ∈ ΛT) :
    ψ (symplO S T (pairA D.host.F 0 α • ratW T S (rk1 S T c s t)) (pairA D.host.F 0 α' • ratW T S (rk1 S T c' s' t'))) = 1 := by
  rw [symplO_smul_left, symplO_smul_right, symplO_ratW_ratW]
  have e : pairA D.host.F 0 α * (pairA D.host.F 0 α' *
      algebraMap D.host.F (AF D.host.F) (betaO S T (rk1 S T c s t) (rk1 S T c' s' t'))) =
      pairA D.host.F 0 (algebraMap D.host.F (Af D.host.F) (betaO S T (rk1 S T c s t) (rk1 S T c' s' t')) * (α * α')) := by
    refine Prod.ext (by show (0 : Ainf D.host.F) * (0 * _) = 0; rw [zero_mul]) ?_
    change α * (α' * algebraMap D.host.F (Af D.host.F) (betaO S T (rk1 S T c s t) (rk1 S T c' s' t'))) =
      algebraMap D.host.F (Af D.host.F) (betaO S T (rk1 S T c s t) (rk1 S T c' s' t')) * (α * α')
    ring
  rw [e]
  exact psi_invDiff hψ _ (pairing_rank_one_mem_inverse_different S T hS hT hc hc' hs hs' ht ht') _ (intAf_mul hα hα')
end Formalism.IndefR.Fin
