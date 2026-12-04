-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.coefIn_linSubst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:14.271796+00:00
-- url     : https://prove2.me/submissions/e794756d-4703-45d9-a701-cf068f2f6239

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_80.hex_e6.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_map_linSubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable {τ ι : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (M : IntermediateField ℚ ℂ) {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (hA : ∀ i j, A i j ∈ M) (T : MvPowerSeries m ℂ) (hT : ∀ ν, MvPowerSeries.coeff ν T ∈ M) :
    ∀ ν, MvPowerSeries.coeff ν (Formalism.L2.Th1.H.linSubst A T) ∈ M := by
  let ιM : M →+* ℂ := algebraMap M ℂ
  let TK : MvPowerSeries m M := fun ν => ⟨MvPowerSeries.coeff ν T, hT ν⟩
  let AK : Matrix m n M := fun i j => ⟨A i j, hA i j⟩
  have h1 : MvPowerSeries.map ιM TK = T := by
    ext ν
    rw [MvPowerSeries.coeff_map]
    rfl
  have h2 : AK.map ιM = A := by
    ext i j
    rfl
  intro ν
  have := Formalism.L2.Th1.H.FormalGroupLawNegation.map_linSubst ιM AK TK
  rw [h1, h2] at this
  rw [← this, MvPowerSeries.coeff_map]
  exact (MvPowerSeries.coeff ν (Formalism.L2.Th1.H.linSubst AK TK)).2
end Formalism.L2.KerInert.AlgP
