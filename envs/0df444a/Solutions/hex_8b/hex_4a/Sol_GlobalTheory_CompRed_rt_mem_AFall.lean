-- Prove2me | solution 1 for GlobalTheory.CompRed.rt_mem_AFall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:54:22.978489+00:00
-- url     : https://prove2.me/submissions/4671e1dd-a3e6-4c14-b4a7-2911be7fa4db

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_ab.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruence
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPeterssonStatement
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_79.hex_56.Thm_GlobalTheory_CongConjugate_congConj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompRed
open GlobalTheory.CoefDuty
namespace GlobalTheory.CompRed
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GQ L n) W} (h : GAf L n) {f : GAf L n → W} (hf : f ∈ NG.AFall L n ρ) :
    NG.rt L n h f ∈ NG.AFall L n ρ := by
  obtain ⟨h1, N, hN, h2⟩ := hf
  obtain ⟨N', hN', hc⟩ := GlobalTheory.CongConjugate.congConj L n h N hN
  refine ⟨fun γ g => ?_, N', hN', fun κ hκ g => ?_⟩
  · show f ((γ : GAf L n) * g * h) = ρ γ (f (g * h))
    rw [mul_assoc]; exact h1 γ _
  · show f (g * κ * h) = f (g * h)
    have := h2 _ (hc κ hκ) (g * h)
    rw [← this]; congr 1; group
end GlobalTheory.CompRed
