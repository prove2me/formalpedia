-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.adele_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:01.480532+00:00
-- url     : https://prove2.me/submissions/cb2daa0c-3250-4e0a-be9a-0502fec19b80

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_ee.hex_0f.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_uni_split
import Theorems.hex_26.hex_91.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_uni_add
import Theorems.hex_62.hex_4b.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_dia_uni
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution (x : 𝔸[ℚ]) : ∃ (q : ℚ) (ρ : ℝ) (e : Af), e ∈ integralFiniteAdeles (𝓞 ℚ) ℚ ∧
    (uni2 x : G2) = dia2 (uni2 q) * realEmb (uni2 ρ) * finEmb ℚ 2 (uni2 e) := by
  obtain ⟨s, hs⟩ := exists_sub_mem_integralFiniteAdeles x.2
  refine ⟨s, RationalIdeles.realEquiv (x - algebraMap ℚ 𝔸[ℚ] s).1, (x - algebraMap ℚ 𝔸[ℚ] s).2, hs, ?_⟩
  rw [mul_assoc, ← uni_split, dia_uni, ← uni_add, add_sub_cancel]
end GlobalTheory.CompanionTheory.NewformLiftDecay
