-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.exists_deg_resWeil_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:45.75772+00:00
-- url     : https://prove2.me/submissions/2ca6a12a-414b-4d3f-8841-8ad19626968f

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bc.hex_4f.Thm_GlobalTheory_CompletionNorm_one_lt_normV
import Theorems.hex_06.hex_33.Thm_GlobalTheory_LocGL_IsLSeg_deg_eq
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_LocGL_IsZSeg_deg_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_WeilDeligne_mem_Weil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
open GlobalTheory.WeilRestrict Polynomial
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
  {K L : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω]
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)}
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
theorem _root_.solution (h : IsPlaceOver A v) (h' : IsPlaceOver A v') :
    ∃ f : ℕ, (∀ σ : Weil h', deg (resWeil h h' σ) = f * deg σ) ∧ 0 < f := by
  obtain ⟨f, hf⟩ := normV_eq_pow_of_isPlaceOver h h'
  refine ⟨f, fun σ => ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := (mem_Weil h').1 σ.2
    have h1 := deg_eq hab
    rw [hf] at hab
    have h2 := actsAs_resG (K := K) hab
    have h3 := deg_eq (σ := resWeil h h' σ) h2
    rw [h3, h1]
    push_cast
    ring
  · rcases Nat.eq_zero_or_pos f with rfl | hpos
    · have h1 := one_lt_normV v'
      rw [hf, pow_zero] at h1
      exact absurd h1 (lt_irrefl 1)
    · exact hpos
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
