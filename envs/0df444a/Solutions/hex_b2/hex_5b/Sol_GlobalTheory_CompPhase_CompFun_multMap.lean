-- Prove2me | solution 1 for GlobalTheory.CompPhase.CompFun.multMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:42.347721+00:00
-- url     : https://prove2.me/submissions/ef057527-57e4-458a-8563-94c65fafe38d

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_ba.hex_e4.Thm_GlobalTheory_CompPhase_CompFun_cont
import Theorems.hex_77.hex_91.Thm_GlobalTheory_CompPhase_atTau_mem_real
import Theorems.hex_bc.hex_8d.Thm_GlobalTheory_CompPhase_CompFun_aut
import Theorems.hex_2f.hex_0f.Thm_GlobalTheory_CompPhase_CompFun_cusp
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_4f.Thm_GlobalTheory_MultMem_sobCont_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {u : GA D V → ℂ}
variable {S : D.what₂.Tau → SPar} {M : DSModel V S} {J : Set (GA D V)} {χ : GA D V → ℂ}
namespace GlobalTheory.CompPhase
namespace CompFun
theorem _root_.solution (hu : CompFun V u) (hJ : ∀ k ∈ J, ∀ g, u (g * k) = u g) {T : MMap M} (h : IsMultMap θ M J χ T) :
    IsMultMap θ M J χ (postOn M (LinearMap.mulLeft ℂ u) T) := by
  refine ⟨fun v => hu.aut (h.aut v), fun v => hu.cusp (h.cusp v), fun v k hk g => ?_, fun τ g hg v w hw => ?_, fun τ v x => ?_⟩
  · show u (g * k) * T v (g * k) = χ k * (u g * T v g)
    rw [hJ k hk, h.lev v k hk, mul_left_comm]
  · funext x
    show u x * T _ x = u (x * atTau θ V τ g) * T v (x * atTau θ V τ g)
    rw [h.equiv τ g hg v w hw, hu.real _ (atTau_mem_real τ g)]
    rfl
  · obtain ⟨ℓ, s, e⟩ := h.cont τ v x
    exact ⟨u x • ℓ, GlobalTheory.MultMem.sobCont_smul _ s, fun w => by rw [LinearMap.smul_apply, e]; rfl⟩
end CompFun
end GlobalTheory.CompPhase
