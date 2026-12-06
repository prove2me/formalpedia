-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.beF_constEmb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:38.759578+00:00
-- url     : https://prove2.me/submissions/2f1fab0d-197f-4cc9-be34-7fc57f347e4e

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_af.hex_8b.Thm_GlobalTheory_AutMult_Model_constEmb_mem
import Theorems.hex_ef.hex_01.Thm_GlobalTheory_AutMult_Model_finVec_one
import Theorems.hex_32.hex_50.Thm_GlobalTheory_AutMult_beF_smul_left
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_AutMult_petersson_eq_beF
import Theorems.hex_e8.hex_b9.Thm_GlobalTheory_OpTrace_isUnitaryRep_charRep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.AutMult
section Hom
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
variable [TopologicalSpace G]
end Hom
end GlobalTheory.AutMult
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
theorem solution (θ : InfF D) (A : CptF V) (h : wittIndex V = 0) :
    beF μ (constEmb θ A) (constEmb θ A) = (autMeasure V μ).real Set.univ ∧
      beF μ (Complex.I • constEmb θ A) (constEmb θ A) = Complex.I * (autMeasure V μ).real Set.univ := by
  have h1 := petersson_eq_beF (isIrrUnitary_charRep continuous_const) (constEmb_mem μ θ A h) (constEmb_mem μ θ A h)
    ⟨1, finVec_one θ A ▸ Submodule.mem_top⟩ ⟨1, finVec_one θ A ▸ Submodule.mem_top⟩
  have h2 : beF μ (constEmb θ A) (constEmb θ A) = (autMeasure V μ).real Set.univ := by
    rw [Submodule.coe_inner] at h1
    have h3 : petersson V μ (fun _ => 1) (fun _ => 1) = (autMeasure V μ).real Set.univ := by
      simp [petersson, pet, AutomorphicL2Unitary.descend]
    simpa using h1.symm.trans h3
  exact ⟨h2, by rw [beF_smul_left, h2]⟩
