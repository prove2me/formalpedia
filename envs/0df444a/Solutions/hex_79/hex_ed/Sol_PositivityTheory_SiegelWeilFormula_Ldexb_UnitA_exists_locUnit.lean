-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.UnitA.exists_locUnit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:58:39.13987+00:00
-- url     : https://prove2.me/submissions/ab796a83-d9e5-47b2-b3bf-74af979c6372

import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_0a.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_ExistsLocUnit
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_split
import Theorems.hex_9b.hex_27.Thm_GlobalTheory_AdelicU_splitAlgEquiv_sigR
import Theorems.hex_14.hex_79.Thm_GlobalTheory_InertValRestr_valuation_algebraMap_of_isInertAt
import Theorems.hex_14.hex_62.Thm_GlobalTheory_KFinLoc_split_or_inert
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_LFun_InertChart_mem_intLoc_iff
import Theorems.hex_f8.hex_08.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_UnitA_sigR_inclR
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
namespace InertChart
end InertChart
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Compl
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
end Compl
end GlobalTheory.LFun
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb PositivityTheory.SiegelWeilFormula.Ldexb.UnitA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {B : Base F E} (hB : B.IsGood σ) {ξ : E} (hξ : ξ ≠ 0) (hσξ : σ ξ = -ξ) (v : Pl F) :
    ∃ u : (Fv F v ⊗[F] E)ˣ, (u : Fv F v ⊗[F] E) ∈ intLoc F E v ∧
      ((u⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) ∈ intLoc F E v ∧ sigR (Fv F v) σ u = -(u : Fv F v ⊗[F] E) := by
  have hc := hB.cm
  rcases GlobalTheory.KFinLoc.split_or_inert F E σ B hB v with ⟨⟨τ⟩⟩ | ⟨w, hw⟩
  · set e := splitAlgEquiv hc τ
    have hu : e.symm (1, -1) * e.symm (1, -1) = 1 := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul, neg_mul_neg, mul_one]
      exact map_one _
    let u : (Fv F v ⊗[F] E)ˣ := ⟨e.symm (1, -1), e.symm (1, -1), hu, hu⟩
    have hm : e.symm (1, -1) ∈ intLoc F E v := (mem_intLoc_iff_split hc τ).2
      ⟨by rw [splitProj_symm]; exact one_mem _, by rw [splitProj_comp_symm]; exact neg_mem (one_mem _)⟩
    refine ⟨u, hm, hm, ?_⟩
    apply e.injective
    change e (sigR (Fv F v) σ (e.symm (1, -1))) = e (-(e.symm (1, -1)))
    rw [splitAlgEquiv_sigR, map_neg, AlgEquiv.apply_symm_apply]
    simp
  · have h : w.under (𝓞 F) = v := (GlobalTheory.LFun.InertChart.under_eq_iff hw w).2 rfl
    obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F v
    have hv0 : w.valuation E ξ ≠ 0 := (Valuation.ne_zero_iff _).2 hξ
    set m := WithZero.log (w.valuation E ξ)
    set z : E := algebraMap F E (π ^ m) * ξ with hzdef
    have hz : w.valuation E z = 1 := by
      rw [hzdef, map_mul, GlobalTheory.InertValRestr.valuation_algebraMap_of_isInertAt F E v w hw, map_zpow₀, hπ,
        ← WithZero.exp_log hv0, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp [m]
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, map_zero] at hz; exact zero_ne_one hz
    have hint : ∀ y : E, w.valuation E y = 1 → inclR (Fv F v) y ∈ intLoc F E v := by
      intro y hy
      rw [GlobalTheory.LFun.InertChart.mem_intLoc_iff hw h]
      change GlobalTheory.LFun.toCompl h ((1 : Fv F v) ⊗ₜ[F] y) ∈ _
      rw [GlobalTheory.LFun.toCompl_tmul, map_one, one_mul]
      change _ ∈ HeightOneSpectrum.adicCompletionIntegers E w
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w y
      exact (this.trans hy).le
    have h1 : inclR (F := F) (Fv F v) z * inclR (F := F) (Fv F v) z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
    have h2 : inclR (F := F) (Fv F v) z⁻¹ * inclR (F := F) (Fv F v) z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz0, map_one]
    refine ⟨⟨inclR (Fv F v) z, inclR (Fv F v) z⁻¹, h1, h2⟩, hint z hz, hint z⁻¹ (by rw [map_inv₀, hz, inv_one]), ?_⟩
    change sigR (Fv F v) σ (inclR (Fv F v) z) = -inclR (Fv F v) z
    rw [sigR_inclR, hzdef, map_mul, AlgHom.commutes, hσξ, mul_neg, map_neg]
