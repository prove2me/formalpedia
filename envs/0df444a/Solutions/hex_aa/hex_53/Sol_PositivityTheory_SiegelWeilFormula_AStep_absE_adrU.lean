-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.absE_adrU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:24:56.672242+00:00
-- url     : https://prove2.me/submissions/04dce306-a17a-4b91-875b-f426a6078b71

import Definitions.hex_18.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneAdr
import Definitions.hex_85.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneSmulAdr
import Theorems.hex_c1.hex_8b.Thm_PositivityTheory_SiegelWeilFormula_AStep_evInf_adr
import Theorems.hex_ee.hex_37.Thm_PositivityTheory_SiegelWeilFormula_AStep_evFin_adr
import Theorems.hex_af.hex_91.Thm_PositivityTheory_SiegelWeilFormula_AStep_norm_adr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution (h : IsCMExt F E σ) (w : InfinitePlace F) (τ : ℝ) :
    haveI := h.1
    ((absE F E (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ)) : ℝ≥0) : ℝ) = Real.exp (2 * τ) := by
  haveI := h.1
  have hfin : ∀ v, GlobalTheory.Doubling.absEv F E v (GlobalTheory.Doubling.unitFin F E v
      (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ))) = 1 := by
    intro v
    have h1 : GlobalTheory.Doubling.unitFin F E v
        (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ)) = 1 := by
      apply Units.ext
      show GlobalTheory.AdelicU.compFin F E v (algebraMap (AF F) (AE F E) (adr w (Real.exp τ))) = 1
      rw [Algebra.TensorProduct.algebraMap_apply]
      show Algebra.TensorProduct.map (GlobalTheory.AdelicU.evFin F v) (AlgHom.id F E)
        (adr w (Real.exp τ) ⊗ₜ[F] (1 : E)) = 1
      rw [Algebra.TensorProduct.map_tmul, evFin_adr, AlgHom.id_apply, ← Algebra.TensorProduct.one_def]
    rw [h1, map_one]
  have hinf : ∀ u, (GlobalTheory.Doubling.absEw F E u (GlobalTheory.Doubling.unitInf F E u
      (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ))) : ℝ) =
      |if u = w then Real.exp τ else 1| ^ 2 := by
    intro u
    have hval : ((GlobalTheory.Doubling.unitInf F E u
        (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ)) : (TensorProduct F u.Completion E)ˣ) :
          TensorProduct F u.Completion E) =
        algebraMap u.Completion (TensorProduct F u.Completion E) ((adr w (Real.exp τ)).1 u) := by
      show GlobalTheory.AdelicU.compInf F E u (algebraMap (AF F) (AE F E) (adr w (Real.exp τ))) = _
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
      show Algebra.TensorProduct.map (GlobalTheory.AdelicU.evInf F u) (AlgHom.id F E)
        (adr w (Real.exp τ) ⊗ₜ[F] (1 : E)) = _
      rw [Algebra.TensorProduct.map_tmul, evInf_adr, AlgHom.id_apply]
      rfl
    have hmult : u.mult = 1 := by
      rw [NumberField.InfinitePlace.mult, if_pos (NumberField.IsTotallyReal.isReal u)]
    show ((‖Algebra.norm u.Completion ((GlobalTheory.Doubling.unitInf F E u
        (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ)) : (TensorProduct F u.Completion E)ˣ) :
          TensorProduct F u.Completion E)‖₊ ^ u.mult : ℝ≥0) : ℝ) = _
    rw [hval, hmult, pow_one, Algebra.norm_algebraMap, Module.finrank_baseChange, h.2.2.1, coe_nnnorm,
      norm_pow, norm_adr]
  show (((∏ u, GlobalTheory.Doubling.absEw F E u (GlobalTheory.Doubling.unitInf F E u
      (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ)))) *
      ∏ᶠ v, GlobalTheory.Doubling.absEv F E v (GlobalTheory.Doubling.unitFin F E v
      (Units.map (algebraMap (AF F) (AE F E)).toMonoidHom (adrU w τ))) : ℝ≥0) : ℝ) = _
  rw [finprod_eq_one_of_forall_eq_one hfin, mul_one, NNReal.coe_prod, Finset.prod_eq_single w]
  · rw [hinf, if_pos rfl, Real.abs_exp, sq, ← Real.exp_add, two_mul]
  · intro b _ hb
    rw [hinf, if_neg hb, abs_one, one_pow]
  · intro hw
    exact absurd (Finset.mem_univ w) hw
end PositivityTheory.SiegelWeilFormula.AStep
