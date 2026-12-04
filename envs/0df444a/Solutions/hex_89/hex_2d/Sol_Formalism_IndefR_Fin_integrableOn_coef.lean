-- Prove2me | solution 1 for Formalism.IndefR.Fin.integrableOn_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:49:30.815081+00:00
-- url     : https://prove2.me/submissions/444bb16f-6a6a-40bf-afe9-ff2540fc970b

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_e0.hex_22.Thm_Formalism_IndefR_Fin_integrableOn_of_periodic
import Theorems.hex_4e.hex_76.Thm_Formalism_IndefR_Fin_norm_theta_shift
import Theorems.hex_3e.hex_de.Thm_Formalism_IndefR_Fin_norm_heis_shift
import Theorems.hex_52.hex_57.Thm_Formalism_IndefR_Fin_cont_heis
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {f f' : MO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hf' : IsThetaFunO ψ S T f') (v : MO S T) (μ : Measure (MO S T)) (𝓕 : Set (MO S T))
    (hμ : μ.IsAddHaarMeasure) (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) :
    IntegrableOn (fun x => heisO ψ S T v f x * conj (f' x)) 𝓕 μ := by
  refine integrableOn_of_periodic S T _
    ((cont_heis S T hψ hf v).mul (Complex.continuous_conj.comp hf'.3)) (fun a z => ?_) μ 𝓕 hμ h𝓕
  show ‖heisO ψ S T v f (ratW T S a + z) * conj (f' (ratW T S a + z))‖ =
    ‖heisO ψ S T v f z * conj (f' z)‖
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_heis_shift S T hψ hf v a z,
    norm_theta_shift S T hψ hf' a z]
end Formalism.IndefR.Fin
