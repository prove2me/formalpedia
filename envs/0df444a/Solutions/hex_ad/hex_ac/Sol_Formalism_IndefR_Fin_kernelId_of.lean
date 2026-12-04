-- Prove2me | solution 1 for Formalism.IndefR.Fin.kernelId_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:59:57.905509+00:00
-- url     : https://prove2.me/submissions/57779d3a-7874-4764-b36e-4e16da53f6f9

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_ea.hex_66.Thm_Formalism_IndefR_Fin_psi_ne
import Theorems.hex_69.hex_75.Thm_Formalism_IndefR_Fin_psi_conj
import Theorems.hex_53.hex_ec.Thm_Formalism_IndefR_Fin_psi_cont
import Theorems.hex_0b.hex_59.Thm_Formalism_IndefR_Fin_cont_symplOH_left
import Theorems.hex_89.hex_2d.Thm_Formalism_IndefR_Fin_integrableOn_coef
import Theorems.hex_96.hex_f6.Thm_Formalism_IndefR_Fin_heis_shift_rat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c3.hex_d9.Thm_Formalism_IndefR_Fin_symplOH_add_left
import Theorems.hex_5a.hex_45.Thm_Formalism_IndefR_Fin_symplOH_add_right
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
namespace Formalism.IndefR.Fin
theorem _root_.solution (hC : CharComplete D) : KernelId D := by
  intro ψ hψ S T μ 𝓕 hμ h𝓕 f₁ f₁' f₂ f₂' h1 h1' h2 h2' hcoef x y
  obtain ⟨v, hv⟩ : ∃ v : WO S T, v = y - x := ⟨_, rfl⟩
  let φ : WO S T → ℂ := fun z => ψ (symplOH S T z v) *
    (f₁ (z + v) * conj (f₁' z) - f₂ (z + v) * conj (f₂' z))
  have hφc : Continuous φ := by
    have hs : Continuous fun z : WO S T => ψ (symplOH S T z v) :=
      (psi_cont hψ).comp (cont_symplOH_left S T v)
    exact hs.mul (((h1.3.comp (continuous_add_right v)).mul (Complex.continuous_conj.comp h1'.3)).sub
      ((h2.3.comp (continuous_add_right v)).mul (Complex.continuous_conj.comp h2'.3)))
  have hφp : ∀ γ w, φ (ratW T S γ + w) = φ w := by
    intro γ w
    have key : symplOH S T (ratW T S γ + w) v + -symplOH S T (ratW T S γ) (w + v) +
        symplOH S T (ratW T S γ) w = symplOH S T w v := by
      rw [symplOH_add_left, symplOH_add_right]
      ring
    have hconj : ∀ b : AF D.host.F, conj (ψ (-b)) = ψ b := fun b => by rw [psi_conj hψ, neg_neg]
    show ψ (symplOH S T (ratW T S γ + w) v) * (f₁ (ratW T S γ + w + v) * conj (f₁' (ratW T S γ + w)) -
        f₂ (ratW T S γ + w + v) * conj (f₂' (ratW T S γ + w))) =
      ψ (symplOH S T w v) * (f₁ (w + v) * conj (f₁' w) - f₂ (w + v) * conj (f₂' w))
    rw [add_assoc, h1.1 γ (w + v), h2.1 γ (w + v), h1'.1 γ w, h2'.1 γ w, map_mul, map_mul, hconj,
      ← key, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hφf : ∀ γ, ∫ z in 𝓕, φ z * ψ (symplO S T z (ratW T S γ)) ∂μ = 0 := by
    intro γ
    have hpt : ∀ z, φ z * ψ (symplO S T z (ratW T S γ)) = ψ (symplOH S T (ratW T S γ) v) *
        (heisO ψ S T (v + ratW T S γ) f₁ z * conj (f₁' z) -
          heisO ψ S T (v + ratW T S γ) f₂ z * conj (f₂' z)) := by
      intro z
      have e1 := heis_shift_rat S T hψ h1 v z γ
      have e2 := heis_shift_rat S T hψ h2 v z γ
      show ψ (symplOH S T z v) * (f₁ (z + v) * conj (f₁' z) - f₂ (z + v) * conj (f₂' z)) *
        ψ (symplO S T z (ratW T S γ)) = _
      linear_combination (-(conj (f₁' z))) * e1 + (conj (f₂' z)) * e2
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub (integrableOn_coef S T hψ h1 h1' _ μ 𝓕 hμ h𝓕)
      (integrableOn_coef S T hψ h2 h2' _ μ 𝓕 hμ h𝓕)]
    have hc := hcoef (v + ratW T S γ)
    unfold coefO at hc
    rw [hc, sub_self, mul_zero]
  have hφ0 := (hC ψ hψ S T).2 μ 𝓕 hμ h𝓕 φ hφc hφp hφf
  have hx := congrFun hφ0 x
  have hx' : ψ (symplOH S T x v) * (f₁ (x + v) * conj (f₁' x) - f₂ (x + v) * conj (f₂' x)) = 0 := hx
  have h0 := (mul_eq_zero.mp hx').resolve_left (psi_ne hψ _)
  rw [hv, add_sub_cancel] at h0
  exact sub_eq_zero.mp h0
end Formalism.IndefR.Fin
