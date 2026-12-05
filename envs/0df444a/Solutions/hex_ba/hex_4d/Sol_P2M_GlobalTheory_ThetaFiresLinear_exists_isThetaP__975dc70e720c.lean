-- Prove2me | solution 1 for P2M_GlobalTheory_ThetaFiresLinear_exists_isThetaP__975dc70e720c
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:32:36.203708+00:00
-- url     : https://prove2.me/submissions/7a97b0d1-5793-4050-bced-0889f5b0f4d5

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_fc.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ThetaKernelFiring
import Definitions.hex_42.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaPrimeMultiplicity
import Definitions.hex_05.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaPrimeMultOfFiresAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
namespace GlobalTheory.ThetaFiresLinear
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {G' H' S' Sinf TK Tau : Type} [MeasurableSpace H'] [AddCommGroup S'] [Module ℂ S'] [AddCommGroup Sinf] [Module ℂ Sinf]
  [AddCommGroup TK] [Module ℂ TK] [AddCommGroup Tau] [Module ℂ Tau]
private theorem portHelperd16f7eeee608 (ν : Measure H') (𝓕 : Set H') (th : G' → H' → S' →ₗ[ℂ] ℂ) (pt : Sinf →ₗ[ℂ] S')
    (io : TK →ₗ[ℂ] Tau →ₗ[ℂ] Sinf) (A : Submodule ℂ (H' → Tau))
    (hint : ∀ f : A, ∀ e g, IntegrableOn (fun h => th g h (pt (io e ((f : H' → Tau) h)))) 𝓕 ν) :
    ∃ thP, Lift.IsThetaP ν 𝓕 (fun g h s => th g h s) (fun s => pt s) io A thP := by
  refine ⟨LinearMap.mk₂ ℂ (fun f e g => ∫ h in 𝓕, th g h (pt (io e ((f : H' → Tau) h))) ∂ν) ?_ ?_ ?_ ?_, hint,
    fun f e g => rfl⟩
  · intro f f' e
    funext g
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
    exact integral_add (hint f e g) (hint f' e g)
  · intro c f e
    funext g
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul]
    exact integral_smul c _
  · intro f e e'
    funext g
    simp only [Pi.add_apply, map_add, LinearMap.add_apply]
    exact integral_add (hint f e g) (hint f e' g)
  · intro c f e
    funext g
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply]
    exact integral_smul c _
end Gen
end GlobalTheory.ThetaFiresLinear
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaFiresLinear
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G' H' S' Sinf TK Tau : Type} [MeasurableSpace H'] [AddCommGroup S'] [Module ℂ S'] [AddCommGroup Sinf] [Module ℂ Sinf]
  [AddCommGroup TK] [Module ℂ TK] [AddCommGroup Tau] [Module ℂ Tau]

theorem solution (ν : Measure H') (𝓕 : Set H') (th : G' → H' → S' → ℂ) (pt : Sinf → S')
    (thL : G' → H' → S' →ₗ[ℂ] ℂ) (ptL : Sinf →ₗ[ℂ] S') (h1 : ∀ g h s, th g h s = thL g h s) (h2 : ∀ s, pt s = ptL s)
    (io : TK →ₗ[ℂ] Tau →ₗ[ℂ] Sinf) (A : Submodule ℂ (H' → Tau))
    (hint : ∀ f : A, ∀ e g, IntegrableOn (fun h => th g h (pt (io e ((f : H' → Tau) h)))) 𝓕 ν) :
    ∃ thP, Lift.IsThetaP ν 𝓕 th pt io A thP := by
  obtain rfl : th = fun g h s => thL g h s := funext fun g => funext fun h => funext fun s => h1 g h s
  obtain rfl : pt = fun s => ptL s := funext h2
  exact GlobalTheory.ThetaFiresLinear.portHelperd16f7eeee608 ν 𝓕 thL ptL io A hint
