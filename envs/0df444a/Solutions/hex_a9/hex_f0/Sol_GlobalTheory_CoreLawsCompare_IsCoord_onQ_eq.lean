-- Prove2me | solution 1 for GlobalTheory.CoreLawsCompare.IsCoord.onQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:01:08.214418+00:00
-- url     : https://prove2.me/submissions/334c5a96-29a3-4f2f-9984-aa644874e4a4

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Theorems.hex_27.hex_81.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AutomorphismGroupTopologies_onQ_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoreLawsCompare
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {r : ℕ} (hr : V.rank = r)
variable {V hr} {V' : ConjugateFieldNorm.HSpace D.host.E r} {ψ : ConjugateFieldNorm.GA D.host.F V' ≃* GA D V}
namespace GlobalTheory.CoreLawsCompare
namespace IsCoord
theorem _root_.solution (h : IsCoord V hr V' ψ) (φ : GA D V → ℂ) (hφ : ∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) :
    AutomorphismGroupTopologies.onQ D.host.F V' (fun g => φ (ψ g)) = Formalism.L2.Pj.onQ V φ ∘ h.quotEquiv := by
  funext q
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  refine (AutomorphismGroupTopologies.onQ_mk D.host.F V' _ (fun γ hγ g => ?_) g).trans ?_
  · rw [map_mul, hφ _ ((h.mem_GQ γ).2 hγ)]
  · have e : (QuotientGroup.rightRel (GQ V)) (ψ g) (Quotient.out (Formalism.L2.Pj.autMk V (ψ g))) :=
      Quotient.exact (Quotient.out_eq (Formalism.L2.Pj.autMk V (ψ g))).symm
    rw [QuotientGroup.rightRel_apply] at e
    rw [← hφ _ e (ψ g), inv_mul_cancel_right]
    rfl
end IsCoord
end GlobalTheory.CoreLawsCompare
