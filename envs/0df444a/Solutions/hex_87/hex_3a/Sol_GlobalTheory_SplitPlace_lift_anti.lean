-- Prove2me | solution 1 for GlobalTheory.SplitPlace.lift_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:27:07.433165+00:00
-- url     : https://prove2.me/submissions/06bb4148-4438-46cc-93ca-bbca30c1caf6

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_SplitPlace_lift_dc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
variable {G : Type} [Group G]
variable {H : Type} [Group H] {ρ : G →* H} {S : G → Prop} {K : Set G} {K' : Subgroup H}
namespace GlobalTheory.SplitPlace
theorem _root_.solution (hm : ∀ x y, S x → S y → S (x * y)) (hex : ∀ a, ∃ g, S g ∧ ρ g = a)
    (hinj : ∀ x y, S x → S y → ρ x = ρ y → x = y) (hK : ∀ g, S g → (g ∈ K ↔ ρ g ∈ K')) (t : H → H)
    (t1 : ∀ x y, t (x * y) = t y * t x) (t2 : ∀ x, t (t x) = x) (t3 : ∀ x ∈ K', t x ∈ K')
    (t4 : ∀ x, ∃ a b : K', t x = a * x * b) :
    ∃ θ : G → G, (∀ g, S g → S (θ g)) ∧ (∀ x y, S x → S y → θ (x * y) = θ y * θ x) ∧
      (∀ x, S x → θ (θ x) = x) ∧ (∀ k ∈ {k | k ∈ K ∧ S k}, θ k ∈ K) ∧
      ∀ g, S g → ∃ a ∈ {k | k ∈ K ∧ S k}, ∃ b ∈ {k | k ∈ K ∧ S k}, θ g = a * g * b := by
  choose ψ hψs hψ using id hex
  refine ⟨fun g => ψ (t (ρ g)), fun g _ => hψs _, fun x y _ _ => ?_, fun x hx => ?_, fun k hk => ?_, fun g hg => ?_⟩
  · refine hinj _ _ (hψs _) (hm _ _ (hψs _) (hψs _)) ?_
    rw [hψ, map_mul, map_mul, hψ, hψ, t1]
  · refine hinj _ _ (hψs _) hx ?_
    rw [hψ, hψ, t2]
  · exact (hK _ (hψs _)).2 (by rw [hψ]; exact t3 _ ((hK k hk.2).1 hk.1))
  · obtain ⟨a, b, h⟩ := t4 (ρ g)
    exact lift_dc hm hex hinj hK hg (hψs _) ⟨a, a.2, b, b.2, by rw [hψ, h]⟩
end GlobalTheory.SplitPlace
