-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.nonempty_gam_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:48:58.2772+00:00
-- url     : https://prove2.me/submissions/037dbb47-9d3e-4a33-a90d-053a7cea4ecc

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_82.hex_bd.Thm_Formalism_L2_DIV_conjIn_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bb.hex_38.Thm_Formalism_UG_Final_BCMem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
variable {V K}
namespace GlobalTheory.Mass.Levels
theorem _root_.solution (c : Cl D.sp.cm V.gram K) :
    Nonempty (Gam c ≃ stabAt (UQ D.sp.cm V.gram) (K.subgroupOf (UA D.sp.cm V.gram)) c.out) := by
  haveI : Nontrivial (Af D.host.F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 D.host.F)
    exact (Formalism.UG.evalV D.host.F ⟨P, hP.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField _)⟩).toRingHom.domain_nontrivial
  haveI : Nontrivial (EAf D) :=
    (Algebra.TensorProduct.includeRight_injective (R := D.host.F) (A := D.host.E) (B := Af D.host.F)
      (algebraMap D.host.F D.host.E).injective).nontrivial
  have hm : ∀ γ : UR D.sp.cm V.gram, bc (inclE (F := D.host.F) (Af D.host.F)) γ.1 ∈ UA D.sp.cm V.gram := fun γ =>
    Formalism.UG.Final.BCMem _ _ (Fin V.rank) (D.sp.cm.sig : D.host.E →+* D.host.E)
      (Formalism.UG.sigR D.sp.cm.sig (Af D.host.F)) (inclE (F := D.host.F) (Af D.host.F))
      (RingHom.ext fun _ => rfl) V.gram γ.1 γ.2
  refine ⟨Equiv.ofBijective (fun x => ⟨⟨⟨_, hm x.1⟩, x.1.1, x.1.2, rfl⟩, ?_⟩) ⟨fun x y e => ?_, ?_⟩⟩
  · have h : Formalism.L2.DIV.conjIn _ _ _ x.1 ∈ K := x.2
    rw [Formalism.L2.DIV.conjIn_apply] at h
    exact h
  · have e1 := congrArg (fun z => z.1.1.1.1) e
    exact Subtype.ext (Subtype.ext (Units.ext
      (Matrix.map_injective (inclE (F := D.host.F) (E := D.host.E) (Af D.host.F)).injective e1)))
  · rintro ⟨⟨⟨g, hg⟩, u, hu, e⟩, h⟩
    obtain rfl : bc (inclE (F := D.host.F) (Af D.host.F)) u = g := e
    refine ⟨⟨⟨u, hu⟩, ?_⟩, rfl⟩
    change Formalism.L2.DIV.conjIn _ _ _ _ ∈ K
    rw [Formalism.L2.DIV.conjIn_apply]
    exact h
end GlobalTheory.Mass.Levels
