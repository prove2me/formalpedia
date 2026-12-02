-- Prove2me | solution 1 for GlobalTheory.CechOne.tensor3_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:01:26.278158+00:00
-- url     : https://prove2.me/submissions/abcb120b-32a3-4638-8947-c668b8475b94

import Mathlib
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_7e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsLimitWidePullback
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTensorWidePullbackLimit
import Theorems.hex_ae.hex_44.Thm_GlobalTheory_CechOne_triple_tensor_ring_hom_ext
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.CechOne
theorem _root_.solution (T : Type) [CommRing T] (g : Fin (2 + 1) → (B →+* T)) (c : A →+* T)
    (hg : ∀ i, (g i).comp (algebraMap A B) = c) :
    ∃! u : B ⊗[A] (B ⊗[A] B) →+* T, u.comp (algebraMap A _) = c ∧ ∀ i, u.comp (l3 A B i) = g i := by
  letI : Algebra A T := c.toAlgebra
  let G : Fin (2 + 1) → (B →ₐ[A] T) := fun i =>
    { g i with
      commutes' := fun a => by
        have := RingHom.congr_fun (hg i) a
        simpa [RingHom.algebraMap_toAlgebra] using this }
  let inner : B ⊗[A] B →ₐ[A] T := Algebra.TensorProduct.lift (G 1) (G 2) (fun _ _ => Commute.all _ _)
  let U : B ⊗[A] (B ⊗[A] B) →ₐ[A] T := Algebra.TensorProduct.lift (G 0) inner (fun _ _ => Commute.all _ _)
  have hU : ∀ i, U.toRingHom.comp (l3 A B i) = g i := by
    intro i
    fin_cases i <;>
    · ext x
      simp [l3, U, inner, G]
  refine ⟨U.toRingHom, ⟨?_, hU⟩, ?_⟩
  · ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rfl
  · rintro u ⟨-, hu⟩
    exact triple_tensor_ring_hom_ext A B _ _ (fun i => (hu i).trans (hU i).symm)
end GlobalTheory.CechOne
