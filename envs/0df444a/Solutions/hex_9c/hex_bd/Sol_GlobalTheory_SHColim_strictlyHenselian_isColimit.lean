-- Prove2me | solution 1 for GlobalTheory.SHColim.strictlyHenselian_isColimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:42.634324+00:00
-- url     : https://prove2.me/submissions/95824c73-4fbc-44e7-9fde-e4a4382851ad

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_95.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomExtLocalization
import Definitions.hex_e7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTrans
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Definitions.hex_d0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StrictlyHenselianIsColimit
import Theorems.hex_c2.hex_19.Thm_GlobalTheory_SHColim_isLocalHom_trans
import Theorems.hex_ad.hex_c6.Thm_GlobalTheory_SHColim_isLocalHom_g
import Theorems.hex_d2.hex_09.Thm_GlobalTheory_SHColim_isStalk_O
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.SHColim
attribute [instance] SHD.ring SHD.alg SHD.hens SHD.loc
namespace GlobalTheory.SHColim
theorem _root_.solution : ∀ (q : ℕ) (A : Type) [CommRing A] [IsLocalRing A], SH A → IsUnit (q : A) →
  ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ CommRingCat.{0})
    (ι : D ⟶ (Functor.const J).obj (CommRingCat.of A)) (_ : IsColimit (Cocone.mk _ ι))
    (hl : ∀ j, IsLocalRing (D.obj j)),
    (∀ j, ∃ (B : Type) (_ : CommRing B) (_ : Algebra.FiniteType ℤ B)
      (s : Spec (CommRingCat.of (D.obj j)) ⟶ Spec (CommRingCat.of B)), IsStalk (D.obj j) s) ∧
    (∀ j, IsUnit (q : D.obj j)) ∧ (∀ {j k : J} (f : j ⟶ k), IsLocalHom (D.map f).hom) ∧
    ∀ j, IsLocalHom (ι.app j).hom := by
  intro q A _ _ hSH hq
  obtain ⟨hH, hsep⟩ := hSH
  let u : A := ↑hq.unit⁻¹
  refine ⟨Idx A u, inferInstance, inferInstance, Dfun u, ιcoc u, isColimit u, fun j => (inferInstance : IsLocalRing (O A j.1)),
    fun j => ?_, fun j => ?_, fun f => isLocalHom_trans (leOfHom f), fun j => isLocalHom_g j.1⟩
  · exact ⟨j.1, inferInstance, (Subalgebra.fg_iff_finiteType _).1 j.2.1, _, isStalk_O j.1⟩
  · have hqB : IsUnit ((q : ℕ) : j.1) :=
      isUnit_iff_exists_inv.2 ⟨⟨u, j.2.2⟩, Subtype.ext (by simp [u])⟩
    show IsUnit ((q : ℕ) : O A j.1)
    rw [← map_natCast (fromB j.1) q]
    exact hqB.map _
end GlobalTheory.SHColim
