-- Prove2me | solution 1 for GlobalTheory.EtC.KerLaurent.cobd_laurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:39:47.306487+00:00
-- url     : https://prove2.me/submissions/f1d7d6f8-9c0f-44a9-8172-05caf2474208

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
import Theorems.hex_71.hex_79.Thm_GlobalTheory_EtC_KerLaurent_level_one
import Theorems.hex_40.hex_04.Thm_GlobalTheory_EtC_KerLaurent_cobd_of_h1_zero
import Theorems.hex_a7.hex_3d.Thm_GlobalTheory_EtC_KerLaurent_cobd_of_retract
import Theorems.hex_a1.hex_73.Thm_GlobalTheory_EtC_KerLaurent_fixed_of_iso
import Theorems.hex_c2.hex_bd.Thm_GlobalTheory_EtC_KerLaurent_sec_flat
import Theorems.hex_36.hex_40.Thm_GlobalTheory_EtC_GmStep_spec_integral_surj
import Theorems.hex_79.hex_8d.Thm_GlobalTheory_EtC_b4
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KerLaurent
variable (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
namespace GlobalTheory.EtC.KerLaurent
theorem _root_.solution (q : ℕ) [NeZero q] (hint : Algebra.IsIntegral A A')
    (hker : RingHom.ker (algebraMap A A') ≤ nilradical A) (hq : IsUnit (q : A))
    (hA : ∀ j : ℤ, Subsingleton (Ht q (sp A) 1 j)) (i : ℤ)
    (σ : (free (ZMod q)).obj ((cech (fT A A')).obj (op ⦋1⦌)) ⟶ tw q i) (hσ : cobd σ = 0) : ∃ τ, σ = cobd τ := by
  have hi : (algebraMap A A').IsIntegral := fun a => hint.isIntegral a
  obtain ⟨hf1, hf2⟩ := GmStep.spec_integral_surj (algebraMap A A') hi hker
  have hqA : IsUnit (q : Γ(Spec (CommRingCat.of A), ⊤)) := by
    have := hq.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
    simpa using this
  have hE := GlobalTheory.EtC.b4 q (fB A A') hqA i
  haveI := hA i
  have hqT : IsUnit (q : A' ⊗[A] A') := by simpa using hq.map (algebraMap A (A' ⊗[A] A'))
  refine cobd_of_retract (cP A A') (cS A A') (fun σ' => ?_)
    (cobd_of_h1_zero _ (fB A A') hE (fun x => Subsingleton.elim _ _)) σ hσ
  obtain ⟨e, he⟩ := level_one A A'
  exact fixed_of_iso e _ _ he (sec_flat q _ hqT i) σ'
end GlobalTheory.EtC.KerLaurent
