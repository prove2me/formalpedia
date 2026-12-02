-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:07.397985+00:00
-- url     : https://prove2.me/submissions/35082d6d-4d84-458c-b42f-b5a0ed42c5a7

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCThree
import Definitions.hex_4d.hex_28.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCTwo
import Definitions.hex_c8.hex_9e.Def_Development_EtaleCohomology_TateTwists_FinitaryBaseChangeInjective
import Definitions.hex_5b.hex_d2.Def_Development_EtaleCohomology_TateTwists_FinitaryFilteredColimit
import Definitions.hex_a5.hex_98.Def_Development_EtaleCohomology_TateTwists_FinitaryLowerBound
import Definitions.hex_d2.hex_a5.Def_Development_EtaleCohomology_TateTwists_StrictHenselianEtaleSection
import Definitions.hex_ac.hex_86.Def_Development_EtaleCohomology_TateTwists_EtaleChapterAFive
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Theorems.hex_00.hex_e9.Thm_LateralTheory_EtaleFoundations_CongruenceLocalDecomposition_indEt_trans
import Theorems.hex_f8.hex_90.Thm_LateralTheory_EtaleFoundations_CongruenceLocalDecomposition_bij_of_subsingleton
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
namespace LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
theorem _root_.solution (hA9 : EtaleChapterANine) (hB2 : StrictHenselianAcyclic) (hH0 : H0) (hB3 : B3ind) (hAic : AicBasic) (hInd : IndDom) (hLoc : LocDom)
    (hBc : BcInd) (hD2 : Deg2) (hD1 : Deg1) : LateralTheory.EtaleFoundations.EtaleChapterCThree := by
  intro q _ T _ _ _ hT hq B _ _ _ _ _ i
  refine hB3 q T (FractionRing T) B i ?_
  intro A _ _ _ _ hA hBA
  letI : Algebra (Polynomial T) A := ((algebraMap B A).comp (algebraMap (Polynomial T) B)).toAlgebra
  haveI : IsScalarTower (Polynomial T) B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower T (Polynomial T) A := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply T B A, IsScalarTower.algebraMap_apply T (Polynomial T) B]
    rfl
  have hI : IndEt (Polynomial T) A := indEt_trans (Polynomial T) B A hBA
  obtain ⟨hn, hK, hP⟩ := hAic T hT
  obtain ⟨hH, hs⟩ := hA
  obtain ⟨hd, -, hinj⟩ := hInd (Polynomial T) A hI
  have hinjT : Function.Injective (algebraMap T A) := by
    rw [IsScalarTower.algebraMap_eq T (Polynomial T) A, RingHom.coe_comp]
    exact hinj.comp Polynomial.C_injective
  haveI := hLoc T A hinjT
  have hqK : IsUnit (q : FractionRing T) := by simpa using hq.map (algebraMap T (FractionRing T))
  intro n
  rcases lt_trichotomy n 0 with h | h | h
  · exact bij_of_subsingleton _ ((hA9 _ _).1 _ n h) ((hA9 _ _).1 _ n h)
  · subst h
    exact hH0 q A _ _ ⟨(hP q hq).some.map (algebraMap T A)⟩ i
  · refine bij_of_subsingleton _ (hB2 _ A ⟨hH, hs⟩ _ n h) ?_
    rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h2
    · subst h1
      exact hD1 q T hT hq A ⟨hH, hs⟩ hI i
    · exact hD2 q (FractionRing T) _ (genHom T (FractionRing T) A) hqK (hBc T _ A hI) n i h2
end LateralTheory.EtaleFoundations.CongruenceLocalDecomposition
