-- Prove2me | solution 1 for GlobalTheory.UnifEvery.Ind.isLevLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:54:04.600795+00:00
-- url     : https://prove2.me/submissions/022521df-d6f6-415a-b228-c1ab0899c131

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDeterminantCongruentElement
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalVectorMemIdealCompletedLatticeIffStatement
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLatticeCongruence
import Definitions.hex_a0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAutomorphismModHalfLevelStatement
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Theorems.hex_cf.hex_fd.Thm_GlobalTheory_UnifEvery_mem_levSet_one
import Theorems.hex_19.hex_6f.Thm_GlobalTheory_UnifEvery_finHom_mul
import Theorems.hex_dc.hex_72.Thm_GlobalTheory_UnifEvery_stab_idl
import Theorems.hex_12.hex_7d.Thm_GlobalTheory_UnifEvery_inf_idl
import Theorems.hex_a8.hex_a2.Thm_GlobalTheory_UnifEvery_Mc_ne
import Theorems.hex_07.hex_5a.Thm_GlobalTheory_UnifEvery_iota_mem_idl
import Theorems.hex_92.hex_76.Thm_GlobalTheory_UnifEvery_sub_mem_idl
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d0.hex_0b.Thm_Formalism_L2_Pj_PiHalf_coprime
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_RecDict_finHom_inv_mulVec_mem
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Level H)
variable {l} {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)}
namespace GlobalTheory.UnifEvery
namespace Ind
theorem _root_.solution (hι : LatEmb V ι) {γ : LevGrp Dw l} {κ : GA D V} (h : Ind V l ι γ κ) :
    IsLevLift l V ι γ κ := by
  have h1 := mem_levSet_one.1 h.1
  refine ⟨h1.1, ?_, fun a ha a' ha' e => ?_⟩
  · refine Set.Subset.antisymm ?_ fun z hz => ⟨_, GlobalTheory.RecDict.finHom_inv_mulVec_mem V κ h1.2 z hz, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact h1.2 z hz
    · show (finHom V κ).1 *ᵥ _ = z
      rw [← finHom_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec]
  · refine inf_idl l.prod l.coprime ?_ ?_
    · have := add_mem (h.2 a) ((sub_mem_idl hι (liftLa γ a) a').2 (by rw [liftLa_spec, e]))
      rwa [sub_add_sub_cancel] at this
    · exact sub_mem (stab_idl h.1 ((iota_mem_idl hι (Mc_ne l) a).2 ha)) ((iota_mem_idl hι (Mc_ne l) a').2 ha')
end Ind
end GlobalTheory.UnifEvery
