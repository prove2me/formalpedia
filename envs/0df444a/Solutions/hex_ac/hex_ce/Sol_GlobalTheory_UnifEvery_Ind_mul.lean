-- Prove2me | solution 1 for GlobalTheory.UnifEvery.Ind.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:13.686153+00:00
-- url     : https://prove2.me/submissions/f72adaed-64ad-4256-a58b-20af4913c74c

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
import Theorems.hex_19.hex_6f.Thm_GlobalTheory_UnifEvery_finHom_mul
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_UnifEvery_levSet_mul
import Theorems.hex_dc.hex_72.Thm_GlobalTheory_UnifEvery_stab_idl
import Theorems.hex_92.hex_76.Thm_GlobalTheory_UnifEvery_sub_mem_idl
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec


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
theorem _root_.solution (hι : LatEmb V ι) {γ γ' : LevGrp Dw l} {κ κ' : GA D V} (h : Ind V l ι γ κ) (h' : Ind V l ι γ' κ') :
    Ind V l ι (γ * γ') (κ * κ') := by
  refine ⟨levSet_mul h.1 h'.1, fun a => ?_⟩
  have h3 : finVec V (ι (liftLa γ (liftLa γ' a))) - finVec V (ι (liftLa (γ * γ') a)) ∈ idl V l.Mb := by
    rw [sub_mem_idl hι, liftLa_spec, liftLa_spec, liftLa_spec]
    rfl
  have := add_mem (add_mem (stab_idl h.1 (h'.2 a)) (h.2 (liftLa γ' a))) h3
  rw [Matrix.mulVec_sub, ← finHom_mul] at this
  convert this using 1
  abel
end Ind
end GlobalTheory.UnifEvery
