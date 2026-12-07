-- Prove2me | solution 2 for GlobalTheory.UnifEvery.ind_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:30.548355+00:00
-- url     : https://prove2.me/submissions/39d0cdb4-dc29-4cb9-b034-8b14ea229539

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
import Theorems.hex_a4.hex_fa.Thm_GlobalTheory_UnifEvery_smul_mem_latHat
import Theorems.hex_ae.hex_6a.Thm_GlobalTheory_UnifEvery_iA_mem
import Theorems.hex_d2.hex_bc.Thm_GlobalTheory_UnifEvery_map_smul_top
import Theorems.hex_23.hex_6e.Thm_GlobalTheory_UnifEvery_nsmul_mem_idl
import Theorems.hex_55.hex_f3.Thm_GlobalTheory_UnifEvery_Ind_isLevLift
import Theorems.hex_2a.hex_79.Thm_GlobalTheory_UnifEvery_ind_one_of
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree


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
theorem _root_.solution (hι : LatEmb V ι) {Kf : Subgroup (GA D V)} (hK : IsLevelK V l.M Kf) (hH : KfHalf V Kf l.M (Mc l))
    (κ : GA D V) : Ind V l ι 1 κ ↔ κ ∈ IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V l.M := by
  constructor
  · intro h
    refine (hK κ).1 ((hH κ).2 ⟨h.1.1, ((GlobalTheory.Member.AALev.congruences_agree D V κ).2 l.M (Mc l)).2 fun a ha => ?_⟩)
    rw [← map_smul_top hι] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    exact (h.isLevLift hι).2.2 a ha a ha rfl
  · intro h
    refine ind_one_of hι ⟨h.1, fun z hz => ?_⟩ fun a => ?_
    · obtain ⟨y, hy, e⟩ := h.2 z hz
      exact ⟨l.M • y, nsmul_mem hy _, by rw [one_smul, e]⟩
    · obtain ⟨w, hw, e⟩ := ((GlobalTheory.Member.AALev.congruences_agree D V κ).2 l.M ⊤).1
        (fun b _ z hz => h.2 _ (smul_mem_latHat (iA_mem b) hz)) (ι a)
        (by rw [Submodule.top_smul, ← hι.2]; exact LinearMap.mem_range_self ι a)
      exact e ▸ nsmul_mem_idl hw
end GlobalTheory.UnifEvery
