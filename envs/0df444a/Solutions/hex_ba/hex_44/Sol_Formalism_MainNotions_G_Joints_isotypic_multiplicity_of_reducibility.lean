-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isotypic_multiplicity_of_reducibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:43.948832+00:00
-- url     : https://prove2.me/submissions/9b92af70-acc9-4039-abba-ca8ec1d0814c

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hV : Formalism.MainNotions.CovariantDegrees.ValuationLemmaField D) (hdec : PolIsoDecomp) :
    Formalism.MainNotions.PlaneGramData.adm1 D := by
  intro p O _ _ _ _ _ r _ ι _ LL S
  have : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨hV1, hV2⟩ := hV
  refine ⟨fun F G => ⟨(hV1 (KK O) ι LL r S).1 F G, (hV1 (KK O) ι LL r S).2.1 F G⟩, fun d th => ?_⟩
  obtain ⟨e, he, hsum⟩ := hdec (KK O) ι LL r S
  have h2 := (hV2 (KK O) ι LL r S e he).1
  ext G
  constructor
  · rintro ⟨hP, hA⟩
    refine ⟨?_, hP⟩
    have hA' : ((th : ℤ) : WithTop ℤ) ≤ valS LL S G := hA
    have hmu := (h2 G th).1 hA'
    obtain ⟨T, hGT, hmem⟩ := hsum G
    change G ∈ (⨆ (ν : Fin r → ℤ) (_ : th ≤ ν (lastIdx r)), isoSub (Formalism.MainNotions.PlaneGramData.glE (KK O) LL S) ν)
    rw [hGT]
    refine Submodule.sum_mem _ fun mu _ => ?_
    by_cases h0 : e mu G = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem mu (Submodule.mem_iSup_of_mem (hmu mu h0) (hmem mu))
  · rintro ⟨hI, hP⟩
    refine ⟨hP, ?_⟩
    change ((th : ℤ) : WithTop ℤ) ≤ valS LL S G
    refine (h2 G th).2 fun mu hne => ?_
    by_contra hth
    apply hne
    have hle : (⨆ (ν : Fin r → ℤ) (_ : th ≤ ν (lastIdx r)), isoSub (Formalism.MainNotions.PlaneGramData.glE (KK O) LL S) ν) ≤
        LinearMap.ker (e mu) := by
      refine iSup_le fun ν => iSup_le fun hν => fun x hx => ?_
      have hne' : ν ≠ mu := fun h => hth (h ▸ hν)
      exact (he mu).2 ν hne' x hx
    exact hle hI
end Formalism.MainNotions.G.Joints
