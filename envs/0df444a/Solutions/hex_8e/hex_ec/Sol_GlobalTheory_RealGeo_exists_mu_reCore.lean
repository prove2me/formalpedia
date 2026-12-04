-- Prove2me | solution 1 for GlobalTheory.RealGeo.exists_mu_reCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:30:08.338756+00:00
-- url     : https://prove2.me/submissions/29f5d9d8-55fb-4f7b-8669-a6603e63ac74

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoreLawsForReplacedHeckeCharacters
import Theorems.hex_2a.hex_e2.Thm_GlobalTheory_RealGeo_jMemL2_of_muUnit
import Theorems.hex_b6.hex_b8.Thm_GlobalTheory_RealGeo_peterson_norm_independent_of_unitary_character
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ea.hex_c3.Thm_GlobalTheory_Member_exists_muVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealGeo
namespace GlobalTheory.RealGeo
theorem _root_.solution : ∀ (D : D7) (T : CoreJ D) (chiW : ℕ → (T.Q.c.F →+* ℂ) → (AE D)ˣ →* Circle), LawsJ T → LawsCore T.toCore → (∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → IsHeckeChar D (chiW j σ) ∧ (∀ a, chiW j σ (idF D a) = 1) ∧ MuConj T.σ₀ σ (chiW j T.σ₀) (chiW j σ)) → ∃ mu, LawsJ (reCore T T.dict mu chiW T.x₀ T.cE) ∧ LawsCore (reCore T T.dict mu chiW T.x₀ T.cE).toCore := by
  intro D T chiW hJ hC hchi
  have hex : ∀ j σ, ∃ mu : GA D (T.V j σ) → ℂ, InR D j → GoodEmb T.Q.c σ →
      MuVal (T.V j σ) (chiW j σ) mu ∧ MuUnit (T.V j σ) (T.dict j σ) mu ∧ Continuous mu := by
    intro j σ
    by_cases h : InR D j ∧ GoodEmb T.Q.c σ
    · obtain ⟨mu, h1, h2, h3, h4, h5⟩ := GlobalTheory.Member.exists_muVal D (T.V j σ) (chiW j σ) (hchi j h.1 σ h.2).1
        (hchi j h.1 σ h.2).2.1
      exact ⟨mu, fun hj hσ => ⟨h1, ⟨h2, h3, h4, (hJ.muUnit j hj σ hσ).2.2.2⟩, h5⟩⟩
    · exact ⟨fun _ => 1, fun hj hσ => absurd ⟨hj, hσ⟩ h⟩
  choose mu hmu using hex
  have hL : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → CuspL2 (T.U j) σ (T.V j σ) (T.dict j σ) (mu j σ) :=
    fun j hj σ hσ a n hd => jMemL2_of_muUnit (hJ.muUnit j hj σ hσ) (hmu j σ hj hσ).2.1 (hJ.muCont j hj σ hσ)
      (hmu j σ hj hσ).2.2 (hJ.cuspidalL2Subspace j hj σ hσ a n hd)
  have hLM : LawsM (reCore T T.dict mu chiW T.x₀ T.cE).toCore :=
    { pins := hJ.pins
      half := hJ.half
      evalWD := hJ.evalWD
      unf := hJ.unf
      unTest := hJ.unTest
      chiTriv := hJ.chiTriv
      dictU := hJ.dictU
      spaceW := hJ.spaceW
      levelK := hJ.levelK
      xiAbs := hJ.xiAbs
      muUnit := fun j hj σ hσ => (hmu j σ hj hσ).2.1
      muCont := fun j hj σ hσ => (hmu j σ hj hσ).2.2
      finVol := hJ.finVol
      cuspFD := hJ.cuspFD
      supDef := hJ.supDef
      cuspidalL2Subspace := hL
      l2Def := fun j hj σ hσ a n hd f h0 => hJ.l2Def j hj σ hσ a n hd f
        ((peterson_norm_independent_of_unitary_character (hJ.muUnit j hj σ hσ) (hmu j σ hj hσ).2.1 (hJ.cuspidalL2Subspace j hj σ hσ a n hd)
          (hL j hj σ hσ a n hd) f).symm.trans h0)
      unitIndep := hJ.unitIndep
      ptNe := hJ.ptNe }
  refine ⟨mu, ?_, ?_⟩
  · exact
      { toLawsM := hLM
        cUnit := hJ.cUnit
        muVal := fun j hj σ hσ => (hmu j σ hj hσ).1
        muConj := fun j hj σ hσ => (hchi j hj σ hσ).2.2
        intAll := hJ.intAll
        modelW := hJ.modelW
        familyUniformisationBasePointOrthogonal := hJ.familyUniformisationBasePointOrthogonal
        kfHalf := hJ.kfHalf
        adPin := hJ.adPin }
  · exact
      { toLawsM := hLM
        cuspMul := hC.cuspMul
        latZ := hC.latZ
        cuNe := hC.cuNe
        expo := hC.expo }
end GlobalTheory.RealGeo
