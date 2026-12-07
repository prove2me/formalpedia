-- Prove2me | solution 1 for GlobalTheory.TrueGeo.NefFibUniq.nefFib_of_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:48.87928+00:00
-- url     : https://prove2.me/submissions/4533771f-7b68-49f6-8de4-ac87f20284d4

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
import Definitions.hex_b6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalIsometryIsometric
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_17.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElement
import Definitions.hex_f3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLog
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
import Definitions.hex_e4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifference
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIffStatement
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullbackStatement
import Definitions.hex_24.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullbackStatement
import Definitions.hex_54.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfInducedOfInduced
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_TrueGeo_NefFibUniq_surjective_of_models
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_TrueGeo_NefFibUniq_nefFib_of_induced_of_induced
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_19.hex_a6.Thm_GlobalTheory_ModelDom_exists_normal_dominating
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_b3.hex_70.Thm_GlobalTheory_T_nefFib_of_surjective_pullback
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_T_nefFib_pullback
import Theorems.hex_24.hex_4d.Thm_GlobalTheory_TrueGeo_InducedPow_induced_pow
import Theorems.hex_42.hex_18.Thm_GlobalTheory_TrueGeo_InducedPull_induced_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_c0.hex_4c.Thm_P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.HermIsom Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.NefFibUniq
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {A : Adl C Y}
namespace GlobalTheory.TrueGeo.NefFibUniq
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y)
    (M : TrueGeo.Model Y) (L : HermLB M.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 F) → ℝ),
    A.Induced M L k cf → A.NefFib → ArInt.NefFib L := by
  rintro F _ _ C Y A M L k cf hI ⟨M', L', k', cf', hI', hN'⟩
  obtain ⟨N, π, π', hN, hπ, hπ', hj, hj', hU, hU'⟩ := GlobalTheory.ModelDom.exists_normal_dominating F Y M M'
  have := M.ar.isIntegral
  have := M'.ar.isIntegral
  have := N.ar.isIntegral
  have h₁ := GlobalTheory.TrueGeo.InducedPow.induced_pow F C Y A N _ k k' cf (GlobalTheory.TrueGeo.InducedPull.induced_pull F C Y A M N π hπ hj L k cf hI)
  have h₂ := GlobalTheory.TrueGeo.InducedPow.induced_pow F C Y A N _ k' k cf' (GlobalTheory.TrueGeo.InducedPull.induced_pull F C Y A M' N π' hπ' hj' L' k' cf' hI')
  rw [mul_comm k' k] at h₂
  have hN₂ : ArInt.NefFib ((L'.pull π' hπ').pow k) :=
    (GlobalTheory.T.nefFib_pow_iff' _ N.X N.p N.ar.isProjOver _ k k.pos).2 (GlobalTheory.T.nefFib_pullback _ M'.X N.X M'.p N.p M'.ar.isProjOver N.ar.isProjOver π' hπ' L' hN')
  have hN₁ := nefFib_of_induced_of_induced N hN h₁ h₂ hN₂
  exact GlobalTheory.T.nefFib_of_surjective_pullback _ M.X N.X M.p N.p M.ar.isProjOver N.ar.isProjOver π hπ (surjective_of_models M N π hπ hU) L
    ((GlobalTheory.T.nefFib_pow_iff' _ N.X N.p N.ar.isProjOver _ k' k'.pos).1 hN₁)
end GlobalTheory.TrueGeo.NefFibUniq
