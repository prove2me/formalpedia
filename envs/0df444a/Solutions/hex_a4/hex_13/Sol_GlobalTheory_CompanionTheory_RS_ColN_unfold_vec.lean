-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.ColN.unfold_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:32.198558+00:00
-- url     : https://prove2.me/submissions/329ca657-f16e-426a-97fa-5a7d4c837798

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_dd.hex_b1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_vecDomain
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.RS.ColN
theorem _root_.solution (ι : Type) [Fintype ι] (G : (ι → Ad E) → ℝ≥0∞) :
    ∫⁻ y, G y ∂vecMeasure E ι =
      ∑' c : ι → E, ∫⁻ x in vecDomain E ι, G (-x + fun t => algebraMap E (Ad E) (c t)) ∂vecMeasure E ι := by
  haveI : (vecMeasure E ι).IsNegInvariant := Measure.pi.isNegInvariant _
  haveI := GroundTheory.Global.countable_numberField E
  rw [← lintegral_neg_eq_self, (isAddFundamentalDomain_vecDomain (K := E) (ι := ι)).lintegral_eq_tsum']
  let e : (ι → E) ≃ vecLattice E ι := Equiv.ofBijective
    (fun c => ⟨fun t => algebraMap E (Ad E) (c t), c, rfl⟩) (by
      constructor
      · intro c c' h
        funext t
        exact NumberField.AdeleRing.algebraMap_injective (𝓞 E) E (congrFun (congrArg Subtype.val h) t)
      · rintro ⟨_, c, rfl⟩
        exact ⟨c, rfl⟩)
  rw [← e.tsum_eq]
  refine tsum_congr fun c => lintegral_congr fun x => ?_
  congr 1
  change -(-(fun t => algebraMap E (Ad E) (c t)) + x) = _
  rw [neg_add, neg_neg, add_comm]
end GlobalTheory.CompanionTheory.RS.ColN
