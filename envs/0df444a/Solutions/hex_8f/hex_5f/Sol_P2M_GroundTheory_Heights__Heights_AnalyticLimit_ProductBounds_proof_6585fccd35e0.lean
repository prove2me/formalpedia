-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:05.580123+00:00
-- url     : https://prove2.me/submissions/bdd13abb-5807-4107-9c27-5d7485570529

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_73.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_da.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PProductBounds
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable isPotentialAdd
  isPotential_ofFun mIntCongrNull massIndep mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace ProductBounds
theorem _root_.solution (hM : ListProductMass.Statement) (hT : ListTailLogSmooth.Statement) :
    ProductBounds.Statement := by
  intro D X _ _ _ A R Om C₁
  obtain ⟨CE, hCE⟩ := hT A R Om C₁
  refine ⟨Om.vol, CE, fun th u hf => ⟨?_, hCE th u hf⟩⟩
  have hpot : ∀ i, IsPotential A (potForm (th i) (u i)) := fun i =>
    isPotentialAdd A _ _ (hf i).1.th_pot (isPotential_ofFun A _ (hf i).2)
  have hnull := DivisorNull.proof A R
  have hind : mInt A (fun i => potForm (th i) (u i)) (R.Yo.indicator 1) =
      mInt A (fun i => potForm (th i) (u i)) (fun _ => 1) :=
    mIntCongrNull A _ R.Yoᶜ hnull.1 hnull.2 _ _ fun x hx => by
      have hx' : x ∈ R.Yo := by simpa using hx
      simp [Set.indicator_of_mem hx']
  have hstokes : mInt A (fun i => potForm (th i) (u i)) (fun _ => 1) = mInt A th (fun _ => 1) :=
    massIndep A th u (fun i => (hf i).1.th_pot) (fun i => (hf i).2)
  refine ⟨?_, hind.trans hstokes, ?_⟩
  · intro j K hK hKc
    have h1 := mIntegrableCont A _ hpot (fun _ => (1 : ℝ)) continuous_const j K hK hKc
    have hO : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' R.Yo) :=
      (A.chart j).continuousOn_symm.isOpen_inter_preimage (A.chart j).open_target R.isOpen_Yo
    refine (h1.indicator hO.measurableSet).congr_fun (fun y hy => ?_) hKc.measurableSet
    by_cases hy' : (A.chart j).symm y ∈ R.Yo
    · have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' R.Yo := ⟨hK hy, hy'⟩
      simp [Set.indicator_of_mem hyO, Set.indicator_of_mem hy']
    · have hyO : y ∉ (A.chart j).target ∩ (A.chart j).symm ⁻¹' R.Yo := fun h => hy' h.2
      simp [Set.indicator_of_notMem hyO, Set.indicator_of_notMem hy']
  · rw [← hstokes]
    exact hM A R Om C₁ th u hf
end ProductBounds
end GroundTheory.Heights₂.Heights.AnalyticLimit
