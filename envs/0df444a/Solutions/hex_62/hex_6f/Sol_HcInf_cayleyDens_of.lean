-- Prove2me | solution 1 for HcInf.cayleyDens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:22.523706+00:00
-- url     : https://prove2.me/submissions/62b57b81-1797-40d2-a20f-34a1452e3cd2

import Definitions.hex_cd.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousAdelicGL2Det
import Definitions.hex_6c.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PreimageSubsetImage
import Theorems.hex_5f.hex_9c.Thm_HcInf_continuousOn_cayInv
import Theorems.hex_2f.hex_f1.Thm_HcInf_betaH_apply
import Theorems.hex_e4.hex_13.Thm_HcInf_preimage_subset_image
import Theorems.hex_e6.hex_76.Thm_HcInf_cayF_eq_of
import Theorems.hex_02.hex_1c.Thm_HcInf_cayF_spec
import Theorems.hex_26.hex_fb.Thm_HcInf_cayF_zero
import Theorems.hex_50.hex_e2.Thm_HcInf_cayInv_cayF
import Theorems.hex_57.hex_0e.Thm_HcInf_cayley_inverse_iff
import Theorems.hex_93.hex_fc.Thm_HcInf_cayley_inverse_measurable
import Theorems.hex_4c.hex_cf.Thm_HcInf_continuousAt_rhoH
import Theorems.hex_a1.hex_f2.Thm_HcInf_continuousOn_cayF
import Theorems.hex_aa.hex_94.Thm_HcInf_isOpen_cayley_domain
import Theorems.hex_6a.hex_99.Thm_HcInf_isOpen_cell_domain
import Theorems.hex_9c.hex_3d.Thm_HcInf_mat_one
import Theorems.hex_a7.hex_16.Thm_HcInf_measurable_cayF
import Theorems.hex_df.hex_bf.Thm_HcInf_measurable_rhoH
import Theorems.hex_16.hex_74.Thm_HcInf_rhoH_pos
import Theorems.hex_19.hex_38.Thm_HcInf_zero_mem_cayley_domain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HcInf
open HcS.BasicNotions Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace HcInf
theorem _root_.solution (hH : HuaInv) (hL : LocalHaarUnique) (hE : ExpCay) : CayleyDens := by
  intro P Q m hm c hc0 hcT lam hlam hlim
  haveI := hlam.1
  haveI := hm
  set β := betaH P Q lam with hβdef
  set W := cayS (D0 P Q) with hWdef
  have hWo : IsOpen W := isOpen_cayley_domain
  have h1W : (1 : UpqT P Q) ∈ W := by
    refine ⟨0, zero_mem_cayley_domain, ?_⟩
    rw [mat_one, ZeroMemClass.coe_zero]
    simp

  have hfin : ∀ K, IsCompact K → K ⊆ W → β K ≠ ⊤ := by
    intro K hK hKW
    rw [hβdef, betaH_apply lam K hK.measurableSet]
    set C := cayInv P Q '' K
    have hC : IsCompact C := hK.image_of_continuousOn (continuousOn_cayInv.mono hKW)
    have hCD : C ⊆ D0 P Q := by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨X, hX, h⟩ := hKW hg
      rw [cayley_inverse_iff P Q g X h]
      exact hX
    rcases C.eq_empty_or_nonempty with hCe | hCn
    · have : cayF P Q ⁻¹' K ∩ D0 P Q = ∅ := Set.subset_eq_empty (preimage_subset_image K) hCe
      rw [this, Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_ne_top
    obtain ⟨X0, hX0C, hmax⟩ := hC.exists_isMaxOn hCn
      (fun X hX => (continuousAt_rhoH X (hCD hX)).continuousWithinAt)
    have hbound : ∫⁻ X in cayF P Q ⁻¹' K ∩ D0 P Q, rhoH P Q X ∂lam ≤
        ∫⁻ _ in C, rhoH P Q X0 ∂lam := by
      calc ∫⁻ X in cayF P Q ⁻¹' K ∩ D0 P Q, rhoH P Q X ∂lam
          ≤ ∫⁻ X in C, rhoH P Q X ∂lam := lintegral_mono_set (preimage_subset_image K)
        _ ≤ ∫⁻ _ in C, rhoH P Q X0 ∂lam := setLIntegral_mono measurable_const (fun X hX => hmax hX)
    refine ne_top_of_le_ne_top ?_ hbound
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.measure_lt_top.ne

  have hne : β W ≠ 0 := by
    rw [hβdef, betaH_apply lam W hWo.measurableSet]
    have e : cayF P Q ⁻¹' W ∩ D0 P Q = D0 P Q := by
      refine Set.inter_eq_right.2 fun X hX => ?_
      exact ⟨X, hX, cayF_spec X hX⟩
    rw [e]
    intro h0
    rw [lintegral_eq_zero_iff measurable_rhoH,
      Filter.EventuallyEq, ae_restrict_iff' isOpen_cell_domain.measurableSet] at h0
    have hD : lam (D0 P Q) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h0] with X hX hXD
      exact rhoH_pos X hXD (hX hXD)
    exact isOpen_cell_domain.measure_ne_zero lam ⟨0, zero_mem_cayley_domain⟩ hD
  obtain ⟨t, ht0, htT, W', hW'1, hW'W, hres⟩ :=
    hL (UpqT P Q) m hm β W hWo h1W (hH P Q lam hlam.1) hfin hne
  set W'' := interior W' with hW''def
  have hW''o : IsOpen W'' := isOpen_interior
  have h1W'' : (1 : UpqT P Q) ∈ W'' := mem_interior_iff_mem_nhds.2 hW'1
  have hW''W : W'' ⊆ W := interior_subset.trans hW'W
  have hres'' : β.restrict W'' = t • m.restrict W'' := by
    have e1 := congrArg (fun μ : Measure (UpqT P Q) => μ.restrict W'') hres
    simp only [Measure.restrict_restrict hW''o.measurableSet, Measure.restrict_smul] at e1
    rwa [Set.inter_eq_left.2 (interior_subset : W'' ⊆ W')] at e1
  set D : Set (lieU P Q) := D0 P Q ∩ cayF P Q ⁻¹' W'' with hDdef
  have hD0 : D ∈ 𝓝 (0 : lieU P Q) := by
    refine Filter.inter_mem (isOpen_cell_domain.mem_nhds zero_mem_cayley_domain) ?_
    apply (continuousOn_cayF.continuousAt (isOpen_cell_domain.mem_nhds zero_mem_cayley_domain)).preimage_mem_nhds
    rw [cayF_zero]
    exact hW''o.mem_nhds h1W''
  have hDm : MeasurableSet D := isOpen_cell_domain.measurableSet.inter (measurable_cayF hW''o.measurableSet)
  have hcayS : cayS D = W'' := by
    ext g
    constructor
    · rintro ⟨X, ⟨-, hXW⟩, h⟩
      rw [← cayF_eq_of g X h]
      exact hXW
    · intro hg
      obtain ⟨X, hX, h⟩ := hW''W hg
      have e := cayF_eq_of g X h
      exact ⟨X, ⟨hX, by rw [Set.mem_preimage, e]; exact hg⟩, h⟩
  have htinv : t⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 ht0
  set f : lieU P Q → ℝ≥0∞ := fun X => t⁻¹ * rhoH P Q X with hfdef
  have hfm : Measurable f := measurable_rhoH.const_mul _
  have hfc : ContinuousAt f 0 :=
    (ENNReal.continuous_const_mul htinv).continuousAt.comp (continuousAt_rhoH 0 zero_mem_cayley_domain)
  have hf0 : f 0 ≠ ⊤ := ENNReal.mul_ne_top htinv ENNReal.ofReal_ne_top
  have hmap : (m.restrict (cayS D)).map (cayInv P Q) = (lam.restrict D).withDensity f := by
    rw [hcayS]
    have hm'' : m.restrict W'' = t⁻¹ • β.restrict W'' := by
      rw [hres'', smul_smul, ENNReal.inv_mul_cancel ht0 htT, one_smul]
    have hβmap : (β.restrict W'').map (cayInv P Q) = (lam.restrict D).withDensity (rhoH P Q) := by
      rw [hβdef]
      unfold betaH
      rw [Measure.restrict_map measurable_cayF hW''o.measurableSet,
        Measure.map_map (cayley_inverse_measurable P Q) measurable_cayF,
        restrict_withDensity (measurable_cayF hW''o.measurableSet), Measure.restrict_restrict
          (measurable_cayF hW''o.measurableSet), Set.inter_comm, ← hDdef]
      have hae : (cayInv P Q ∘ cayF P Q) =ᵐ[(lam.restrict D).withDensity (rhoH P Q)] id := by
        refine (withDensity_absolutelyContinuous _ _).ae_le ?_
        filter_upwards [ae_restrict_mem hDm] with X hX
        exact cayInv_cayF X hX.1
      rw [Measure.map_congr hae, Measure.map_id]
    rw [hm'', Measure.map_smul, hβmap]
    have ef : f = t⁻¹ • rhoH P Q := by
      funext X
      simp [hfdef]
    rw [ef, withDensity_smul _ measurable_rhoH]
  have hexp := hE P Q m lam hlam.1 D hD0 hDm f hfm hfc hf0 hmap
  have hc : f 0 = c := tendsto_nhds_unique hexp hlim
  refine ⟨D, hD0, hDm, f, hfm, ?_, hmap⟩
  rw [← hc]
  exact hfc
end HcInf
