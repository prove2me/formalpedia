-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLAux.slice_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:22.876355+00:00
-- url     : https://prove2.me/submissions/74bf1a3f-7cd4-4eba-a9f3-7276f9cd6697

import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_66.hex_7b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenOfPoincareLelongHyperplane
import Definitions.hex_d5.hex_ab.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffHypInclAt
import Theorems.hex_68.hex_23.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiff_hypInclAt
import Theorems.hex_95.hex_0c.Thm_ReciprocityTheory_AnForm_M_PLAux_hyp_remove
import Theorems.hex_e6.hex_78.Thm_ReciprocityTheory_AnForm_M_PLAux_symm_hyp_mem
import Theorems.hex_33.hex_cc.Thm_ReciprocityTheory_AnForm_M_PLAux_sliceMap_analytic
import Theorems.hex_c7.hex_96.Thm_ReciprocityTheory_AnForm_M_PLAux_sliceMap_injOn
import Theorems.hex_d3.hex_be.Thm_ReciprocityTheory_AnForm_M_PLAux_extW_val
import Theorems.hex_46.hex_58.Thm_ReciprocityTheory_AnForm_A_integrableOn_image_iff_analytic
import Theorems.hex_36.hex_56.Thm_ReciprocityTheory_AnForm_A_integral_image_eq_integral_normSq_det_smul
import Theorems.hex_b9.hex_9e.Thm_ReciprocityTheory_AnForm_A_maDens_comp
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_88.hex_1e.Thm_ReciprocityTheory_AnForm_M_PLAux_maDens_congr_germ
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_05.hex_8d.Thm_ReciprocityTheory_AnForm_M_locDensBase
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt jacC maDens_comp integral_image_eq_integral_normSq_det_smul
  integrableOn_image_iff_analytic)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [T2Space X] [CompactSpace X] {A : FinHolAtlas (e + 1) X} {W : Set X} [CompactSpace W]
  {ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)} {i : Fin (e + 1)}
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution (B : FinHolAtlas e W) (hB : HoloMap B A Subtype.val) (Φ : Fin e → LocPot X)
    (hΦ : ∀ k, IsPotential A (Φ k)) (hψ : IsCompatChart A ψ)
    (hWψ : W ∩ ψ.source = {p ∈ ψ.source | ψ p i = 0}) (x : X) (hxW : x ∈ W) {V : Set X}
    (hV : IsOpen V) (hVψ : V ⊆ ψ.source) (hVΦ : ∀ k, V ⊆ (Φ k).U x) {v : X → ℝ}
    (hv : A.Smooth v) (hvV : tsupport v ⊆ V) (P : ChartPartition B) (j : Fin B.n) :
    Integrable ((hypInclAt i ⁻¹' ψ.target).indicator
      (sliceF W (P.χ j) v ψ i (sliceDens Φ x ψ i))) ∧
    ∫ y in (B.chart j).target, P.χ j ((B.chart j).symm y) * (v ∘ Subtype.val) ((B.chart j).symm y) *
      locDens B (fun k => (Φ k).pullback Subtype.val continuous_subtype_val) j y =
    ∫ z, (hypInclAt i ⁻¹' ψ.target).indicator (sliceF W (P.χ j) v ψ i (sliceDens Φ x ψ i)) z := by
  set Ψ : Fin e → LocPot W := fun k => (Φ k).pullback Subtype.val continuous_subtype_val
  set F := sliceF W (P.χ j) v ψ i (sliceDens Φ x ψ i)
  set c := B.chart j
  set S := c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' V)
  have hS : IsOpen S :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target (hV.preimage continuous_subtype_val)
  set τ := sliceMap ψ i c
  have hτ : AnalyticOnNhd ℂ τ S := sliceMap_analytic B hB hψ j hVψ
  have hinj : Set.InjOn τ S := sliceMap_injOn B hWψ j hVψ
  have hΨ : ∀ k, IsPotential B (Ψ k) := fun k => isPotentialPullback A B Subtype.val hB (Φ k) (hΦ k)
  set I := fun y => P.χ j (c.symm y) * (v ∘ Subtype.val) (c.symm y) * locDens B Ψ j y
  have hpt : ∀ y ∈ S, I y = Complex.normSq (jacC τ y).det • F (τ y) := by
    intro y hy
    have hq := hyp_remove hWψ (c.symm y).2 (hVψ hy.2)
    have hsym : ψ.symm (hypInclAt i (τ y)) = ((c.symm y : W) : X) := by
      show ψ.symm (hypInclAt i (Fin.removeNth i (ψ ((c.symm y : W) : X)))) = _
      rw [hq, ψ.left_inv (hVψ hy.2)]
    have hdens : locDens B Ψ j y =
        maDens (sliceDens Φ x ψ i) (τ y) * Complex.normSq (jacC τ y).det := by
      rw [locDensBase B Ψ hΨ j y hy.1 (fun _ => ⟨x, hxW⟩) (fun k => hVΦ k hy.2)]
      rw [← maDens_comp (sliceDens Φ x ψ i) τ y (hτ y hy) ?_]
      · apply maDens_congr_germ
        intro k
        filter_upwards [hS.mem_nhds hy] with y' hy'
        have h1 := hyp_remove hWψ (c.symm y').2 (hVψ hy'.2)
        show (Φ k).φ x ((c.symm y' : W) : X) =
          (Φ k).φ x (ψ.symm (hypInclAt i (Fin.removeNth i (ψ ((c.symm y' : W) : X)))))
        rw [h1, ψ.left_inv (hVψ hy'.2)]
      · intro k
        have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (Φ k).U x) :=
          ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target ((Φ k).isOpen_U x)
        have hc := contDiffOn_compat hψ ((Φ k).isOpen_U x) ((hΦ k).1 x)
        have hmem : hypInclAt i (τ y) ∈ ψ.target ∩ ψ.symm ⁻¹' (Φ k).U x := by
          refine ⟨?_, ?_⟩
          · show hypInclAt i (Fin.removeNth i (ψ ((c.symm y : W) : X))) ∈ ψ.target
            rw [hq]; exact ψ.map_source (hVψ hy.2)
          · show ψ.symm (hypInclAt i (τ y)) ∈ (Φ k).U x
            rw [hsym]; exact hVΦ k hy.2
        have h2 : ContDiffAt ℝ 2 ((Φ k).φ x ∘ ψ.symm) (hypInclAt i (τ y)) :=
          (hc.contDiffAt (hO.mem_nhds hmem)).of_le (WithTop.coe_le_coe.2 le_top)
        exact h2.comp (τ y) ((contDiff_hypInclAt i).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    simp only [I, F, sliceF, Function.comp_apply, hsym, extW_val, hdens, smul_eq_mul]
    ring
  have hT := c.open_target.measurableSet
  have hSm := hS.measurableSet
  have hzero : ∀ y ∈ c.target \ S, I y = 0 := by
    rintro y ⟨hy, hyS⟩
    have hnV : ((c.symm y : W) : X) ∉ V := fun h => hyS ⟨hy, h⟩
    have hv0 : v ((c.symm y : W) : X) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnV (hvV h))
    simp [I, hv0]
  have himg : MeasurableSet (τ '' S) := hSm.image_of_continuousOn_injOn hτ.continuousOn hinj
  have hind : (hypInclAt i ⁻¹' ψ.target).indicator F = (τ '' S).indicator F := by
    funext z
    by_cases hz : z ∈ τ '' S
    · obtain ⟨y, hy, rfl⟩ := hz
      have ht : τ y ∈ hypInclAt i ⁻¹' ψ.target := by
        show hypInclAt i (Fin.removeNth i (ψ ((c.symm y : W) : X))) ∈ ψ.target
        rw [hyp_remove hWψ (c.symm y).2 (hVψ hy.2)]; exact ψ.map_source (hVψ hy.2)
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_image_of_mem τ hy)]
    · rw [Set.indicator_of_notMem hz]
      by_cases ht : hypInclAt i z ∈ ψ.target
      · rw [Set.indicator_of_mem (show z ∈ hypInclAt i ⁻¹' ψ.target from ht)]
        obtain ⟨hpW, _, hrem⟩ := symm_hyp_mem hWψ ht
        by_contra hne
        have h1 : extW W (P.χ j) (ψ.symm (hypInclAt i z)) ≠ 0 := by
          intro h; apply hne; simp [F, sliceF, h]
        have h2 : v (ψ.symm (hypInclAt i z)) ≠ 0 := by
          intro h; apply hne; simp [F, sliceF, h]
        have hχ : P.χ j ⟨_, hpW⟩ ≠ 0 := by simpa [extW, hpW] using h1
        have hsrc : (⟨_, hpW⟩ : W) ∈ c.source := P.tsupport_subset j (subset_tsupport _ hχ)
        have hpV : ψ.symm (hypInclAt i z) ∈ V := hvV (subset_tsupport _ h2)
        apply hz
        refine ⟨c ⟨_, hpW⟩, ⟨c.map_source hsrc, ?_⟩, ?_⟩
        · show ((c.symm (c ⟨_, hpW⟩) : W) : X) ∈ V
          rw [c.left_inv hsrc]; exact hpV
        · show Fin.removeNth i (ψ ((c.symm (c ⟨_, hpW⟩) : W) : X)) = z
          rw [c.left_inv hsrc]; exact hrem
      · rw [Set.indicator_of_notMem (show z ∉ hypInclAt i ⁻¹' ψ.target from ht)]
  have hIT : IntegrableOn I c.target := by
    have hcont : Continuous (fun q : W => P.χ j q * v q) :=
      (smooth_continuous (P.smooth j)).mul ((smooth_continuous hv).comp continuous_subtype_val)
    have hmi := mIntegrableCont B Ψ hΨ _ hcont
    have hKc : IsCompact (c '' tsupport (P.χ j)) :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn (c.continuousOn.mono (P.tsupport_subset j))
    have hKs : c '' tsupport (P.χ j) ⊆ c.target := by
      rintro _ ⟨q, hq, rfl⟩; exact c.map_source (P.tsupport_subset j hq)
    refine IntegrableOn.of_forall_sdiff_eq_zero (hmi j _ hKs hKc) hT ?_
    rintro y ⟨hy, hyK⟩
    have : c.symm y ∉ tsupport (P.χ j) := fun h => hyK ⟨c.symm y, h, c.right_inv hy⟩
    show P.χ j (c.symm y) * v ((c.symm y : W) : X) * locDens B Ψ j y = 0
    rw [image_eq_zero_of_notMem_tsupport this]
    ring
  have hIS : IntegrableOn (fun y => Complex.normSq (jacC τ y).det • F (τ y)) S :=
    (hIT.mono_set Set.inter_subset_left).congr_fun hpt hSm
  have hFimg : IntegrableOn F (τ '' S) :=
    (integrableOn_image_iff_analytic τ S hS hτ hinj F).2 hIS
  refine ⟨?_, ?_⟩
  · rw [hind]; exact (integrable_indicator_iff himg).2 hFimg
  · calc ∫ y in c.target, I y = ∫ y in S, I y :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT Set.inter_subset_left hzero
      _ = ∫ y in S, Complex.normSq (jacC τ y).det • F (τ y) := setIntegral_congr_fun hSm hpt
      _ = ∫ z in τ '' S, F z := (integral_image_eq_integral_normSq_det_smul τ S hS hτ hinj F).symm
      _ = _ := by rw [hind, integral_indicator himg]
end ReciprocityTheory.AnForm.M.PLAux
