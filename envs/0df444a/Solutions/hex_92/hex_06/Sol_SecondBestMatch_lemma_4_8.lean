-- Prove2me | solution 1 for SecondBestMatch.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:20.708388+00:00
-- url     : https://prove2.me/submissions/ad5cff55-f142-4d2e-a1b4-2a0e17744371

import Mathlib
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_01.hex_5d.Def_SecondBestMatch_contractRegion
import Definitions.hex_ef.hex_b5.Def_SecondBestMatch_betaExpect
import Definitions.hex_64.hex_1e.Def_SecondBestMatch_LibFB
import Definitions.hex_e0.hex_75.Def_SecondBestMatch_IsCardTieOrder
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Theorems.hex_79.hex_81.Thm_SecondBestMatch_edgeRankRegion_downSet
import Theorems.hex_a8.hex_5c.Thm_SecondBestMatch_qAlpha_marginal
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable

open MeasureTheory Set MatchingGFT.TightE

set_option linter.unusedSectionVars false

namespace SecondBestMatch.L48Aux

/-- Down-closedness in the open positive quadrant. -/
def PosDown (E : Set (ℝ × ℝ)) : Prop :=
  ∀ ρ σ ρ' σ', (ρ, σ) ∈ E → 0 < ρ' → ρ' ≤ ρ → 0 < σ' → σ' ≤ σ → (ρ', σ') ∈ E

theorem contract_eq (α z : ℝ) (D : Set (ℝ × ℝ)) (hθ : 0 < z ^ (α / (1 + α)))
    (hη : 0 < (1 - z) ^ (α / (1 + α))) :
    contractRegion α z D =
      (fun q : ℝ × ℝ => (q.1 / z ^ (α / (1 + α)), q.2 / (1 - z) ^ (α / (1 + α)))) ⁻¹' D := by
  ext q
  simp only [contractRegion, mem_image, mem_preimage]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 : z ^ (α / (1 + α)) * p.1 / z ^ (α / (1 + α)) = p.1 := by field_simp
    have h2 : (1 - z) ^ (α / (1 + α)) * p.2 / (1 - z) ^ (α / (1 + α)) = p.2 := by field_simp
    simpa [h1, h2] using hp
  · intro h
    refine ⟨_, h, ?_⟩
    ext <;> simp <;> field_simp

theorem contract_posDown (α z : ℝ) (D : Set (ℝ × ℝ)) (hD : IsRankDownSet D)
    (hθ : 0 < z ^ (α / (1 + α))) (hη : 0 < (1 - z) ^ (α / (1 + α))) :
    PosDown (contractRegion α z D) ∧ MeasurableSet (contractRegion α z D) := by
  rw [contract_eq α z D hθ hη]
  refine ⟨?_, ?_⟩
  · intro ρ σ ρ' σ' h h1 h2 h3 h4
    simp only [mem_preimage] at h ⊢
    exact hD.down _ _ _ _ h (div_pos h1 hθ) (div_le_div_of_nonneg_right h2 hθ.le)
      (div_pos h3 hη) (div_le_div_of_nonneg_right h4 hη.le)
  · exact hD.measurable.preimage (by fun_prop)

theorem box_ne_top (a b c d : ℝ) : volume (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne

/-- Averaged mass of a down-set over a rank rectangle further left is larger (buyer coordinate). -/
theorem rect_le_fst (E : Set (ℝ × ℝ)) (hE : PosDown E) (hEm : MeasurableSet E)
    (a1 b1 a2 b2 c d : ℝ) (ha2 : 0 ≤ a2) (h22 : a2 ≤ b2) (h21 : b2 ≤ a1) (h11 : a1 ≤ b1)
    (hc : 0 ≤ c) :
    (volume (E ∩ Ioc a1 b1 ×ˢ Ioc c d)).toReal * (b2 - a2) ≤
      (volume (E ∩ Ioc a2 b2 ×ˢ Ioc c d)).toReal * (b1 - a1) := by
  rcases eq_or_lt_of_le h22 with h | h
  · rw [h, sub_self, mul_zero]; positivity
  set g : ℝ → ENNReal := fun ρ => volume (Prod.mk ρ ⁻¹' E ∩ Ioc c d) with hg
  have hanti : ∀ ρ ρ', 0 < ρ' → ρ' ≤ ρ → g ρ ≤ g ρ' := by
    intro ρ ρ' h0 hle
    apply measure_mono
    rintro σ ⟨hσ, hσJ⟩
    exact ⟨hE _ _ _ _ hσ h0 hle (lt_of_le_of_lt hc hσJ.1) le_rfl, hσJ⟩
  have hvol : ∀ a b, volume (E ∩ Ioc a b ×ˢ Ioc c d) = ∫⁻ ρ in Ioc a b, g ρ := by
    intro a b
    rw [Measure.volume_eq_prod, Measure.prod_apply (hEm.inter (measurableSet_Ioc.prod measurableSet_Ioc)),
      ← lintegral_indicator measurableSet_Ioc]
    congr 1; funext ρ
    by_cases hρ : ρ ∈ Ioc a b
    · rw [indicator_of_mem hρ]; congr 1; ext σ; simp [hρ]
    · rw [indicator_of_notMem hρ]
      have : Prod.mk ρ ⁻¹' (E ∩ Ioc a b ×ˢ Ioc c d) = ∅ := by ext σ; simp [hρ]
      rw [this, measure_empty]
  have hb2 : 0 < b2 := lt_of_le_of_lt ha2 h
  have hgfin : g b2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  have h1 : volume (E ∩ Ioc a1 b1 ×ˢ Ioc c d) ≤ g b2 * ENNReal.ofReal (b1 - a1) := by
    rw [hvol, ← Real.volume_Ioc, ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro ρ hρ
    exact hanti ρ b2 hb2 (h21.trans hρ.1.le)
  have h2 : g b2 * ENNReal.ofReal (b2 - a2) ≤ volume (E ∩ Ioc a2 b2 ×ˢ Ioc c d) := by
    rw [hvol, ← Real.volume_Ioc, ← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro ρ hρ
    exact hanti b2 ρ (lt_of_le_of_lt ha2 hρ.1) hρ.2
  have hfin2 : volume (E ∩ Ioc a2 b2 ×ˢ Ioc c d) ≠ ⊤ :=
    ne_top_of_le_ne_top (box_ne_top _ _ _ _) (measure_mono inter_subset_right)
  have hfin1 : volume (E ∩ Ioc a1 b1 ×ˢ Ioc c d) ≠ ⊤ :=
    ne_top_of_le_ne_top (box_ne_top _ _ _ _) (measure_mono inter_subset_right)
  have key : volume (E ∩ Ioc a1 b1 ×ˢ Ioc c d) * ENNReal.ofReal (b2 - a2) ≤
      volume (E ∩ Ioc a2 b2 ×ˢ Ioc c d) * ENNReal.ofReal (b1 - a1) := by
    calc _ ≤ g b2 * ENNReal.ofReal (b1 - a1) * ENNReal.ofReal (b2 - a2) := by gcongr
      _ = g b2 * ENNReal.ofReal (b2 - a2) * ENNReal.ofReal (b1 - a1) := by ring
      _ ≤ _ := by gcongr
  have := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hfin1 ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top hfin2 ENNReal.ofReal_ne_top)).2 key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)] at this

theorem vol_swap (X : Set (ℝ × ℝ)) (hX : MeasurableSet X) :
    volume (Prod.swap ⁻¹' X) = volume X := by
  rw [← Measure.map_apply measurable_swap hX, Measure.volume_eq_prod, Measure.prod_swap]

theorem rect_le_snd (E : Set (ℝ × ℝ)) (hE : PosDown E) (hEm : MeasurableSet E)
    (a b c1 d1 c2 d2 : ℝ) (hc2 : 0 ≤ c2) (h22 : c2 ≤ d2) (h21 : d2 ≤ c1) (h11 : c1 ≤ d1)
    (ha : 0 ≤ a) :
    (volume (E ∩ Ioc a b ×ˢ Ioc c1 d1)).toReal * (d2 - c2) ≤
      (volume (E ∩ Ioc a b ×ˢ Ioc c2 d2)).toReal * (d1 - c1) := by
  have hE' : PosDown (Prod.swap ⁻¹' E) := by
    intro ρ σ ρ' σ' h h1 h2 h3 h4
    exact hE σ ρ σ' ρ' h h3 h4 h1 h2
  have hEm' : MeasurableSet (Prod.swap ⁻¹' E) := hEm.preimage measurable_swap
  have key := rect_le_fst _ hE' hEm' c1 d1 c2 d2 a b hc2 h22 h21 h11 ha
  have hs : ∀ c d, Prod.swap ⁻¹' E ∩ Ioc c d ×ˢ Ioc a b = Prod.swap ⁻¹' (E ∩ Ioc a b ×ˢ Ioc c d) := by
    intro c d; ext x; simp [and_comm, and_assoc, and_left_comm]
  rw [hs, hs, vol_swap _ (hEm.inter (measurableSet_Ioc.prod measurableSet_Ioc)),
    vol_swap _ (hEm.inter (measurableSet_Ioc.prod measurableSet_Ioc))] at key
  exact key

/-- The Beta density. -/
noncomputable def dens (a z : ℝ) : ℝ := z ^ (a - 1) * (1 - z) ^ (a - 1) / betaFn a a

theorem dens_nonneg (a z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ dens a z := by
  unfold dens
  have hB : 0 ≤ betaFn a a := by
    unfold betaFn
    exact intervalIntegral.integral_nonneg zero_le_one fun u hu =>
      mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hz.1 _)
    (Real.rpow_nonneg (by linarith [hz.2]) _)) hB

theorem betaExpect_eq (a : ℝ) (h : ℝ → ℝ) :
    betaExpect a a h = ∫ z in (0 : ℝ)..1, h z * dens a z := rfl

theorem betaExpect_mono (a : ℝ) (h1 h2 : ℝ → ℝ)
    (hi1 : IntervalIntegrable (fun z => h1 z * dens a z) volume 0 1)
    (hi2 : IntervalIntegrable (fun z => h2 z * dens a z) volume 0 1)
    (hle : ∀ z ∈ Ioo (0 : ℝ) 1, h1 z ≤ h2 z) : betaExpect a a h1 ≤ betaExpect a a h2 := by
  rw [betaExpect_eq, betaExpect_eq]
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one hi1 hi2
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact mul_le_mul_of_nonneg_right (hle z hz) (dens_nonneg a z (Ioo_subset_Icc_self hz))

theorem h_intervalIntegrable (α : ℝ) (D : Set (ℝ × ℝ)) (hD : MeasurableSet D)
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R) (hRf : volume R ≠ ⊤) (κ a : ℝ) :
    IntervalIntegrable (fun z => (volume (contractRegion α z D ∩ R)).toReal / κ * dens a z)
      volume 0 1 := by
  by_cases hk : IntervalIntegrable (fun z : ℝ => z ^ (a - 1) * (1 - z) ^ (a - 1)) volume 0 1
  swap
  · have hB : betaFn a a = 0 := intervalIntegral.integral_undef hk
    have : (fun z => (volume (contractRegion α z D ∩ R)).toReal / κ * dens a z) = fun _ => 0 := by
      funext z; simp [dens, hB]
    rw [this]; exact intervalIntegrable_const
  have hd : IntervalIntegrable (dens a) volume 0 1 := hk.div_const _
  rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at hd ⊢
  set p := α / (1 + α)
  set S : Set (ℝ × (ℝ × ℝ)) :=
    {x | (x.2.1 / x.1 ^ p, x.2.2 / (1 - x.1) ^ p) ∈ D ∧ x.2 ∈ R} with hS
  have hSm : MeasurableSet S := by
    refine (hD.preimage ?_).inter (hR.preimage measurable_snd)
    fun_prop
  have hmeas : Measurable fun z => (volume (Prod.mk z ⁻¹' S)).toReal / κ :=
    ((measurable_measure_prodMk_left hSm).ennreal_toReal).div_const _
  refine Integrable.bdd_mul (c := (volume R).toReal / |κ|) hd ?_ ?_
  · refine hmeas.aestronglyMeasurable.congr ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hθ : 0 < z ^ p := Real.rpow_pos_of_pos hz.1 _
    have hη : 0 < (1 - z) ^ p := Real.rpow_pos_of_pos (by linarith [hz.2]) _
    have : Prod.mk z ⁻¹' S = contractRegion α z D ∩ R := by
      rw [contract_eq α z D hθ hη]; ext q; simp only [hS, mem_preimage, mem_setOf_eq, mem_inter_iff]; exact and_comm.trans (and_congr_right fun _ => Iff.rfl) |>.trans and_comm
    simp only [this]
  · filter_upwards with z
    rw [norm_div, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hRf (measure_mono inter_subset_right))
      (abs_nonneg κ)

theorem real_Ici_sub (F : Measure ℝ) [IsFiniteMeasure F] (v : ℝ) :
    F.real (Ici v) - F.real (Ioi v) = F.real {v} := by
  rw [← Ioi_insert, insert_eq, measureReal_union (s₁ := {v}) (s₂ := Ioi v) (by simp) measurableSet_Ioi]
  ring

theorem real_Iic_sub (F : Measure ℝ) [IsFiniteMeasure F] (v : ℝ) :
    F.real (Iic v) - F.real (Iio v) = F.real {v} := by
  rw [← Iio_insert, insert_eq, measureReal_union (s₁ := {v}) (s₂ := Iio v) (by simp) measurableSet_Iio]
  ring

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem eRR_updateBuyer (m : Market B S) (rank : Finset (B × S) → ℕ) (e : B × S)
    (t : Profile B S) (x : ℝ) :
    edgeRankRegion m rank e (updateBuyer t e.1 x) = edgeRankRegion m rank e t := by
  unfold edgeRankRegion
  simp [updateBuyer, updateSeller]

theorem eRR_updateSeller (m : Market B S) (rank : Finset (B × S) → ℕ) (e : B × S)
    (t : Profile B S) (x : ℝ) :
    edgeRankRegion m rank e (updateSeller t e.2 x) = edgeRankRegion m rank e t := by
  unfold edgeRankRegion
  simp [updateBuyer, updateSeller]

theorem atom_real_pos (F : Measure ℝ) [IsFiniteMeasure F] {v : ℝ} (hv : v ∈ atoms F) :
    0 < F.real {v} :=
  ENNReal.toReal_pos (ne_of_gt hv) (measure_ne_top _ _)

theorem retain_buyer_le (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (α : ℝ) (t : Profile B S) (e : B × S) (v v' : ℝ)
    (hvv : v < v') (hv' : v' ∈ atoms (m.buyerLaw e.1))
    (he : e ∈ firstBest m rank (updateBuyer t e.1 v)) :
    retainProb m rank α e (updateBuyer t e.1 v) ≤ retainProb m rank α e (updateBuyer t e.1 v') := by
  have hfb : firstBest m rank (updateBuyer t e.1 v') = firstBest m rank (updateBuyer t e.1 v) := by
    have := Comb.firstBest_buyer_mono m rank hm.1 hrank (updateBuyer t e.1 v) e.1 v' ⟨e, he, rfl⟩
      (by simp [updateBuyer]; exact hvv.le)
    rwa [WBB.AuxW.updateBuyer_idem] at this
  have he' : e ∈ firstBest m rank (updateBuyer t e.1 v') := hfb ▸ he
  have : IsProbabilityMeasure (m.buyerLaw e.1) := (hm.1.buyerLaw_valid e.1).1
  have : IsProbabilityMeasure (m.sellerLaw e.2) := (hm.1.sellerLaw_valid e.2).1
  have hD := edgeRankRegion_downSet m hm rank hrank e t
  unfold retainProb
  rw [if_pos he, if_pos he', eRR_updateBuyer, eRR_updateBuyer]
  have h1 : (updateBuyer t e.1 v).1 e.1 = v := by simp [updateBuyer]
  have h1' : (updateBuyer t e.1 v').1 e.1 = v' := by simp [updateBuyer]
  have h2 : (updateBuyer t e.1 v).2 = t.2 := rfl
  have h2' : (updateBuyer t e.1 v').2 = t.2 := rfl
  rw [h1, h1', h2, h2']
  set D := edgeRankRegion m rank e t
  set F := m.buyerLaw e.1
  set G := m.sellerLaw e.2
  set c := t.2 e.2
  set a := 1 / (1 + α)
  apply betaExpect_mono
  · exact h_intervalIntegrable α D hD.measurable _ (measurableSet_Ioc.prod measurableSet_Ioc)
      (box_ne_top _ _ _ _) _ a
  · exact h_intervalIntegrable α D hD.measurable _ (measurableSet_Ioc.prod measurableSet_Ioc)
      (box_ne_top _ _ _ _) _ a
  intro z hz
  have hθ : 0 < z ^ (α / (1 + α)) := Real.rpow_pos_of_pos hz.1 _
  have hη : 0 < (1 - z) ^ (α / (1 + α)) := Real.rpow_pos_of_pos (by linarith [hz.2]) _
  obtain ⟨hE, hEm⟩ := contract_posDown α z D hD hθ hη
  set E := contractRegion α z D
  have hvol0 : ∀ X : Set (ℝ × ℝ), 0 ≤ (volume (E ∩ X)).toReal := fun X => ENNReal.toReal_nonneg
  by_cases hg : G.real {c} = 0
  · simp [hg]
  by_cases hf : F.real {v} = 0
  · rw [hf, zero_mul, div_zero]
    exact div_nonneg (hvol0 _) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hgp : 0 < G.real {c} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hg)
  have hfp : 0 < F.real {v} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hf)
  have hf'p : 0 < F.real {v'} := atom_real_pos F hv'
  have key := rect_le_fst E hE hEm (F.real (Ioi v)) (F.real (Ici v)) (F.real (Ioi v'))
    (F.real (Ici v')) (G.real (Iio c)) (G.real (Iic c)) measureReal_nonneg
    (measureReal_mono Ioi_subset_Ici_self) (measureReal_mono (Ici_subset_Ioi.2 hvv))
    (measureReal_mono Ioi_subset_Ici_self) measureReal_nonneg
  rw [real_Ici_sub, real_Ici_sub] at key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = ((volume (E ∩ Ioc (F.real (Ioi v)) (F.real (Ici v)) ×ˢ Ioc (G.real (Iio c)) (G.real (Iic c)))).toReal * F.real {v'}) * G.real {c} := by ring
    _ ≤ ((volume (E ∩ Ioc (F.real (Ioi v')) (F.real (Ici v')) ×ˢ Ioc (G.real (Iio c)) (G.real (Iic c)))).toReal * F.real {v}) * G.real {c} := by gcongr
    _ = _ := by ring

theorem retain_seller_le (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (α : ℝ) (t : Profile B S) (e : B × S) (c c' : ℝ)
    (hcc : c < c') (hc : c ∈ atoms (m.sellerLaw e.2))
    (he : e ∈ firstBest m rank (updateSeller t e.2 c')) :
    retainProb m rank α e (updateSeller t e.2 c') ≤ retainProb m rank α e (updateSeller t e.2 c) := by
  have hfb : firstBest m rank (updateSeller t e.2 c) = firstBest m rank (updateSeller t e.2 c') := by
    have := Comb.firstBest_seller_mono m rank hm.1 hrank (updateSeller t e.2 c') e.2 c ⟨e, he, rfl⟩
      (by simp [updateSeller]; exact hcc.le)
    rwa [WBB.AuxW.updateSeller_idem] at this
  have he' : e ∈ firstBest m rank (updateSeller t e.2 c) := hfb ▸ he
  have : IsProbabilityMeasure (m.buyerLaw e.1) := (hm.1.buyerLaw_valid e.1).1
  have : IsProbabilityMeasure (m.sellerLaw e.2) := (hm.1.sellerLaw_valid e.2).1
  have hD := edgeRankRegion_downSet m hm rank hrank e t
  unfold retainProb
  rw [if_pos he, if_pos he', eRR_updateSeller, eRR_updateSeller]
  have h1 : (updateSeller t e.2 c).2 e.2 = c := by simp [updateSeller]
  have h1' : (updateSeller t e.2 c').2 e.2 = c' := by simp [updateSeller]
  have h2 : (updateSeller t e.2 c).1 = t.1 := rfl
  have h2' : (updateSeller t e.2 c').1 = t.1 := rfl
  rw [h1, h1', h2, h2']
  set D := edgeRankRegion m rank e t
  set F := m.buyerLaw e.1
  set G := m.sellerLaw e.2
  set v := t.1 e.1
  set a := 1 / (1 + α)
  apply betaExpect_mono
  · exact h_intervalIntegrable α D hD.measurable _ (measurableSet_Ioc.prod measurableSet_Ioc)
      (box_ne_top _ _ _ _) _ a
  · exact h_intervalIntegrable α D hD.measurable _ (measurableSet_Ioc.prod measurableSet_Ioc)
      (box_ne_top _ _ _ _) _ a
  intro z hz
  have hθ : 0 < z ^ (α / (1 + α)) := Real.rpow_pos_of_pos hz.1 _
  have hη : 0 < (1 - z) ^ (α / (1 + α)) := Real.rpow_pos_of_pos (by linarith [hz.2]) _
  obtain ⟨hE, hEm⟩ := contract_posDown α z D hD hθ hη
  set E := contractRegion α z D
  have hvol0 : ∀ X : Set (ℝ × ℝ), 0 ≤ (volume (E ∩ X)).toReal := fun X => ENNReal.toReal_nonneg
  by_cases hf : F.real {v} = 0
  · simp [hf]
  by_cases hg : G.real {c'} = 0
  · rw [hg, mul_zero, div_zero]
    exact div_nonneg (hvol0 _) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hgp : 0 < G.real {c'} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hg)
  have hfp : 0 < F.real {v} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hf)
  have hg'p : 0 < G.real {c} := atom_real_pos G hc
  have key := rect_le_snd E hE hEm (F.real (Ioi v)) (F.real (Ici v)) (G.real (Iio c'))
    (G.real (Iic c')) (G.real (Iio c)) (G.real (Iic c)) measureReal_nonneg
    (measureReal_mono Iio_subset_Iic_self) (measureReal_mono (Iic_subset_Iio.2 hcc))
    (measureReal_mono Iio_subset_Iic_self) measureReal_nonneg
  rw [real_Iic_sub, real_Iic_sub] at key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = ((volume (E ∩ Ioc (F.real (Ioi v)) (F.real (Ici v)) ×ˢ Ioc (G.real (Iio c')) (G.real (Iic c')))).toReal * G.real {c}) * F.real {v} := by ring
    _ ≤ ((volume (E ∩ Ioc (F.real (Ioi v)) (F.real (Ici v)) ×ˢ Ioc (G.real (Iio c)) (G.real (Iic c)))).toReal * G.real {c'}) * F.real {v} := by gcongr
    _ = _ := by ring

end SecondBestMatch.L48Aux

open SecondBestMatch SecondBestMatch.L48Aux in
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (rank : Finset (B × S) → ℕ) (hrank : IsCardTieOrder m rank) (α : ℝ) (hα : 0 < α) :
    InPolytope m (qAlpha m rank α) := by
  have hQ := fun t => qAlpha_marginal m hm rank hrank.1 α hα.le t
  have hint := (finiteSupport_ae_integrable m hm hfs).2
  have hzero : ∀ e t, e ∉ firstBest m rank t → retainProb m rank α e t = 0 := by
    intro e t h; unfold retainProb; rw [if_neg h]
  refine ⟨fun t _ M => (hQ t).2.1 M, fun t _ M hM => (hQ t).2.2.1 M hM,
    fun t _ => (hQ t).2.2.2.1, ?_, ?_⟩
  · intro i v hv v' hv' hle
    unfold interimBuyerService
    apply integral_mono (hint _) (hint _)
    intro t
    simp only [buyerService]
    apply Finset.sum_le_sum
    intro e he
    rw [Finset.mem_filter] at he
    rw [(hQ _).2.2.2.2 e, (hQ _).2.2.2.2 e]
    obtain ⟨-, rfl⟩ := he
    rcases eq_or_lt_of_le hle with h | h
    · rw [h]
    by_cases hfb : e ∈ firstBest m rank (updateBuyer t e.1 v)
    · exact retain_buyer_le m hm rank hrank.1 α t e v v' h hv' hfb
    · rw [hzero e _ hfb]; exact ((hQ _).1 e).1
  · intro j c hc c' hc' hle
    unfold interimSellerService
    apply integral_mono (hint _) (hint _)
    intro t
    simp only [sellerService]
    apply Finset.sum_le_sum
    intro e he
    rw [Finset.mem_filter] at he
    rw [(hQ _).2.2.2.2 e, (hQ _).2.2.2.2 e]
    obtain ⟨-, rfl⟩ := he
    rcases eq_or_lt_of_le hle with h | h
    · rw [h]
    by_cases hfb : e ∈ firstBest m rank (updateSeller t e.2 c')
    · exact retain_seller_le m hm rank hrank.1 α t e c c' h hc hfb
    · rw [hzero e _ hfb]; exact ((hQ _).1 e).1
