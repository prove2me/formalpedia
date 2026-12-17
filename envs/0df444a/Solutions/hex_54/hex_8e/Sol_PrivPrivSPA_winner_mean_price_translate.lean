-- Prove2me | solution 1 for PrivPrivSPA.winner_mean_price_translate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:36:23.132366+00:00
-- url     : https://prove2.me/submissions/6df64e53-6df0-4e09-bffe-ecf73fee9776

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ}
private lemma sbar_meas (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma phi_transport {a b a' b' : ℝ} (i j : Fin N)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) (hT : MeasurePreserving T)
    (hpre : T ⁻¹' sbar a' b' j = sbar a b i) :
    (phiWin a b i).map T = phiWin a' b' j := by
  unfold phiWin
  rw [Measure.map_smul,← hpre,← Measure.restrict_map hT.measurable (sbar_meas _ _ _),
    hT.map_eq,hT.measure_preimage (sbar_meas _ _ _).nullMeasurableSet]

private lemma phi_perm (a b : ℝ) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    (phiWin a b (e i)).map (fun s => s ∘ e) = phiWin a b i := by
  have hmap : MeasurePreserving (fun s : Fin N → ℝ => s ∘ e) := by
    have H := measurePreserving_piCongrLeft (α := fun _ : Fin N => ℝ) (fun _ => (volume : Measure ℝ)) e.symm
    convert H using 1
    · funext s k
      simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) e.symm s (e k)).symm
    · rfl
    · rfl
  apply phi_transport _ _ _ hmap
  ext s
  change ((∀ k, s (e k) ∈ Set.Ioo a b) ∧ s (e i) = maxv (s ∘ e)) ↔ _
  rw [show maxv (s ∘ e) = maxv s from e.iSup_comp]
  exact and_congr_left fun _ => (e.surjective.forall (p := fun k => s k ∈ Set.Ioo a b)).symm

private lemma sec_perm (e : Equiv.Perm (Fin N)) (s : Fin N → ℝ) :
    secmax (s ∘ e) = secmax s := by
  unfold secmax
  calc
    _ = ⨅ k, ⨆ j : {j : Fin N // j ≠ e k}, s j := by
      congr 1
      funext k
      let E : {j : Fin N // j ≠ k} ≃ {j : Fin N // j ≠ e k} :=
        ⟨fun j => ⟨e j,e.injective.ne j.2⟩,fun j => ⟨e.symm j,fun h => j.2 (e.symm_apply_eq.mp h)⟩,
        fun j => by ext; simp,fun j => by ext; simp⟩
      exact E.iSup_comp (g := fun j : {j : Fin N // j ≠ e k} => s j)
    _ = _ := e.iInf_comp (g := fun k : Fin N => ⨆ j : {j : Fin N // j ≠ k}, s j)

private lemma sec_shift (hN : 2 ≤ N) (a : ℝ) (s : Fin N → ℝ) :
    secmax (fun i => a + s i) = a + secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have rem (k : Fin N) : (⨆ j : {j : Fin N // j ≠ k}, a + s j) = a + ⨆ j : {j : Fin N // j ≠ k}, s j := by
    obtain ⟨j,hj⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨j,hj⟩⟩
    exact ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ k} => s j))).symm
  simp only [secmax,rem]
  exact ((OrderIso.addLeft a).map_ciInf (Finite.bddBelow_range _)).symm

private lemma phi_translate (i : Fin N) (L a : ℝ) :
    (phiWin 0 L i).map (fun s j => a + s j) = phiWin a (a+L) i := by
  let : Nonempty (Fin N) := ⟨i⟩
  apply phi_transport _ _ _ (measurePreserving_add_left volume (fun _ => a))
  ext s
  have hm : maxv (fun j => a + s j) = a + maxv s :=
    ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range s)).symm
  change ((∀ j, a + s j ∈ Set.Ioo a (a+L)) ∧ a + s i = maxv (fun j => a + s j)) ↔ _
  rw [hm]
  simp [sbar,Set.mem_Ioo]

private lemma phi_prob {a b : ℝ} (hab : a < b) (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := by
  let : Nonempty (Fin N) := ⟨i⟩
  let t := (a+b)/2
  let B (j : Fin N) := if j = i then Set.Ioo t b else Set.Ioo a t
  have hpos : 0 < volume (Set.univ.pi B) := by
    rw [volume_pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply ne_of_gt
    dsimp only [B]
    split <;> rw [Real.volume_Ioo,ENNReal.ofReal_pos] <;> dsimp [t] <;> linarith
  have hsub : Set.univ.pi B ⊆ sbar a b i := by
    intro s hs
    have hi : s i ∈ Set.Ioo t b := by simpa [B] using hs i (Set.mem_univ _)
    have hj (j) (h : j ≠ i) : s j ∈ Set.Ioo a t := by simpa [B,h] using hs j (Set.mem_univ _)
    refine ⟨fun j => ?_, le_antisymm (le_ciSup (Finite.bddAbove_range s) i) (ciSup_le fun j => ?_)⟩
    · by_cases h : j = i
      · subst j; exact ⟨lt_trans (by dsimp [t]; linarith) hi.1,hi.2⟩
      · exact ⟨(hj j h).1,(hj j h).2.trans (hi.1.trans hi.2)⟩
    · by_cases h : j = i
      · simp [h]
      · exact ((hj j h).2.trans hi.1).le
  have hfin : volume (sbar a b i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := volume (Set.univ.pi (fun _ : Fin N => Set.Ioo a b))) _ (measure_mono (fun s (h : s ∈ sbar a b i) j _ => h.1 j))
    simp [Real.volume_Ioo,volume_pi_pi]
  constructor
  simp [phiWin,Measure.smul_apply,ENNReal.inv_mul_cancel (hpos.trans_le (measure_mono hsub)).ne' hfin]

private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

theorem solution {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L) :
    ∃ r ∈ Set.Icc 0 L, ∀ (a : ℝ) (i : Fin N),
      ∫ s, secmax s ∂phiWin a (a+L) i = a+r := by
  let k : Fin N := ⟨0,by omega⟩
  let r := ∫ s, secmax s ∂phiWin 0 L k
  have hm : Measurable (@secmax N) := Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
  have hb (i : Fin N) : ∀ᵐ s ∂phiWin 0 L i, secmax s ∈ Set.Icc (0:ℝ) L := by
    have H : ∀ᵐ s ∂phiWin 0 L i, s ∈ sbar 0 L i := Measure.ae_smul_measure (ae_restrict_mem (sbar_meas _ _ _)) _
    filter_upwards [H] with s h
    obtain ⟨j,hj⟩ := price_member hN s
    rw [← hj]
    exact ⟨(h.1 j).1.le,(h.1 j).2.le⟩
  have hp (i : Fin N) : IsProbabilityMeasure (phiWin 0 L i) := phi_prob hL i
  have hi (i : Fin N) : Integrable secmax (phiWin 0 L i) := (integrable_const L).mono' hm.aestronglyMeasurable
    ((hb i).mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hr : r ≤ L := by
    simpa [r] using integral_mono_ae (hi k) (integrable_const (μ := phiWin 0 L k) L) ((hb k).mono fun _ h => h.2)
  refine ⟨r,⟨integral_nonneg_of_ae ((hb k).mono fun _ h => h.1),hr⟩,?_⟩
  intro a i
  have he : ∫ s, secmax s ∂phiWin 0 L i = r := by
    let e := Equiv.swap i k
    rw [← phi_perm 0 L e i,integral_map (φ := fun s : Fin N → ℝ => s ∘ e) (measurable_pi_lambda _ (fun j => measurable_pi_apply (e j))).aemeasurable hm.aestronglyMeasurable]
    simp only [sec_perm,e,Equiv.swap_apply_left,r]
  rw [← phi_translate i L a,integral_map (φ := fun s : Fin N → ℝ => fun j => a + s j) (measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)).aemeasurable hm.aestronglyMeasurable]
  simp only [sec_shift hN]
  rw [integral_add (integrable_const _) (hi i),integral_const,he]
  simp
