-- Prove2me | solution 1 for ConformalCovariateShift.covariate_shift_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:50:47.739382+00:00
-- url     : https://prove2.me/submissions/ceefe043-84a3-441a-adb4-86d07f77ee1a

import Mathlib
import Definitions.hex_fc.hex_a2.Def_ConformalCovariateShift_Basic

open MeasureTheory ProbabilityTheory

namespace ConformalCovariateShift

theorem _root_.solution {Omega : Type*} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] {d n : ℕ}
    (PX PXt : Measure (Fin d → ℝ)) [IsProbabilityMeasure PX] [IsProbabilityMeasure PXt]
    (K : Kernel (Fin d → ℝ) ℝ) [IsMarkovKernel K]
    (Z : Fin (n + 1) → Omega → DataPt d) (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (htrain : ∀ i : Fin n, Measure.map (Z i.castSucc) P = PX ⊗ₘ K)
    (htest : Measure.map (Z (Fin.last n)) P = PXt ⊗ₘ K)
    (hac : PXt ≪ PX) (w : (Fin d → ℝ) → ℝ) (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw : ∀ᵐ x ∂PX, ENNReal.ofReal (w x) = PXt.rnDeriv PX x)
    (S : ScoreFn (DataPt d)) (hS : ∀ i, Measurable (fun z : Fin (n + 1) → DataPt d => scores S z i))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal (1 - α) ≤
      P {ω | (Z (Fin.last n) ω).2 ∈
        covShiftBand S α w (fun i => Z i.castSucc ω) (Z (Fin.last n) ω).1} := by
  classical
  have hratio : (fun p : DataPt d => ENNReal.ofReal (w p.1)) =ᵐ[PX ⊗ₘ K]
      (PXt ⊗ₘ K).rnDeriv (PX ⊗ₘ K) :=
    (Measure.ae_eq_compProd_of_ae_eq_fst K hw_meas.ennreal_ofReal
      (Measure.measurable_rnDeriv PXt PX) hw).trans
      (rnDeriv_measure_compProd_left PXt PX K).symm
  have hjoint : (PX ⊗ₘ K).withDensity (fun p => ENNReal.ofReal (w p.1)) = PXt ⊗ₘ K :=
    (withDensity_congr_ae hratio).trans
      (Measure.withDensity_rnDeriv_eq _ _ (hac.compProd_left K))
  let μ := fun _ : Fin (n+1) => PX ⊗ₘ K
  let D := fun (i : Fin (n+1)) (z : DataPt d) =>
    if i = Fin.last n then ENNReal.ofReal (w z.1) else 1
  have hD (i) : Measurable (D i) := by
    by_cases hi : i = Fin.last n <;> simp [D, hi] <;> fun_prop
  have hmarg (i : Fin (n+1)) : (μ i).withDensity (D i) = Measure.map (Z i) P := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [μ, D, htest] using hjoint
    · simp [μ, D, Fin.castSucc_ne_last, htrain]
  have hlaw : Measure.map (fun ω i => Z i ω) P =
      (Measure.pi μ).withDensity (fun z => ∏ i, D i (z i)) := by
    rw [hind.map_fun_eq_pi_map (fun i => (hZm i).aemeasurable)]
    apply Measure.pi_eq
    intro s hs
    let G := fun i => (s i).indicator (D i)
    have hG (i) : Measurable (G i) := (hD i).indicator (hs i)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hindic (z : Fin (n+1) → DataPt d) :
        (Set.univ.pi s).indicator (fun y => ∏ i, D i (y i)) z = ∏ i, G i (z i) := by
      by_cases hz : ∀ i, z i ∈ s i
      · simp [G, Set.mem_pi, hz]
      · obtain ⟨j,hj⟩ := not_forall.mp hz
        rw [Set.indicator_of_notMem (by simpa [Set.mem_pi] using hz)]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
    simp_rw [hindic]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi (μ := μ) (fun i => (hG i).aemeasurable))
      (fun i => (hG i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    calc
      _ = ∫⁻ x, G i x ∂(μ i) := (measurePreserving_eval μ i).lintegral_comp (hG i)
      _ = (μ i).withDensity (D i) (s i) := by rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
      _ = _ := by rw [hmarg]
  let W := fun (i : Fin (n+1)) (p : DataPt d) => if i = Fin.last n then w p.1 else 1
  have hwex : IsWeightedExchangeable P Z W := by
    refine ⟨hZm, ?_, ?_, Measure.pi μ, fun z => ∏ i, D i (z i), fun _ => 1, ?_, ?_, hlaw, ?_, by simp⟩
    · intro i
      by_cases hi : i = Fin.last n <;> simp [W,hi] <;> fun_prop
    · intro i x
      dsimp [W]
      split <;> first | exact hw_nonneg _ | norm_num
    · intro σ
      convert (measurePreserving_piCongrLeft (α := fun _ => DataPt d) μ σ.symm).map_eq using 2
      funext z i
      simpa [MeasurableEquiv.coe_piCongrLeft] using (Equiv.piCongrLeft_apply_apply (fun _ => DataPt d) σ.symm z (σ i)).symm
    · exact Finset.measurable_prod _ fun i _ => (hD i).comp (measurable_pi_apply i)
    · intro z
      rw [mul_one]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = Fin.last n <;> simp [D,W,hi]
  have pw_card{n : ℕ} (i : Fin (n + 1)) :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n) = i)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n) = Fin.last n)).card := by
    apply Finset.card_bij' (fun σ _ => Equiv.swap i (Fin.last n) * σ)
      (fun σ _ => Equiv.swap i (Fin.last n) * σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_right]
    · intro σ _; simp [Equiv.swap_mul_self_mul]
    · intro σ _; simp [Equiv.swap_mul_self_mul]

  have pw_main {E : Type} {n : ℕ} (f : E → ℝ) (z : Fin (n + 1) → E) (i : Fin (n + 1)) :
      permWeight (fun j (p : E) => if j = Fin.last n then f p else 1) z i =
        f (z i) / ∑ k, f (z k) := by
    unfold permWeight
    set c := (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n) = Fin.last n)).card
    have hc : (c : ℝ) ≠ 0 := by
      have : (1 : Equiv.Perm (Fin (n + 1))) ∈
          Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n) = Fin.last n) := by simp
      exact_mod_cast (Finset.card_pos.2 ⟨_, this⟩).ne'
    have hprod : ∀ σ : Equiv.Perm (Fin (n + 1)),
        ∏ j, (if j = Fin.last n then f (z (σ j)) else 1) = f (z (σ (Fin.last n))) := by
      intro σ; rw [Finset.prod_ite_eq']; simp
    simp_rw [hprod]
    have hnum : ∀ k, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n) = k),
        f (z (σ (Fin.last n))) = c * f (z k) := by
      intro k
      rw [Finset.sum_congr rfl (g := fun _ => f (z k)) (fun σ hσ => by
        simp only [Finset.mem_filter] at hσ; rw [hσ.2]), Finset.sum_const, pw_card, nsmul_eq_mul]
    rw [hnum, ← Finset.sum_fiberwise (g := fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n))]
    simp_rw [hnum]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]

  have perm_weight_cov_shift {d n : ℕ} (w : (Fin d → ℝ) → ℝ) (data : Fin n → DataPt d)
      (x : Fin d → ℝ) (y : ℝ) :
      permWeight (fun j (z : DataPt d) => if j = Fin.last n then w z.1 else 1)
          (withTest data (x, y)) =
        covShiftWeights w (fun i => (data i).1) x  := by
    rw [show (fun j (z : DataPt d) => if j = Fin.last n then w z.1 else 1) =
        (fun j (p : DataPt d) => if j = Fin.last n then (fun q : DataPt d => w q.1) p else 1) from rfl]
    funext i
    rw [pw_main (fun q : DataPt d => w q.1) (withTest data (x, y)) i]
    have hs : ∀ k, (withTest data (x, y) k).1 = withTest (fun i => (data i).1) x k := by
      intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [withTest]
      · simp [withTest]
    unfold covShiftWeights
    simp only [hs]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp [withTest]
  have hevent (ω : Omega) :
      (Z (Fin.last n) ω).2 ∈ covShiftBand S α w (fun i => Z i.castSucc ω) (Z (Fin.last n) ω).1 ↔
      (Z (Fin.last n) ω).2 ∈ weightedConformalBand S α W (fun i => Z i.castSucc ω) (Z (Fin.last n) ω).1 := by
    simp only [covShiftBand, weightedConformalBand, Set.mem_setOf_eq, W, perm_weight_cov_shift]
  simp only [hevent]
  have hs (ω : Omega) : withTest (fun i => Z i.castSucc ω) (Z (Fin.last n) ω) = fun i => Z i ω := by
    funext i
    exact Fin.lastCases (by simp [withTest]) (fun j => by simp [withTest]) i
  have bound (w : Fin (n + 1) → (DataPt d) → ℝ) (hZ : IsWeightedExchangeable P Z w)
      (S : ScoreFn (DataPt d)) (hS : ∀ i, Measurable (fun z : Fin (n + 1) → (DataPt d) => scores S z i))
      (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
      ENNReal.ofReal β ≤
        P {ω | (scores S (fun k => Z k ω) (Fin.last n) : EReal) ≤
          quantile β (augDist (permWeight w (fun k => Z k ω)) (scores S (fun k => Z k ω)))} := by
    classical
    have mass (p : Fin (n+1) → ℝ) (v : Fin (n+1) → ℝ) (t : EReal)
        (ht : t < (v (Fin.last n) : EReal)) :
        augDist p v (Set.Iic t) = ∑ i, if (v i : EReal) ≤ t then ENNReal.ofReal (p i) else 0 := by
      unfold augDist discreteDist
      simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Measure.dirac_apply' _ measurableSet_Iic]
      by_cases hi : i = Fin.last n
      · subst i
        have ht' : ¬ (⊤ : EReal) ≤ t := not_le.mpr (ht.trans_le le_top)
        simp [ht', not_le.mpr ht, Set.indicator_apply, Set.mem_Iic]
      · by_cases hv : (v i : EReal) ≤ t <;> simp [hi, hv, Set.indicator_apply, Set.mem_Iic]
    have sufficient (p : Fin (n+1) → ℝ) (v : Fin (n+1) → ℝ)
        (hr : (∑ i, if v i < v (Fin.last n) then ENNReal.ofReal (p i) else 0) < ENNReal.ofReal β) :
        (v (Fin.last n) : EReal) ≤ quantile β (augDist p v) := by
      apply le_sInf
      intro t ht
      by_contra! h
      change ENNReal.ofReal β ≤ augDist p v (Set.Iic t) at ht
      rw [mass _ _ _ h] at ht
      apply (not_le.mpr hr) (ht.trans _)
      apply Finset.sum_le_sum
      intro i _
      split_ifs with ha hb hb
      · rfl
      · exact False.elim (hb (EReal.coe_lt_coe_iff.mp (ha.trans_lt h)))
      all_goals exact bot_le
    have good_mass (p : Fin (n+1) → ENNReal) (v : Fin (n+1) → ℝ)
        (hp : ENNReal.ofReal β ≤ ∑ i, p i) :
        ENNReal.ofReal β ≤ ∑ i, if (∑ j, if v j < v i then p j else 0) < ENNReal.ofReal β
          then p i else 0 := by
      let bad := Finset.univ.filter (fun i => ENNReal.ofReal β ≤ ∑ j, if v j < v i then p j else 0)
      by_cases hb : bad.Nonempty
      · obtain ⟨i, hi, hmin⟩ := bad.exists_min_image v hb
        apply (Finset.mem_filter.mp hi).2.trans
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : v j < v i
        · have hgood : (∑ k, if v k < v j then p k else 0) < ENNReal.ofReal β := by
            by_contra! h
            exact hj.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          simp [hj, hgood]
        · simp [hj]
      · have hgood (i) : (∑ j, if v j < v i then p j else 0) < ENNReal.ofReal β := by
          by_contra! h
          exact hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        simpa only [if_pos (hgood _)] using hp
    let Q := fun (z : Fin (n+1) → (DataPt d)) (σ : Equiv.Perm (Fin (n+1))) => ∏ j, w j (z (σ j))
    let T := fun z => ∑ σ, Q z σ
    let N := fun z (i : Fin (n+1)) =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n+1)) => σ (Fin.last n) = i), Q z σ
    have hQ (z) (σ) : 0 ≤ Q z σ := Finset.prod_nonneg fun j _ => hZ.2.2.1 _ _
    have hN (z) (i) : 0 ≤ N z i := Finset.sum_nonneg fun σ _ => hQ z σ
    have hsum (z) : ∑ i, N z i = T z := Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin (n+1)) => σ (Fin.last n)) (Q z)
    have hpos (z) (i) : 0 ≤ permWeight w z i := div_nonneg (hN z i) (Finset.sum_nonneg fun σ _ => hQ z σ)
    have hnorm (z) (ht : T z ≠ 0) : ∑ i, ENNReal.ofReal (permWeight w z i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos z i)]
      change ENNReal.ofReal (∑ i, N z i / T z) = 1
      rw [← Finset.sum_div, hsum, div_self ht, ENNReal.ofReal_one]
    have hrank (z) (ht : T z ≠ 0) :=
      good_mass (fun i => ENNReal.ofReal (permWeight w z i)) (scores S z)
        (by rw [hnorm z ht]; exact_mod_cast (ENNReal.ofReal_le_ofReal hβ1.le))
    let l := Fin.last n
    have hperm (z : Fin (n+1) → (DataPt d)) (σ : Equiv.Perm (Fin (n+1))) (i) :
        scores S (z ∘ σ) i = scores S z (σ i) := by
      unfold scores
      congr 1
      have he : (Finset.univ.erase i).map σ.toEmbedding = Finset.univ.erase (σ i) := by
        simp [Finset.map_erase]
      rw [← he]
      change _ = Multiset.map z (Multiset.map σ (Finset.univ.erase i).val)
      rw [Multiset.map_map]
    have hpperm (z : Fin (n+1) → (DataPt d)) (σ : Equiv.Perm (Fin (n+1))) (i) :
        permWeight w (z ∘ σ) i = permWeight w z (σ i) := by
      unfold permWeight
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin (n+1)) =>
          if τ l = σ i then ∏ j, w j (z (τ j)) else 0)]
        simp [l, Equiv.Perm.mul_apply, Function.comp_apply]
      · exact Equiv.sum_comp (Equiv.mulLeft σ) (Q z)
    let rank := fun (z : Fin (n+1) → (DataPt d)) (i : Fin (n+1)) =>
      ∑ j, if scores S z j < scores S z i then ENNReal.ofReal (permWeight w z j) else 0
    have hrperm (z : Fin (n+1) → (DataPt d)) (σ : Equiv.Perm (Fin (n+1))) (i) :
        rank (z ∘ σ) i = rank z (σ i) := by
      dsimp only [rank]
      simp only [hperm, hpperm]
      exact Equiv.sum_comp σ (fun j => if scores S z j < scores S z (σ i) then ENNReal.ofReal (permWeight w z j) else 0)
    let A := {z : Fin (n+1) → (DataPt d) | rank z l < ENNReal.ofReal β}
    have hwM (i) : Measurable (fun z : Fin (n+1) → (DataPt d) => permWeight w z i) := by
      unfold permWeight
      have h (σ : Equiv.Perm (Fin (n+1))) : Measurable (fun z : Fin (n+1) → (DataPt d) => ∏ j, w j (z (σ j))) :=
        Finset.measurable_prod _ fun j _ => (hZ.2.1 j).comp (measurable_pi_apply _)
      exact (Finset.measurable_sum _ fun σ _ => h σ).div (Finset.measurable_sum _ fun σ _ => h σ)
    have hA : MeasurableSet A :=
      measurableSet_lt (Finset.measurable_sum _ fun j _ => Measurable.ite (measurableSet_lt (hS j) (hS l))
        (hwM j).ennreal_ofReal measurable_const) measurable_const
    let X := fun ω i => Z i ω
    have hX : Measurable X := measurable_pi_lambda _ hZ.1
    apply le_trans (b := P (X ⁻¹' A)) _ (measure_mono (fun ω hω => sufficient _ _ hω))
    rw [← Measure.map_apply hX hA]
    obtain ⟨_,_,hw,ν,f,g,hinv,hf,hlaw,hfactor,hg⟩ := hZ
    rw [hlaw, withDensity_apply _ hA, ← lintegral_indicator hA]
    have horbit (z : Fin (n+1) → (DataPt d)) :
        ENNReal.ofReal β * ∑ σ : Equiv.Perm (Fin (n+1)), f (z ∘ σ) ≤
        ∑ σ : Equiv.Perm (Fin (n+1)), A.indicator f (z ∘ σ) := by
      have hfactor' (σ : Equiv.Perm (Fin (n+1))) :
          f (z ∘ σ) = ENNReal.ofReal (Q z σ) * g z := by
        rw [hfactor, hg, ENNReal.ofReal_prod_of_nonneg (fun j _ => hw j _)]
        rfl
      have hind' (σ : Equiv.Perm (Fin (n+1))) :
          A.indicator f (z ∘ σ) = ENNReal.ofReal (if rank z (σ l) < ENNReal.ofReal β then Q z σ else 0) * g z := by
        simp only [Set.indicator_apply, A, Set.mem_setOf_eq, hrperm, hfactor']
        split <;> simp
      simp_rw [hind', hfactor']
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
      refine mul_le_mul_left ?_ (g z)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hQ z σ),
        ← ENNReal.ofReal_sum_of_nonneg (fun σ _ => by split <;> first | exact hQ _ _ | positivity),
        ← ENNReal.ofReal_mul hβ0.le]
      apply ENNReal.ofReal_le_ofReal
      change β * T z ≤ _
      rw [← Finset.sum_fiberwise (g := fun σ : Equiv.Perm (Fin (n+1)) => σ l)]
      have hfib (i : Fin (n+1)) :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n+1)) => σ l = i),
            if rank z (σ l) < ENNReal.ofReal β then Q z σ else 0) =
          if rank z i < ENNReal.ofReal β then N z i else 0 := by
        rw [Finset.sum_congr rfl (g := fun σ => if rank z i < ENNReal.ofReal β then Q z σ else 0)
          (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
        split <;> simp_all [N,l]
      simp_rw [hfib]
      by_cases ht : T z = 0
      · rw [ht, mul_zero]
        exact Finset.sum_nonneg fun i _ => by split <;> first | exact hN _ _ | positivity
      have htpos : 0 < T z := lt_of_le_of_ne (Finset.sum_nonneg fun σ _ => hQ z σ) (Ne.symm ht)
      apply (le_div_iff₀ htpos).mp
      rw [Finset.sum_div]
      have hh := hrank z ht
      change ENNReal.ofReal β ≤ ∑ i, if rank z i < ENNReal.ofReal β then ENNReal.ofReal (permWeight w z i) else 0 at hh
      have hi (i) : (if rank z i < ENNReal.ofReal β then ENNReal.ofReal (permWeight w z i) else 0) =
          ENNReal.ofReal ((if rank z i < ENNReal.ofReal β then N z i else 0) / T z) := by
        split <;> simp [permWeight,N,T,Q]
      simp_rw [hi] at hh
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (by split <;> first | exact hN _ _ | positivity) htpos.le)] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => div_nonneg (by split <;> first | exact hN _ _ | positivity) htpos.le)).mp hh
    have hmap (σ : Equiv.Perm (Fin (n+1))) : MeasurePreserving (fun z : Fin (n+1) → (DataPt d) => z ∘ σ) ν ν :=
      ⟨measurable_pi_lambda _ fun i => measurable_pi_apply (σ i), hinv σ⟩
    have havg (u : (Fin (n+1) → (DataPt d)) → ENNReal) (hu : Measurable u) :
        (∫⁻ z, ∑ σ : Equiv.Perm (Fin (n+1)), u (z ∘ σ) ∂ν) =
          (Fintype.card (Equiv.Perm (Fin (n+1))) : ENNReal) * ∫⁻ z, u z ∂ν := by
      rw [lintegral_finsetSum (f := fun (σ : Equiv.Perm (Fin (n+1))) z => u (z ∘ σ)) Finset.univ fun σ _ => hu.comp (hmap σ).measurable]
      have he (σ : Equiv.Perm (Fin (n+1))) : (∫⁻ z, u (z ∘ σ) ∂ν) = ∫⁻ z, u z ∂ν := (hmap σ).lintegral_comp hu
      simp_rw [he]
      simp [nsmul_eq_mul]
    have htotal : (∫⁻ z, f z ∂ν) = 1 := by
      have hh := congrArg (fun μ : Measure (Fin (n+1) → (DataPt d)) => μ Set.univ) hlaw
      rw [Measure.map_apply hX MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ] at hh
      simpa using hh.symm
    have h := lintegral_mono (μ := ν) horbit
    rw [lintegral_const_mul (f := fun z => ∑ σ : Equiv.Perm (Fin (n+1)), f (z ∘ σ)) _ (Finset.measurable_sum _ fun σ _ => hf.comp (hmap σ).measurable),
      havg f hf, htotal, mul_one, havg _ (hf.indicator hA), mul_comm (ENNReal.ofReal β)] at h
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)).mp h
  simp only [weightedConformalBand, Set.mem_setOf_eq, Prod.eta, hs]
  exact bound W hwex S hS (1-α) (by linarith) (by linarith)

end ConformalCovariateShift
