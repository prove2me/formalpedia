-- Prove2me | solution 1 for OODLearnable.multiclass_separate_learnable
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:59:24.239129+00:00
-- url     : https://prove2.me/submissions/8c32ca08-2f88-4068-8b58-4897ab295366

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin dim))}
    (h𝒳 : 𝒳.Finite) {K : ℕ} (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (Hin : Set (𝒳 → Fin K)) (hHin : Hin.Nonempty) (Hb : Set (𝒳 → Fin 2))
    (hHmeas : ∀ h ∈ dotSpace Hin Hb, Measurable h)
    (hHb : {g : 𝒳 → Fin 2 | g ≠ fun _ => 1} ⊆ Hb) (hC2 : LossCondition2 ℓ) :
    IsLearnable ℓ (separateSpace : Set (Domain 𝒳 K)) (dotSpace Hin Hb) := by
  classical
  letI := h𝒳.fintype
  let T := (Set.toFinite Hin).toFinset
  have hnT : T.Nonempty := by simpa [T] using hHin
  let cost (n : ℕ) (s : Fin n → 𝒳 × Fin K) (f : 𝒳 → Fin K) :=
    ∑ i, ℓ (f (s i).1).castSucc (s i).2.castSucc
  have opt (n) (s : Fin n → 𝒳 × Fin K) : ∃ f ∈ Hin, ∀ g ∈ Hin, cost n s f ≤ cost n s g := by
    simpa [T] using Finset.exists_min_image T (cost n s) hnT
  choose f hf hmin using opt
  let gate (n : ℕ) (s : Fin n → 𝒳 × Fin K) (x : 𝒳) : Fin 2 := if ∃ i, (s i).1 = x then 0 else 1
  let A : Algorithm 𝒳 K := fun n s x => if gate n s x = 0 then (f n s x).castSucc else Fin.last K
  have mem (n) (hn : 1 ≤ n) (s) : A n s ∈ dotSpace Hin Hb := by
    refine ⟨_,hf n s,gate n s,hHb ?_,fun _ => rfl⟩
    intro he
    let i : Fin n := ⟨0,hn⟩
    have := congrFun he (s i).1
    simpa [gate,show ∃ j, (s j).1 = (s i).1 from ⟨i,rfl⟩] using this
  have cmp (h) (hh : h ∈ dotSpace Hin Hb) : ∃ g ∈ Hin, ∀ x (y : Fin K),
      ℓ (g x).castSucc y.castSucc ≤ ℓ (h x) y.castSucc := by
    obtain ⟨g,hg,b,hb,eq⟩ := hh
    refine ⟨g,hg,fun x y => ?_⟩
    rw [eq]
    split <;> first | rfl | exact hC2 _ _
  let M : ℝ≥0 := ∑ i, ∑ j, ℓ i j
  have loss (i j) : ℓ i j ≤ M := (Finset.single_le_sum (f := ℓ i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, ℓ k l) (fun _ _ => zero_le) (Finset.mem_univ i))
  let Y (h : 𝒳 → Fin (K+1)) (z : 𝒳 × Fin K) : ℝ := ℓ (h z.1) z.2.castSucc
  let N := Fintype.card (𝒳 → Fin (K+1))
  let Z : ℝ := 2*N*M
  have zp : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨A,fun n => Z / Real.sqrt (max (n:ℝ) 1),mem,?_,?_,?_⟩
  · intro i j hij
    dsimp
    gcongr
  · apply Tendsto.congr' (f₁ := fun n : ℕ => Z*(Real.sqrt n)⁻¹)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp [max_eq_left (by exact_mod_cast hn : (1:ℝ) ≤ n),div_eq_mul_inv]
    · simpa using (tendsto_const_nhds (x := Z)).mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  · intro D hD n hn
    let μ := (D.DI : Measure (𝒳 × Fin K))
    let τ := sampleMeasure D n
    haveI : IsProbabilityMeasure τ := by dsimp [τ,sampleMeasure]; infer_instance
    have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    let avg (h) := ∫ z, Y h z ∂μ
    let S (h) (s : Fin n → 𝒳 × Fin K) := ∑ i, Y h (s i)
    let dev (h) (s : Fin n → 𝒳 × Fin K) := |S h s - n*avg h|
    have memlp (h) : MemLp (Y h) 2 μ := by
      apply MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (M:ℝ)
      exact ae_of_all _ fun z => by simpa [Y,Real.norm_eq_abs] using (show (ℓ (h z.1) z.2.castSucc : ℝ) ≤ M from loss _ _)
    have mS (h) : MemLp (S h) 2 τ := memLp_finsetSum _ (fun i _ => (memlp h).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i))
    have mdev (h) : MemLp (dev h) 2 τ := ((mS h).sub (memLp_const _)).norm
    have edev (h) : (∫ s, dev h s ∂τ) ≤ Real.sqrt n * M := by
      have mean : (∫ s, S h s ∂τ) = n*avg h := by
        change (∫ s, ∑ i, Y h (s i) ∂Measure.pi (fun _ : Fin n => μ)) = _
        rw [integral_finsetSum (f := fun (i : Fin n) (s : Fin n → 𝒳 × Fin K) => Y h (s i)) Finset.univ (fun i _ => ((memlp h).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)).integrable one_le_two)]
        have term (i : Fin n) : (∫ s, Y h (s i) ∂Measure.pi (fun _ : Fin n => μ)) = avg h := by
          have mp := measurePreserving_eval (fun _ : Fin n => μ) i
          rw [← integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact (memlp h).aestronglyMeasurable),mp.map_eq]
        simp only [term,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have var : ProbabilityTheory.variance (S h) τ ≤ n*(M:ℝ)^2 := by
        have he := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => Y h) (fun _ => memlp h)
        have bd := ProbabilityTheory.variance_le_sq_of_bounded (μ := μ) (X := Y h) (a := 0) (b := (M:ℝ))
          (ae_of_all _ fun z => ⟨(ℓ _ _).2,loss _ _⟩) (memlp h).aemeasurable
        have v : ProbabilityTheory.variance (Y h) μ ≤ (M:ℝ)^2 := by nlinarith [sq_nonneg (M:ℝ)]
        have ef : (∑ i : Fin n, fun s : Fin n → 𝒳 × Fin K => Y h (s i)) = S h := by funext s; simp [S]
        rw [ef] at he
        simpa only [S,τ,sampleMeasure,μ,Finset.sum_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using he.le.trans (Finset.sum_le_sum (fun _ _ => v))
      have vpos := ProbabilityTheory.variance_nonneg (dev h) τ
      rw [ProbabilityTheory.variance_eq_sub (mdev h)] at vpos
      rw [ProbabilityTheory.variance_eq_integral (mS h).aemeasurable,mean] at var
      simp only [Pi.pow_apply,dev,sq_abs] at vpos
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) M.2)
      rw [mul_pow,Real.sq_sqrt npos.le]
      exact (sub_nonneg.mp vpos).trans var
    let d (s : Fin n → 𝒳 × Fin K) := (2/(n:ℝ))*∑ h : 𝒳 → Fin (K+1), dev h s
    have dn (s) : 0 ≤ d s := by dsimp [d,dev]; positivity
    have dint : Integrable d τ := (integrable_finsetSum _ (fun h _ => (mdev h).integrable one_le_two)).const_mul _
    have total : (∫ s, d s ∂τ) ≤ Z / Real.sqrt (max (n:ℝ) 1) := by
      rw [show max (n:ℝ) 1 = n from max_eq_left (by exact_mod_cast hn)]
      unfold d
      rw [integral_const_mul,integral_finsetSum _ (fun h _ => (mdev h).integrable one_le_two)]
      apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun h _ => edev h)) (by positivity : 0 ≤ 2/(n:ℝ))).trans
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Z,N]
      apply le_of_eq
      field_simp
      nlinarith [Real.sq_sqrt npos.le]
    have realRisk (h) : riskIn ℓ D h = ENNReal.ofReal (avg h) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((memlp h).integrable one_le_two) (ae_of_all _ fun z => (ℓ _ _).2)]
      simp [riskIn,Y,μ]
    have er (s) (h) (hh : h ∈ dotSpace Hin Hb) : S (A n s) s ≤ S h s := by
      obtain ⟨q,hq,hle⟩ := cmp h hh
      have hs (i : Fin n) : A n s (s i).1 = (f n s (s i).1).castSucc := by simp [A,gate,show ∃ j, (s j).1 = (s i).1 from ⟨i,rfl⟩]
      have cs : S (A n s) s = cost n s (f n s) := by simp [S,Y,hs,cost]
      rw [cs]
      apply (show (cost n s (f n s) : ℝ) ≤ cost n s q from hmin n s q hq).trans
      simp only [cost,NNReal.coe_sum,S,Y]
      exact Finset.sum_le_sum fun i _ => (show (ℓ _ _ : ℝ) ≤ ℓ _ _ from hle (s i).1 (s i).2)
    have err (s) (h) (hh : h ∈ dotSpace Hin Hb) : avg (A n s) ≤ avg h + d s := by
      have bd (g : 𝒳 → Fin (K+1)) : dev g s ≤ ∑ j : 𝒳 → Fin (K+1), dev j s :=
        Finset.single_le_sum (f := fun j => dev j s) (fun i _ => abs_nonneg _) (Finset.mem_univ g)
      have l := (abs_le.mp (bd (A n s))).1
      have r := (abs_le.mp (bd h)).2
      change -_ ≤ S _ s - n * avg _ at l
      change S h s - n * avg h ≤ _ at r
      have := er s h hh
      dsimp only [d]
      field_simp
      nlinarith
    have aei : ∀ᵐ z ∂μ, z.1 ∈ (marginalIn D).support :=
      ae_of_ae_map measurable_fst.aemeasurable Measure.support_mem_ae
    have aeS : ∀ᵐ s ∂τ, ∀ i, (s i).1 ∈ (marginalIn D).support := ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae aei
    have oz : ∀ᵐ s ∂τ, riskOut ℓ D (A n s) = 0 := by
      filter_upwards [aeS] with s hs
      apply (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [Measure.support_mem_ae (μ := (D.DO : Measure 𝒳))] with x hx
      have no : ¬ ∃ i, (s i).1 = x := by rintro ⟨i,rfl⟩; exact Set.disjoint_left.mp hD (hs i) hx
      simp [A,gate,no,(hℓ _ _).2 rfl]
    refine ⟨(measurable_of_finite _).aemeasurable,?_⟩
    simp only [ENNReal.iInf_add]
    refine le_iInf fun h => le_iInf fun hh => ?_
    have pt : ∀ᵐ s ∂τ, risk ℓ D (A n s) ≤ risk ℓ D h + ENNReal.ofReal (d s) := by
      filter_upwards [oz] with s hs
      let b := ENNReal.ofReal (1-D.piOut)
      have bb : b ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [D.piOut.2.1])
      simp only [risk,alphaRisk,hs,mul_zero,add_zero,realRisk]
      have ha : 0 ≤ avg h := integral_nonneg fun _ => (ℓ _ _).2
      have ih := ENNReal.ofReal_le_ofReal (err s h hh)
      rw [ENNReal.ofReal_add ha (dn s)] at ih
      apply (mul_le_mul_right ih b).trans
      rw [mul_add]
      exact add_le_add (le_add_right le_rfl) (mul_le_of_le_one_left' bb)
    calc
      _ ≤ _ := lintegral_mono_ae pt
      _ = risk ℓ D h + ∫⁻ s, ENNReal.ofReal (d s) ∂τ := by rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by rw [← ofReal_integral_eq_lintegral_ofReal dint (ae_of_all _ dn)]; exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal total)

end OODLearnable
