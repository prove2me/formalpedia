-- Prove2me | solution 1 for FillingPositions.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:32:36.344606+00:00
-- url     : https://prove2.me/submissions/fe846078-55cd-4faa-9bbf-f4ff3b29a11a

import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity
open FillingPositions Finset Filter Topology
private lemma direction {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ)
    (hnc : ¬ ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) :
    let z : Fin N := ⟨0,by omega⟩
    ∃ d : Fin N → ℝ, ∑ k, d k = 0 ∧ 0 < ∑ k, d k / cdf f k.val ∧
      (∀ i, ∑ k ∈ Ici i, (gridPt N k - gridPt N i) * d k ≤ 0) ∧
      ∑ k ∈ Ici z, (gridPt N k - gridPt N z) * d k = 0 := by
  classical
  unfold ConvexOnGrid at hnc
  push_neg at hnc
  obtain ⟨l,r,m,t,ht,ht',hx,hgap⟩ := hnc
  let d := fun k : Fin N => (if k=m then (1:ℝ) else 0) - (if k=l then t else 0) -
    (if k=r then 1-t else 0)
  have eval (v : Fin N → ℝ) : ∑ k, v k * d k = v m - t*v l - (1-t)*v r := by
    simp [d,mul_sub,mul_ite,sum_sub_distrib,mul_comm]
  have hd : 0 < (N:ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < N by omega)
  have gm : Monotone (gridPt N) := fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hd.le
  let z : Fin N := ⟨0,by omega⟩
  let v := fun i k : Fin N => max (gridPt N k - gridPt N i) 0
  have eqn (i) : ∑ k ∈ Ici i, (gridPt N k-gridPt N i)*d k = ∑ k, v i k * d k := by
    have e : Ici i = univ.filter (fun k : Fin N => i ≤ k) := Finset.ext fun _ => by simp
    rw [e,sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : i ≤ k
    · simp [h,v,max_eq_left (sub_nonneg.mpr (gm h))]
    · simp [h,v,max_eq_right (sub_nonpos.mpr (gm (le_of_not_ge h)))]
  refine ⟨d, by simpa using eval (fun _ => 1), ?_, ?_, ?_⟩
  · have he := eval (fun k => 1 / cdf f k)
    simp only [one_div, ← div_eq_inv_mul] at he
    rw [he]
    simp only [one_div] at hgap
    linarith only [hgap]
  · intro i
    rw [eqn,eval]
    have ht2 : 0 ≤ 1-t := by linarith
    have ha := mul_le_mul_of_nonneg_left (le_max_left (gridPt N l-gridPt N i) 0) ht.le
    have hb := mul_le_mul_of_nonneg_left (le_max_left (gridPt N r-gridPt N i) 0) ht2
    have hpa := mul_nonneg ht.le (le_max_right (gridPt N l-gridPt N i) 0)
    have hpb := mul_nonneg ht2 (le_max_right (gridPt N r-gridPt N i) 0)
    dsimp [v]
    apply sub_nonpos.mpr
    apply sub_le_iff_le_add.mpr
    apply max_le <;> linarith
  · rw [eqn,eval]
    have hbase (k) : v z k = gridPt N k - gridPt N z := max_eq_left (sub_nonneg.mpr (gm (show z ≤ k from Nat.zero_le _)))
    change v z m - t*v z l - (1-t)*v z r = 0
    simp_rw [hbase]
    linarith

private lemma eventually_pos_affine (b h : ℝ) (hb : 0 < b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < b + e * h := by
  have hc : Continuous (fun e : ℝ => b + e*h) := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt (Ioi_mem_nhds (by simpa using hb)))

private lemma cdf_sum {N : ℕ} (f : Fin N → ℝ) (k : Fin N) :
    ∑ i ∈ Iic k, f i = cdf f k := by
  have e : Iic k = univ.filter (fun i : Fin N => i.val ≤ k.val) := by
    apply Finset.ext
    intro i
    simp only [mem_Iic,mem_filter,mem_univ,true_and]
    rfl
  rw [e,cdf]

private lemma common_mass {N : ℕ} (f c : Fin N → ℝ) (k : Fin N) :
    ∑ i ∈ Iic k, commonLotteryOf c i k * f i = c k * cdf f k := by
  rw [← cdf_sum, mul_sum]
  exact sum_congr rfl fun i hi => by simp [commonLotteryOf,mem_Iic.mp hi]

private lemma screened {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (hg : ∀ k, 0 < g k) (hnc : ¬ ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) :
    ∃ D : ℝ, 0 < D ∧ D < ∑ k, g k / cdf f k.val ∧
      ∃ a : Mechanism N, IsFeasible f g D a ∧ acceptedMass f D a = g := by
  classical
  let z : Fin N := ⟨0,by omega⟩
  have zle (k : Fin N) : z ≤ k := Nat.zero_le _
  obtain ⟨d, dsum, gain, payoff, neutral⟩ := direction hN f hnc
  let b := fun k : Fin N => g k / cdf f k
  let corr := fun k : Fin N => -(d k / cdf f k.val * f z)
  let B := ∑ k, b k
  let C := ∑ k, corr k
  have hF (k : Fin N) : 0 < cdf f k := sum_pos' (fun i _ => (hf.1 i).le) ⟨k,by simp,hf.1 k⟩
  have hb (k) : 0 < b k := div_pos (hg k) (hF k)
  have hB : 0 < B := sum_pos' (fun k _ => (hb k).le) ⟨z,mem_univ _,hb z⟩
  have hC : C < 0 := by
    simpa [C,corr,sum_neg_distrib, ← sum_mul] using neg_neg_of_pos (mul_pos gain (hf.1 z))
  let p := fun (e : ℝ) k => b k + e * corr k
  let A := fun (e : ℝ) (i k : Fin N) => commonLotteryOf (p e) i k + if i=z then e*d k else 0
  let D := fun e : ℝ => B + e*C/2
  have hrows (i : Fin N) (hi : i ≠ z) : ∑ k, commonLotteryOf b i k < B := by
    apply sum_lt_sum
    · intro k _
      simp only [commonLotteryOf]; split <;> simp [(hb k).le]
    · refine ⟨z,mem_univ _,?_⟩
      simpa [commonLotteryOf,not_le.mpr (lt_of_le_of_ne (zle i) hi.symm)] using hb z
  have hpEv : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k, 0 < p e k := eventually_all.mpr fun k => eventually_pos_affine _ _ (hb k)
  have hAEv : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k, 0 < A e z k := by
    apply eventually_all.mpr
    intro k
    filter_upwards [eventually_pos_affine _ (corr k + d k) (hb k)] with e he
    simpa [A,commonLotteryOf,zle,p,mul_add,add_assoc] using he
  have hDEv : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < D e := by
    simpa [D,mul_div_assoc] using eventually_pos_affine B (C/2) hB
  have hrEv : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, i ≠ z → ∑ k, A e i k < D e := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i=z
    · simp [hi]
    have hc : Continuous (fun e : ℝ => D e - ∑ k, A e i k) := by
      apply Continuous.sub (by dsimp [D]; fun_prop)
      apply continuous_finsetSum
      intro k _
      by_cases hik : i ≤ k <;> simp only [A,commonLotteryOf,hi,hik,if_false,if_true,add_zero,p] <;> fun_prop
    have h0 : 0 < D 0 - ∑ k, A 0 i k := by simpa [A,D,p,hi,sub_pos] using hrows i hi
    have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < D e - ∑ k, A e i k :=
      nhdsWithin_le_nhds (hc.continuousAt (Ioi_mem_nhds h0))
    filter_upwards [ev] with e he using fun _ => sub_pos.mp he
  have epos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hp,hA,hD,hr⟩ := (epos.and (hpEv.and (hAEv.and (hDEv.and hrEv)))).exists
  have he' : 0 < e := he
  have hDB : D e < B := by dsimp [D]; linarith [mul_neg_of_pos_of_neg he' hC]
  have posA (i k) : 0 ≤ A e i k := by
    by_cases hi : i=z
    · subst i; exact (hA k).le
    · simp [A,hi,commonLotteryOf]; split <;> simp [(hp k).le]
  have ir (i k) (hki : k < i) : A e i k = 0 := by
    have hi : i ≠ z := by rintro rfl; exact (not_lt_of_ge (zle k)) hki
    simp [A,hi,commonLotteryOf,not_le.mpr hki]
  have mass (k) : ∑ i ∈ Iic k, A e i k * f i = g k := by
    simp only [A,add_mul,sum_add_distrib,ite_mul,zero_mul, sum_ite_eq',mem_Iic.mpr (zle k),if_true,common_mass]
    dsimp [p,b,corr]
    field_simp [(hF k).ne']
    <;> ring
  let a : Mechanism N := fun i k => A e i k / D e
  have normcol (k) : D e * ∑ i ∈ Iic k, a i k * f i = g k := by
    simp only [a,div_mul_eq_mul_div, ← sum_div, mass]
    field_simp [hD.ne']
  refine ⟨D e,hD,hDB,a,⟨⟨fun i k => div_nonneg (posA i k) hD.le,?_,?_,?_⟩,?_⟩,funext normcol⟩
  · intro i j
    unfold IsIC
    simp only [a,← mul_div_assoc, ← sum_div]
    apply div_le_div_of_nonneg_right _ hD.le
    let u := fun k => gridPt N k-gridPt N i
    have unc (t : Fin N) : ∑ k ∈ Ici i, u k * A e t k =
        ∑ k ∈ Ici i, u k * commonLotteryOf (p e) t k +
        (if t=z then e * ∑ k ∈ Ici i, u k*d k else 0) := by
      by_cases ht : t=z <;> simp [A,ht,mul_add,sum_add_distrib,mul_left_comm,mul_sum]
    change ∑ k ∈ Ici i, u k*A e j k ≤ ∑ k ∈ Ici i, u k*A e i k
    rw [unc,unc]
    apply add_le_add
    · apply sum_le_sum
      intro k hk
      have hd : 0 ≤ (N:ℝ)-1 := by
        have : (2:ℝ) ≤ N := by exact_mod_cast hN
        linarith
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast mem_Ici.mp hk) hd))
      simp only [commonLotteryOf,if_pos (mem_Ici.mp hk)]
      split <;> simp [(hp k).le]
    · have non := mul_nonpos_of_nonneg_of_nonpos he'.le (payoff i)
      by_cases hij : i=z
      · subst i; simp [u,z] at neutral ⊢; split <;> simp_all [u,z]
      · simp only [if_neg hij]; split <;> simp [u,non]
  · intro i
    simp only [a, ← sum_div,div_le_one hD]
    by_cases hi : i=z
    · subst i
      simp only [A,if_true,commonLotteryOf,if_pos (zle _),p,sum_add_distrib, ← mul_sum,dsum,mul_zero,add_zero]
      change B + e*C ≤ B + e*C/2
      linarith [mul_neg_of_pos_of_neg he' hC]
    · exact (hr i hi).le
  · intro i k hki
    simp [a,ir i k hki]
  · intro k
    have ex : ∑ i ∈ Iic k, a i k*f i = ∑ i, a i k*f i :=
      sum_subset (subset_univ _) fun i _ hi => by simp [a,ir i k (lt_of_not_ge fun h => hi (mem_Iic.mpr h))]
    rw [← ex,normcol]
theorem solution {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hnc : ¬ ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) (hgpos : ∀ k, 0 < g k)
    (V : (Fin N → ℝ) → ℝ) (hVusc : UpperSemicontinuousOn V (nonnegOrthant N))
    (hV : StrictlyIncreasingOnOrthant V) :
    ∃ D : ℝ, 0 < D ∧ ∀ c : Mechanism N, IsFeasible f g D c → IsCommonLottery c →
      ∃ a : Mechanism N, IsFeasible f g D a ∧ V (acceptedMass f D c) < V (acceptedMass f D a) := by
  obtain ⟨D,hD,hbudget,a,ha,full⟩ := screened hN f g hf hgpos hnc
  refine ⟨D,hD,?_⟩
  intro c hc hcl
  obtain ⟨p,hp,rfl⟩ := hcl
  refine ⟨a,ha,?_⟩
  rw [full]
  have hm (k) : acceptedMass f D (commonLotteryOf p) k = D*(p k * cdf f k) := by
    exact congrArg (D * ·) (common_mass f p k)
  apply hV
  · intro k
    exact mul_nonneg hD.le (sum_nonneg fun j _ => mul_nonneg (hc.1.1 j k) (hf.1 j).le)
  · exact fun k => (hgpos k).le
  · intro k
    exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      mul_nonneg (hc.1.1 j k) (hf.1 j).le) hD.le).trans (hc.2 k)
  · intro eq
    have col (k) : g k / cdf f k = D*p k := by
      rw [← eq,hm]
      have hpF : 0 < cdf f k := sum_pos' (fun j _ => (hf.1 j).le) ⟨k,by simp,hf.1 k⟩
      field_simp
    simp_rw [col] at hbudget
    rw [← mul_sum] at hbudget
    exact (not_lt_of_ge (by simpa using mul_le_mul_of_nonneg_left hp.2 hD.le)) hbudget
