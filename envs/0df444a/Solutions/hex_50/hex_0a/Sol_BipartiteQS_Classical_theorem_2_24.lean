-- Prove2me | solution 1 for BipartiteQS.Classical.theorem_2_24
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:30:19.676058+00:00
-- url     : https://prove2.me/submissions/470a9e6c-a80f-41ca-8ed6-b786fef5c1d7

import Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff
set_option autoImplicit false
open BipartiteQS.Classical

namespace E39

theorem exists_string {β : Type} [Fintype β] [DecidableEq β] (F : β → ℕ) :
    ∃ z : Fin (∑ b, F b) → β, freq z = F := by
  have hc : Fintype.card (Σ b, Fin (F b)) = ∑ b, F b := by simp
  let e : (Σ b, Fin (F b)) ≃ Fin (∑ b, F b) := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, ?_⟩
  funext b
  unfold freq
  have : (Finset.univ.filter fun i : Fin (∑ b, F b) => (e.symm i).1 = b).card
      = (Finset.univ.filter fun s : (Σ b, Fin (F b)) => s.1 = b).card := by
    apply Finset.card_bij (fun i _ => e.symm i)
    · intro i hi; simpa using hi
    · intro i _ j _ h; exact e.symm.injective h
    · intro s hs; exact ⟨e s, by simpa using hs, by simp⟩
  rw [this]
  have : (Finset.univ.filter fun s : (Σ b, Fin (F b)) => s.1 = b).card = F b := by
    have h2 : (Finset.univ.filter fun s : (Σ b, Fin (F b)) => s.1 = b)
        = (Finset.univ : Finset (Fin (F b))).map ⟨fun a => ⟨b, a⟩, fun a a' h => by simpa using h⟩ := by
      ext ⟨c, a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro rfl; exact ⟨a, rfl⟩
      · rintro ⟨a', h⟩; exact (congrArg Sigma.fst h).symm
    rw [h2]; simp
  exact this

theorem rowMarg_freq {d k : ℕ} (z : Fin k → Fin d × Fin d) :
    rowMarginal (freq z) = freq (fun i => (z i).1) := by
  funext a
  unfold rowMarginal freq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (z i).2) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext i
  simp [Prod.ext_iff]

theorem colMarg_freq {d k : ℕ} (z : Fin k → Fin d × Fin d) :
    colMarginal (freq z) = freq (fun i => (z i).2) := by
  funext a
  unfold colMarginal freq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (z i).1) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext i
  simp [Prod.ext_iff, and_comm]

theorem hCoeff_ne_of {d : ℕ} (lam : Fin (d * d) → ℕ) (μ ν : Fin d → ℕ) (F : Fin d × Fin d → ℕ)
    (hF : IsRearrangement F lam) (h1 : rowMarginal F = μ) (h2 : colMarginal F = ν) :
    hCoeff lam μ ν ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := exists_string F
  have hk : ∑ i, μ i = ∑ b, F b := by
    rw [← h1]; unfold rowMarginal; rw [← Finset.sum_product']; 
    exact (Fintype.sum_prod_type' (fun a b => F (a, b)))  ▸ rfl
  unfold hCoeff
  rw [hk]
  apply Finset.card_ne_zero.mpr
  refine ⟨F, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨fun i => ((z i).1, (z i).2), ?_, ?_⟩, hF⟩
  · unfold stringProduct
    simp only [Finset.mem_image, Finset.mem_product]
    refine ⟨(fun i => (z i).1, fun i => (z i).2), ⟨?_, ?_⟩, rfl⟩
    · simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← rowMarg_freq, hz, h1]
    · simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← colMarg_freq, hz, h2]
  · simpa using hz

theorem exists_of_hCoeff_ne {d : ℕ} (lam : Fin (d * d) → ℕ) (μ ν : Fin d → ℕ)
    (h : hCoeff lam μ ν ≠ 0) :
    ∃ F : Fin d × Fin d → ℕ, IsRearrangement F lam ∧ rowMarginal F = μ ∧ colMarginal F = ν := by
  classical
  unfold hCoeff at h
  obtain ⟨F, hF⟩ := Finset.card_ne_zero.mp h
  simp only [Finset.mem_filter, Finset.mem_image] at hF
  obtain ⟨⟨s, hs, rfl⟩, hr⟩ := hF
  unfold stringProduct at hs
  simp only [Finset.mem_image, Finset.mem_product] at hs
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hs
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  refine ⟨_, hr, ?_, ?_⟩
  · rw [rowMarg_freq]; exact hx
  · rw [colMarg_freq]; exact hy

theorem sum_rowMarg {d : ℕ} (F : Fin d × Fin d → ℕ) : ∑ i, rowMarginal F i = ∑ a, F a := by
  unfold rowMarginal
  rw [Fintype.sum_prod_type]

end E39

namespace E39

theorem count_rearr {ι : Type} [Fintype ι] {n : ℕ} (v : ι → ℝ) (a : Fin n → ℝ)
    (h : IsRearrangement v a) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (v i)).card = (Finset.univ.filter fun m => P (a m)).card := by
  obtain ⟨σ, hσ⟩ := h
  exact Finset.card_equiv σ (fun i => by simp [hσ i])

theorem sorted_lip_aux {ι : Type} [Fintype ι] {n : ℕ} (v w : ι → ℝ) (a b : Fin n → ℝ)
    (ha : IsSortedForm v a) (hb : IsSortedForm w b) (ε : ℝ)
    (hvw : ∀ i, |v i - w i| ≤ ε) (l : Fin n) : a l - ε ≤ b l := by
  classical
  by_contra hlt
  push Not at hlt
  set t := a l with ht
  have h1 : l.val + 1 ≤ (Finset.univ.filter fun m : Fin n => t ≤ a m).card := by
    have : (Finset.univ.filter fun m : Fin n => m ≤ l) ⊆ (Finset.univ.filter fun m : Fin n => t ≤ a m) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact ha.1 hm
    have h2 := Finset.card_le_card this
    have : (Finset.univ.filter fun m : Fin n => m ≤ l).card = l.val + 1 := by
      have : (Finset.univ.filter fun m : Fin n => m ≤ l) = Finset.Iic l := by ext; simp
      rw [this]; simp
    omega
  rw [← count_rearr v a ha.2 (fun x => t ≤ x)] at h1
  have h3 : (Finset.univ.filter fun i => t ≤ v i) ⊆ (Finset.univ.filter fun i => t - ε ≤ w i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hvw i
    rw [abs_le] at this
    linarith
  have h4 := Finset.card_le_card h3
  rw [count_rearr w b hb.2 (fun x => t - ε ≤ x)] at h4
  have h5 : (Finset.univ.filter fun m : Fin n => t - ε ≤ b m) ⊆ (Finset.univ.filter fun m : Fin n => m < l) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    by_contra hml
    push Not at hml
    have := hb.1 hml
    linarith
  have h6 := Finset.card_le_card h5
  have : (Finset.univ.filter fun m : Fin n => m < l).card = l.val := by
    have : (Finset.univ.filter fun m : Fin n => m < l) = Finset.Iio l := by ext; simp
    rw [this]; simp
  omega

theorem sorted_lip {ι : Type} [Fintype ι] {n : ℕ} (v w : ι → ℝ) (a b : Fin n → ℝ)
    (ha : IsSortedForm v a) (hb : IsSortedForm w b) (ε : ℝ)
    (hvw : ∀ i, |v i - w i| ≤ ε) (l : Fin n) : |a l - b l| ≤ ε := by
  have h1 := sorted_lip_aux v w a b ha hb ε hvw l
  have h2 := sorted_lip_aux w v b a hb ha ε (fun i => by rw [abs_sub_comm]; exact hvw i) l
  rw [abs_le]; constructor <;> linarith

theorem exists_sorted {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n) (v : ι → ℝ) :
    ∃ a : Fin n → ℝ, IsSortedForm v a := by
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hn
  let u : Fin n → ℝ := fun m => v (e.symm m)
  let w : Fin n → ℝ := fun m => - u m
  refine ⟨fun m => u (Tuple.sort w m), ?_, ?_⟩
  · intro x y hxy
    have := Tuple.monotone_sort w hxy
    simp only [Function.comp, w] at this
    linarith
  · refine ⟨e.trans (Tuple.sort w).symm, fun i => ?_⟩
    simp [u]

end E39

namespace E39

theorem sum_rearr {ι : Type} [Fintype ι] {n : ℕ} {α : Type} [AddCommMonoid α] (v : ι → α) (a : Fin n → α)
    (h : IsRearrangement v a) : ∑ i, v i = ∑ m, a m := by
  obtain ⟨σ, hσ⟩ := h
  rw [← Equiv.sum_comp σ a]
  exact Finset.sum_congr rfl (fun i _ => hσ i)

theorem part2 (d : ℕ) (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ) (hμ : Antitone μ) (hν : Antitone ν)
    (hlam : Antitone lam) (hc : hCoeff lam μ ν ≠ 0) (hpos : 0 < ∑ l, lam l) :
    ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧
          IsDistributionTriple p (fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ))
            (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)) (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ)) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_of_hCoeff_ne lam μ ν hc
  have hsum : ∑ a, F a = ∑ l, lam l := sum_rearr F lam hF
  have hK : (0:ℝ) < ∑ l, (lam l : ℝ) := by exact_mod_cast hpos
  refine ⟨fun a => (F a : ℝ) / ∑ l, (lam l : ℝ), ⟨fun a => by positivity, ?_⟩, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have : ∑ a, (F a : ℝ) = ∑ l, (lam l : ℝ) := by exact_mod_cast hsum
    rw [this, div_self hK.ne']
  · refine ⟨fun i j hij => ?_, Equiv.refl _, fun i => ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hμ hij) hK.le
    · simp only [rowMarginal, Equiv.refl_apply]
      rw [← Finset.sum_div]
      have : ∑ j, (F (i, j) : ℝ) = μ i := by
        have := congrFun h1 i
        simp only [rowMarginal] at this
        exact_mod_cast this
      rw [this]
  · refine ⟨fun i j hij => ?_, Equiv.refl _, fun i => ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hν hij) hK.le
    · simp only [colMarginal, Equiv.refl_apply]
      rw [← Finset.sum_div]
      have : ∑ j, (F (j, i) : ℝ) = ν i := by
        have := congrFun h2 i
        simp only [colMarginal] at this
        exact_mod_cast this
      rw [this]
  · refine ⟨fun i j hij => ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hlam hij) hK.le
    · obtain ⟨σ, hσ⟩ := hF
      exact ⟨σ, fun a => by simp only [hσ a]⟩

theorem exists_nat_mul (m : ℕ) (hm : ∀ q : ℚ, (q.den : ℚ) ∣ m) : True := trivial

theorem nat_of_rat (m : ℕ) (x : ℝ) (q : ℚ) (hx : x = q) (hx0 : 0 ≤ x) (hd : q.den ∣ m) :
    ∃ n : ℕ, (n : ℝ) = m * x := by
  obtain ⟨c, hc⟩ := hd
  have h : (m : ℚ) * q = ((q.num * c : ℤ) : ℚ) := by
    rw [hc]; push_cast
    have := Rat.mul_den_eq_num q
    calc (q.den : ℚ) * c * q = (q * q.den) * c := by ring
      _ = q.num * c := by rw [this]
  have hR : ((q.num * c : ℤ) : ℝ) = m * x := by
    have := congrArg (fun r : ℚ => (r : ℝ)) h
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    rw [hx]; exact this.symm
  have hnn : (0:ℝ) ≤ ((q.num * c : ℤ) : ℝ) := by rw [hR]; positivity
  have hnn' : 0 ≤ q.num * c := by exact_mod_cast hnn
  refine ⟨(q.num * c).toNat, ?_⟩
  rw [← hR]
  have := Int.toNat_of_nonneg hnn'
  exact_mod_cast this

theorem part1 (d : ℕ) (p : Fin d × Fin d → ℝ) (hp : IsJointPMF p) (hrat : ∀ a, ∃ q : ℚ, p a = q)
    (μ ν : Fin d → ℝ) (lam : Fin (d * d) → ℝ) (hT : IsDistributionTriple p μ ν lam) :
    ∃ m : ℕ, 0 < m ∧ ∃ (μ' ν' : Fin d → ℕ) (lam' : Fin (d * d) → ℕ),
          (∀ i, (μ' i : ℝ) = m * μ i) ∧ (∀ j, (ν' j : ℝ) = m * ν j) ∧
          (∀ l, (lam' l : ℝ) = m * lam l) ∧ hCoeff lam' μ' ν' ≠ 0 := by
  classical
  choose q hq using hrat
  let m : ℕ := ∏ a, (q a).den
  have hm : 0 < m := Finset.prod_pos (fun a _ => (q a).den_pos)
  have hN : ∀ a, ∃ n : ℕ, (n : ℝ) = m * p a := fun a =>
    nat_of_rat m (p a) (q a) (hq a) (hp.1 a) (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  choose N hN using hN
  obtain ⟨⟨hμs, σ1, h1⟩, ⟨hνs, σ2, h2⟩, ⟨hls, σ3, h3⟩⟩ := hT
  let N' : Fin d × Fin d → ℕ := fun a => N (σ1.symm a.1, σ2.symm a.2)
  let lam' : Fin (d * d) → ℕ := fun l => N (σ3.symm l)
  let μ' : Fin d → ℕ := rowMarginal N'
  let ν' : Fin d → ℕ := colMarginal N'
  refine ⟨m, hm, μ', ν', lam', ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [μ', rowMarginal, N', Nat.cast_sum, hN]
    rw [← Finset.mul_sum]
    have : ∑ j, p (σ1.symm i, σ2.symm j) = rowMarginal p (σ1.symm i) :=
      Equiv.sum_comp σ2.symm (fun j => p (σ1.symm i, j))
    rw [this, h1]; simp
  · intro i
    simp only [ν', colMarginal, N', Nat.cast_sum, hN]
    rw [← Finset.mul_sum]
    have : ∑ j, p (σ1.symm j, σ2.symm i) = colMarginal p (σ2.symm i) :=
      Equiv.sum_comp σ1.symm (fun j => p (j, σ2.symm i))
    rw [this, h2]; simp
  · intro l
    simp only [lam', hN]
    rw [h3]; simp
  · refine hCoeff_ne_of lam' μ' ν' N' ⟨(Equiv.prodCongr σ1.symm σ2.symm).trans σ3, fun a => ?_⟩ rfl rfl
    simp [N', lam']
    rfl

end E39

namespace E39

noncomputable def gmap (d : ℕ) (p : Fin d × Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) :=
  (Classical.choose (exists_sorted (Fintype.card_fin d) (rowMarginal p)),
   Classical.choose (exists_sorted (Fintype.card_fin d) (colMarginal p)),
   Classical.choose (exists_sorted (by simp : Fintype.card (Fin d × Fin d) = d * d) p))

theorem gmap_spec (d : ℕ) (p : Fin d × Fin d → ℝ) :
    IsDistributionTriple p (gmap d p).1 (gmap d p).2.1 (gmap d p).2.2 :=
  ⟨Classical.choose_spec (exists_sorted (Fintype.card_fin d) (rowMarginal p)),
   Classical.choose_spec (exists_sorted (Fintype.card_fin d) (colMarginal p)),
   Classical.choose_spec (exists_sorted (by simp : Fintype.card (Fin d × Fin d) = d * d) p)⟩

theorem gmap_unique (d : ℕ) (p : Fin d × Fin d → ℝ) (μ ν : Fin d → ℝ) (lam : Fin (d * d) → ℝ)
    (h : IsDistributionTriple p μ ν lam) : (μ, ν, lam) = gmap d p := by
  have hs := gmap_spec d p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext l
    have := sorted_lip _ _ _ _ h.1 hs.1 0 (fun i => by simp) l
    simpa [sub_eq_zero] using this
  · funext l
    have := sorted_lip _ _ _ _ h.2.1 hs.2.1 0 (fun i => by simp) l
    simpa [sub_eq_zero] using this
  · funext l
    have := sorted_lip _ _ _ _ h.2.2 hs.2.2 0 (fun i => by simp) l
    simpa [sub_eq_zero] using this

theorem gmap_lip (d : ℕ) (p q : Fin d × Fin d → ℝ) :
    dist (gmap d p) (gmap d q) ≤ (d + 1 : ℝ) * dist p q := by
  have hs := gmap_spec d p
  have ht := gmap_spec d q
  have hD : 0 ≤ dist p q := dist_nonneg
  have hpq : ∀ a, |p a - q a| ≤ dist p q := fun a => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist p q a
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hrow : ∀ i, |rowMarginal p i - rowMarginal q i| ≤ d * dist p q := by
    intro i
    simp only [rowMarginal]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j, (p (i, j) - q (i, j))| ≤ ∑ j, |p (i, j) - q (i, j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, dist p q := Finset.sum_le_sum (fun j _ => hpq _)
      _ = d * dist p q := by simp
  have hcol : ∀ i, |colMarginal p i - colMarginal q i| ≤ d * dist p q := by
    intro i
    simp only [colMarginal]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j, (p (j, i) - q (j, i))| ≤ ∑ j, |p (j, i) - q (j, i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, dist p q := Finset.sum_le_sum (fun j _ => hpq _)
      _ = d * dist p q := by simp
  have hC : (0:ℝ) ≤ (d + 1 : ℝ) * dist p q := by positivity
  have hdle : (d : ℝ) * dist p q ≤ (d + 1 : ℝ) * dist p q := by nlinarith
  have hle : dist p q ≤ (d + 1 : ℝ) * dist p q := by nlinarith
  rw [Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [dist_pi_le_iff hC]; intro l
    rw [Real.dist_eq]
    exact (sorted_lip _ _ _ _ hs.1 ht.1 _ hrow l).trans hdle
  · rw [dist_pi_le_iff hC]; intro l
    rw [Real.dist_eq]
    exact (sorted_lip _ _ _ _ hs.2.1 ht.2.1 _ hcol l).trans hdle
  · rw [dist_pi_le_iff hC]; intro l
    rw [Real.dist_eq]
    exact (sorted_lip _ _ _ _ hs.2.2 ht.2.2 _ hpq l).trans hle

theorem gmap_cont (d : ℕ) : Continuous (gmap d) := by
  have : LipschitzWith ((d + 1 : ℕ) : NNReal) (gmap d) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have := gmap_lip d p q
    simpa using this
  exact this.continuous

theorem pmf_compact (d : ℕ) : IsCompact {p : Fin d × Fin d → ℝ | IsJointPMF p} := by
  have hc : IsClosed {p : Fin d × Fin d → ℝ | IsJointPMF p} := by
    have : {p : Fin d × Fin d → ℝ | IsJointPMF p} =
        (⋂ a, {p : Fin d × Fin d → ℝ | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
      ext p; simp [IsJointPMF]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)) ?_
    exact isClosed_eq (continuous_finset_sum _ fun a _ => continuous_apply a) continuous_const
  refine (isCompact_Icc (a := (0 : Fin d × Fin d → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro p hp
  have h0 := hp.1
  have h1 : ∀ a, p a ≤ 1 := fun a => by
    have := Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ a)
    linarith [hp.2]
  exact ⟨fun a => h0 a, fun a => h1 a⟩

theorem T_eq_image (d : ℕ) :
    {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧ IsDistributionTriple p t.1 t.2.1 t.2.2} =
      gmap d '' {p | IsJointPMF p} := by
  ext t
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (gmap_unique d p _ _ _ h).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, gmap_spec d p⟩

/-- rational approximation -/
theorem rat_approx (d : ℕ) (p : Fin d × Fin d → ℝ) (hp : IsJointPMF p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : Fin d × Fin d → ℝ, IsJointPMF q ∧ (∀ a, ∃ r : ℚ, q a = r) ∧ dist p q < δ := by
  classical
  have hne : Nonempty (Fin d × Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  obtain ⟨a0⟩ := hne
  set M : ℕ := d * d + 1 with hM
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / δ)
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let q0 : Fin d × Fin d → ℚ := fun a => (⌊(N : ℝ) * p a⌋ : ℤ) / (N : ℚ)
  let r : ℚ := 1 - ∑ a, q0 a
  let q : Fin d × Fin d → ℚ := fun a => q0 a + if a = a0 then r else 0
  have hq0 : ∀ a, (q0 a : ℝ) ≤ p a ∧ p a - q0 a < 1 / N ∧ 0 ≤ (q0 a : ℝ) := by
    intro a
    have h1 := Int.floor_le ((N : ℝ) * p a)
    have h2 := Int.lt_floor_add_one ((N : ℝ) * p a)
    have h3 : (0:ℤ) ≤ ⌊(N : ℝ) * p a⌋ := Int.floor_nonneg.mpr (by have := hp.1 a; positivity)
    have : (q0 a : ℝ) = (⌊(N : ℝ) * p a⌋ : ℝ) / N := by simp [q0]
    rw [this]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ hNpos]; linarith
    · have : p a - (⌊(N : ℝ) * p a⌋ : ℝ) / N = (N * p a - ⌊(N : ℝ) * p a⌋) / N := by field_simp
      rw [this, div_lt_div_iff_of_pos_right hNpos]; linarith
    · have : (0:ℝ) ≤ (⌊(N : ℝ) * p a⌋ : ℝ) := by exact_mod_cast h3
      positivity
  have hr : (r : ℝ) = ∑ a, (p a - q0 a) := by
    simp only [r, Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Finset.sum_sub_distrib]
    rw [hp.2]
  have hu : ∀ a, 0 ≤ p a - q0 a := fun a => by linarith [(hq0 a).1]
  have hr0 : (0:ℝ) ≤ r := by rw [hr]; exact Finset.sum_nonneg (fun a _ => hu a)
  have hr1 : (r : ℝ) ≤ (d * d : ℕ) * (1 / N) := by
    rw [hr]
    calc ∑ a, (p a - q0 a) ≤ ∑ _a : Fin d × Fin d, (1 / (N:ℝ)) :=
          Finset.sum_le_sum (fun a _ => (hq0 a).2.1.le)
      _ = (d * d : ℕ) * (1 / N) := by simp
  have hMN : (M : ℝ) / N < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hq : ∀ a, (q a : ℝ) = q0 a + if a = a0 then (r : ℝ) else 0 := by
    intro a; simp only [q]; split_ifs <;> simp
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hM2 : ((d * d : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.le_succ _
  have hMN' : (1:ℝ) / N ≤ M / N := div_le_div_of_nonneg_right hM1 hNpos.le
  have hMN'' : ((d * d : ℕ) : ℝ) * (1 / N) ≤ M / N := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hM2 hNpos.le
  refine ⟨fun a => (q a : ℝ), ⟨fun a => ?_, ?_⟩, fun a => ⟨q a, rfl⟩, ?_⟩
  · show 0 ≤ (q a : ℝ)
    rw [hq a]
    have := (hq0 a).2.2
    split_ifs <;> linarith
  · show ∑ a, (q a : ℝ) = 1
    simp only [hq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a0]
    simp only [Finset.mem_univ, if_true]
    have : (r : ℝ) = 1 - ∑ a, (q0 a : ℝ) := by simp [r]
    linarith
  · rw [dist_pi_lt_iff hδ]
    intro a
    show dist (p a) (q a : ℝ) < δ
    rw [Real.dist_eq, abs_lt]
    have e1 := (hq0 a).2.1
    have e0 := hu a
    rw [hq a]
    by_cases ha : a = a0
    · rw [if_pos ha]
      constructor <;> linarith
    · rw [if_neg ha]
      constructor <;> linarith

end E39

namespace E39

theorem mem_S (d : ℕ) (q : Fin d × Fin d → ℝ) (hq : IsJointPMF q) (hrat : ∀ a, ∃ r : ℚ, q a = r) :
    ∃ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ ∧ Antitone ν ∧ Antitone lam ∧
          hCoeff lam μ ν ≠ 0 ∧ 0 < ∑ l, lam l ∧
          gmap d q = ((fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ)), (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)),
            (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ))) := by
  have hs := gmap_spec d q
  obtain ⟨m, hm, μ', ν', lam', h1, h2, h3, hc⟩ := part1 d q hq hrat _ _ _ hs
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ l, (lam' l : ℝ) = m := by
    simp only [h3]
    rw [← Finset.mul_sum, ← sum_rearr q _ hs.2.2.2, hq.2, mul_one]
  have hanti : ∀ {n : ℕ} (u : Fin n → ℕ) (w : Fin n → ℝ), Antitone w → (∀ i, (u i : ℝ) = m * w i) →
      Antitone u := by
    intro n u w hw hu i j hij
    have : (u j : ℝ) ≤ u i := by rw [hu, hu]; exact mul_le_mul_of_nonneg_left (hw hij) hm'.le
    exact_mod_cast this
  refine ⟨μ', ν', lam', hanti _ _ hs.1.1 h1, hanti _ _ hs.2.1.1 h2, hanti _ _ hs.2.2.1 h3, hc, ?_, ?_⟩
  · have : (0:ℝ) < ∑ l, (lam' l : ℝ) := by rw [hsum]; exact hm'
    exact_mod_cast this
  · rw [hsum]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp only [h1]; field_simp
    · funext i; simp only [h2]; field_simp
    · funext i; simp only [h3]; field_simp

end E39

theorem solution (d : ℕ) :
    (∀ p : Fin d × Fin d → ℝ, IsJointPMF p → (∀ a, ∃ q : ℚ, p a = q) →
      ∀ (μ ν : Fin d → ℝ) (lam : Fin (d * d) → ℝ), IsDistributionTriple p μ ν lam →
        ∃ m : ℕ, 0 < m ∧ ∃ (μ' ν' : Fin d → ℕ) (lam' : Fin (d * d) → ℕ),
          (∀ i, (μ' i : ℝ) = m * μ i) ∧ (∀ j, (ν' j : ℝ) = m * ν j) ∧
          (∀ l, (lam' l : ℝ) = m * lam l) ∧ hCoeff lam' μ' ν' ≠ 0) ∧
    (∀ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ → Antitone ν → Antitone lam →
      hCoeff lam μ ν ≠ 0 → 0 < ∑ l, lam l →
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧
          IsDistributionTriple p (fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ))
            (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)) (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ))) ∧
    {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧ IsDistributionTriple p t.1 t.2.1 t.2.2} =
      closure {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ ∧ Antitone ν ∧ Antitone lam ∧
          hCoeff lam μ ν ≠ 0 ∧ 0 < ∑ l, lam l ∧
          t = ((fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ)), (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)),
            (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ)))} := by
  refine ⟨fun p hp hr μ ν lam h => E39.part1 d p hp hr μ ν lam h,
    fun μ ν lam hμ hν hl hc hp => E39.part2 d μ ν lam hμ hν hl hc hp, ?_⟩
  set S := {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ ∧ Antitone ν ∧ Antitone lam ∧
          hCoeff lam μ ν ≠ 0 ∧ 0 < ∑ l, lam l ∧
          t = ((fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ)), (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)),
            (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ)))} with hS
  rw [E39.T_eq_image]
  have hcomp : IsCompact (E39.gmap d '' {p | IsJointPMF p}) :=
    (E39.pmf_compact d).image (E39.gmap_cont d)
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ : 0 < ε / (d + 1) := by positivity
    obtain ⟨q, hq, hrat, hdist⟩ := E39.rat_approx d p hp _ hδ
    obtain ⟨μ, ν, lam, h1, h2, h3, h4, h5, h6⟩ := E39.mem_S d q hq hrat
    refine ⟨E39.gmap d q, ⟨μ, ν, lam, h1, h2, h3, h4, h5, h6⟩, ?_⟩
    have := E39.gmap_lip d p q
    have h7 : (d + 1 : ℝ) * dist p q < ε := by
      rw [lt_div_iff₀ (by positivity)] at hdist
      linarith
    linarith
  · apply closure_minimal _ hcomp.isClosed
    rintro t ⟨μ, ν, lam, h1, h2, h3, h4, h5, rfl⟩
    obtain ⟨p, hp, hT⟩ := E39.part2 d μ ν lam h1 h2 h3 h4 h5
    exact ⟨p, hp, (E39.gmap_unique d p _ _ _ hT).symm⟩
