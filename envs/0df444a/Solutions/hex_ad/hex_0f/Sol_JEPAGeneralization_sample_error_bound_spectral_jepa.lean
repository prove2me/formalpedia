-- Prove2me | solution 1 for JEPAGeneralization.sample_error_bound_spectral_jepa
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:43:38.204132+00:00
-- url     : https://prove2.me/submissions/ebc426da-dbea-4881-906e-cc1cd8378c32

import Mathlib
import Definitions.hex_c3.hex_6b.Def_JEPAGeneralization_Basic

open Finset

namespace JEPAGeneralization

theorem _root_.solution {X A : Type*} [Fintype X] [Nonempty X] {k : ℕ}
    (hk : 1 ≤ k) (pX : X → ℝ) (w : X → X → A → ℝ) (hw : IsCoOccurrence pX w) (a : A)
    (F : Set (X → Fin k → ℝ)) (hF : F.Nonempty)
    (G : Set ((Fin k → ℝ) → A → Fin k → ℝ)) (hG : G.Nonempty) (κ : ℝ)
    (hFκ : ∀ f ∈ F, ∀ x i, |f x i| < κ) (hGκ : ∀ g ∈ G, ∀ y a' i, |g y a' i| < κ)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ sampleProb w a m (fun S => ∀ fh ∈ F, ∀ gh ∈ G,
      (∀ f ∈ F, ∀ g ∈ G, empRiskS fh gh a S ≤ empRiskS f g a S) →
        sJepaRisk pX w fh gh a - (⨅ p : F × G, sJepaRisk pX w p.1.1 p.2.1 a) ≤
          (32 * (k : ℝ) ^ 2 * κ ^ 3 + 32 * k * κ) * (radPred m F G a + radEnc m F) +
            (8 * (k : ℝ) * κ ^ 2 + 2 * (k : ℝ) ^ 2 * κ ^ 4) *
              (Real.sqrt (Real.log (2 / δ) / (2 * m : ℝ)) + δ)) := by
  classical
  have K : 0 < κ := by
    obtain ⟨f, hf⟩ := hF
    exact (abs_nonneg _).trans_lt (hFκ f hf (Classical.arbitrary X) ⟨0, by omega⟩)
  have hmarg : ∑ y, nextMarg w a y = 1 := by
    unfold nextMarg
    rw [Finset.sum_comm]
    simp only [hw.2.2.2.1, hw.2.1]
  have hprob : ∑ t : X × X × X, tupleProb w a t = 1 := by
    simp only [Fintype.sum_prod_type, tupleProb, ← Finset.mul_sum, hmarg, mul_one,
      hw.2.2.2.1, hw.2.1]
  have sampleMass : (∑ S : Fin m → X × X × X, ∏ i, tupleProb w a (S i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hprob]
  have shift (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) :
      sJepaRisk pX w f g a = frobSq (normCoOcc pX w a) + spectralLoss pX w f g a := by
    have ent (x y : X) : ((predMat pX f g a).transpose * encMat w f a) x y =
        Real.sqrt (pX x * nextMarg w a y) * dot (g (f x) a) (f y) := by
      rw [Real.sqrt_mul (hw.2.2.1 x).le]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, predMat, encMat, dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold sJepaRisk frobSq spectralLoss
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.sub_apply, ent]
    have pos : 0 < pX x * nextMarg w a y := mul_pos (hw.2.2.1 x) (hw.2.2.2.2 y a)
    set s := Real.sqrt (pX x * nextMarg w a y) with hs
    have hs2 : s ^ 2 = pX x * nextMarg w a y := Real.sq_sqrt pos.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 pos).ne'
    simp only [normCoOcc, coOccMat, ← hs]
    rw [← hs2]
    field_simp
    ring
  have erm (S : Fin m → X × X × X) (ε : ℝ)
      (hε : ∀ f ∈ F, ∀ g ∈ G, |spectralLoss pX w f g a - empRiskS f g a S| ≤ ε)
      (fh : X → Fin k → ℝ) (hf : fh ∈ F) (gh : (Fin k → ℝ) → A → Fin k → ℝ)
      (hg : gh ∈ G) (hmin : ∀ f ∈ F, ∀ g ∈ G, empRiskS fh gh a S ≤ empRiskS f g a S) :
      sJepaRisk pX w fh gh a - (⨅ t : F × G, sJepaRisk pX w t.1.1 t.2.1 a) ≤ 2*ε := by
    haveI : Nonempty (F × G) := ⟨(⟨fh,hf⟩,⟨gh,hg⟩)⟩
    suffices h : sJepaRisk pX w fh gh a - 2*ε ≤
        ⨅ t : F × G, sJepaRisk pX w t.1.1 t.2.1 a by linarith
    apply le_ciInf
    intro t
    rw [shift, shift]
    linarith [(abs_le.mp (hε fh hf gh hg)).2, (abs_le.mp (hε _ t.1.2 _ t.2.2)).1,
      hmin _ t.1.2 _ t.2.2]
  have dotBound (f : X → Fin k → ℝ) (hf : f ∈ F) (g : (Fin k → ℝ) → A → Fin k → ℝ)
      (hg : g ∈ G) (x y : X) : |dot (g (f x) a) (f y)| ≤ (k : ℝ)*κ^2 := by
    unfold dot
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin k, κ^2 := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, pow_two]
        exact mul_le_mul (hGκ g hg _ a i).le (hFκ f hf y i).le (abs_nonneg _) K.le
      _ = _ := by simp
  have lossRange (f : X → Fin k → ℝ) (hf : f ∈ F)
      (g : (Fin k → ℝ) → A → Fin k → ℝ) (hg : g ∈ G) (t : X × X × X) :
      -(2 * (k : ℝ) * κ^2) ≤ tupleLoss f g a t ∧
      tupleLoss f g a t ≤ ((k : ℝ)*κ^2)^2 + 2*(k : ℝ)*κ^2 := by
    have hp := abs_le.mp (dotBound f hf g hg t.1 t.2.1)
    have hn := abs_le.mp (dotBound f hf g hg t.1 t.2.2)
    unfold tupleLoss
    constructor
    · nlinarith [sq_nonneg (dot (g (f t.1) a) (f t.2.2))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hn.2) (by linarith [hn.1] :
          0 ≤ (k : ℝ)*κ^2 + dot (g (f t.1) a) (f t.2.2))]
  -- Replace one signed coordinate while conditioning on all other signs.
  have contractSign [Nonempty (F × G)] (r u v : F × G → ℝ)
      (hc : ∀ i j, |v i - v j| ≤ |u i - u j|)
      (bp : BddAbove (Set.range fun i => r i + u i))
      (bm : BddAbove (Set.range fun i => r i - u i)) :
      (⨆ i, r i + v i) + (⨆ i, r i - v i) ≤
        (⨆ i, r i + u i) + (⨆ i, r i - u i) := by
    let B := (⨆ i, r i + u i) + (⨆ i, r i - u i)
    have pair (i j : F × G) : r i + v i + (r j - v j) ≤ B := by
      have h := (le_abs_self (v i - v j)).trans (hc i j)
      dsimp [B]
      by_cases e : u j ≤ u i
      · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
        linarith [le_ciSup bp i, le_ciSup bm j]
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))] at h
        linarith [le_ciSup bp j, le_ciSup bm i]
    change _ ≤ B
    apply le_sub_iff_add_le.mp
    apply ciSup_le
    intro i
    apply le_sub_comm.mp
    apply ciSup_le
    intro j
    linarith [pair i j]
  let width := ((k : ℝ)*κ^2)^2 + 4*(k : ℝ)*κ^2
  have replaceLoss (f) (hf : f ∈ F) (g) (hg : g ∈ G)
      (S : Fin m → X × X × X) (i : Fin m) (t : X × X × X) :
      |empRiskS f g a (Function.update S i t) - empRiskS f g a S| ≤ width / m := by
    have e (j : Fin m) :
        tupleLoss f g a (Function.update S i t j) - tupleLoss f g a (S j) =
        if j = i then tupleLoss f g a t - tupleLoss f g a (S i) else 0 := by
      by_cases h : j = i <;> simp [h, Function.update]
    unfold empRiskS
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [e]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, abs_mul, one_div,
      abs_inv, div_eq_inv_mul, abs_one, mul_one, abs_of_nonneg (show 0 ≤ (m : ℝ) by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have p := lossRange f hf g hg t
    have q := lossRange f hf g hg (S i)
    dsimp [width]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have supChange [Nonempty (F × G)] (u v : F × G → ℝ) (c : ℝ)
      (hu : BddAbove (Set.range u)) (hv : BddAbove (Set.range v))
      (h : ∀ i, |u i - v i| ≤ c) : |(⨆ i, u i) - ⨆ i, v i| ≤ c := by
    have up : (⨆ i, u i) ≤ (⨆ i, v i) + c := ciSup_le fun i => by
      linarith [(abs_le.mp (h i)).2, le_ciSup hv i]
    have dn : (⨆ i, v i) ≤ (⨆ i, u i) + c := ciSup_le fun i => by
      linarith [(abs_le.mp (h i)).1, le_ciSup hu i]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have tupleMean (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) :
      ∑ t, tupleProb w a t * tupleLoss f g a t = spectralLoss pX w f g a := by
    let d (x y : X) := dot (g (f x) a) (f y)
    have row (x y : X) : (∑ z, w x y a * nextMarg w a z *
        (d x z ^ 2 - 2 * d x y)) =
        w x y a * (∑ z, nextMarg w a z * d x z ^ 2) - 2 * (w x y a * d x y) := by
      simp_rw [mul_sub, mul_assoc (w x y a) (nextMarg w a _), Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hmarg, one_mul]
      ring
    simp only [Fintype.sum_prod_type, tupleProb, tupleLoss]
    change (∑ x, ∑ y, ∑ z, w x y a * nextMarg w a z * (d x z ^ 2 - 2*d x y)) = _
    simp_rw [row, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.2.2.1, ← Finset.mul_sum]
    simp [spectralLoss, d, mul_assoc, ← Finset.mul_sum]
  let H := F × G
  haveI : Nonempty H := ⟨⟨⟨_, hF.choose_spec⟩, ⟨_, hG.choose_spec⟩⟩⟩
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let total (n : ℕ) (r : H → ℝ) (v : Fin n → H → ℝ) :=
    ∑ s : Fin n → Bool, ⨆ h, r h + ∑ i, sign (s i) * v i h
  have splitTotal (n : ℕ) (r : H → ℝ) (v : Fin (n+1) → H → ℝ) :
      total (n+1) r v = total n (fun h => r h + v 0 h) (fun i => v i.succ) +
        total n (fun h => r h - v 0 h) (fun i => v i.succ) := by
    unfold total
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp [Fin.consEquiv, Fin.sum_univ_succ, sign, ← add_assoc, sub_eq_add_neg]
  have contractTotal (n : ℕ) (r : H → ℝ) (u v : Fin n → H → ℝ)
      (C D : ℝ) (hr : ∀ h, |r h| ≤ D)
      (hu : ∀ i h, |u i h| ≤ C) (hv : ∀ i h, |v i h| ≤ C)
      (hc : ∀ i h j, |v i h - v i j| ≤ |u i h - u i j|) :
      total n r v ≤ total n r u := by
    induction n generalizing D r with
    | zero => simp [total]
    | succ n ih =>
      rw [splitTotal, splitTotal]
      let t := fun i : Fin n => u i.succ
      have first (b : ℝ) (hb : |b| = 1) :
          total n (fun h => r h + b*v 0 h) (fun i => v i.succ) ≤
            total n (fun h => r h + b*v 0 h) t := by
        apply ih (D := D+C)
        · intro h
          exact (abs_add_le ..).trans (add_le_add (hr h) (by simpa [abs_mul, hb] using hv 0 h))
        · exact fun i => hu i.succ
        · exact fun i => hv i.succ
        · exact fun i => hc i.succ
      have plus := first 1 (by simp)
      have minus := first (-1) (by simp)
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at plus minus
      apply (add_le_add plus minus).trans
      unfold total
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      let R := fun h => r h + ∑ i, sign (s i) * t i h
      have bound (h : H) : R h ≤ D + ∑ _ : Fin n, C := by
        apply add_le_add ((le_abs_self _).trans (hr h))
        apply Finset.sum_le_sum
        intro i _
        cases hs : s i <;> simp [sign] <;> linarith [(abs_le.mp (hu i.succ h)).1,
          (abs_le.mp (hu i.succ h)).2, show t i h = u i.succ h from rfl]
      have ep : BddAbove (Set.range fun h => R h + u 0 h) :=
        ⟨_, Set.forall_mem_range.mpr fun h => add_le_add (bound h) ((abs_le.mp (hu 0 h)).2)⟩
      have em : BddAbove (Set.range fun h => R h - u 0 h) :=
        ⟨(D + ∑ _ : Fin n, C) + C, Set.forall_mem_range.mpr fun h => by
          linarith [bound h, (abs_le.mp (hu 0 h)).1]⟩
      simpa only [R, t, sub_eq_add_neg, add_right_comm (r _) ] using
        contractSign R (u 0) (v 0) (hc 0) ep em
  have integrate (p : Fin m → (X × X × X) → ℝ) (hp : ∀ j, ∑ y, p j y = 1)
      (i : Fin m) (H : (X × X × X) → ℝ) :
      ∑ v : Fin m → (X × X × X), (∏ j, p j (v j)) * H (v i) = ∑ y, p i y * H y := by
    have e (v : Fin m → (X × X × X)) : (∏ j, p j (v j)) * H (v i) =
        ∏ j, (p j (v j) * (if j = i then H (v j) else 1)) := by
      rw [Finset.prod_mul_distrib]
      simp
    simp_rw [e]
    rw [← Fintype.prod_sum (fun (j : Fin m) (y : X × X × X) => p j y * (if j = i then H y else 1))]
    have q (j : Fin m) : (∑ y, p j y * (if j = i then H y else 1)) =
        if j = i then ∑ y, p i y * H y else 1 := by
      split_ifs with h
      · subst j; simp
      · simp [h, hp]
    simp_rw [q]
    simp
  have empMean (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) :
      ∑ S : Fin m → X × X × X, (∏ i, tupleProb w a (S i)) * empRiskS f g a S =
        spectralLoss pX w f g a := by
    unfold empRiskS
    simp_rw [mul_left_comm _ (1/(m:ℝ)), ← Finset.mul_sum]
    have inner : (∑ S : Fin m → X × X × X, (∏ i, tupleProb w a (S i)) *
        ∑ i, tupleLoss f g a (S i)) = ∑ _ : Fin m, spectralLoss pX w f g a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact (integrate (fun _ => tupleProb w a) (fun _ => hprob) i (tupleLoss f g a)).trans
        (tupleMean f g)
    rw [inner]
    simp [← mul_assoc, show (m:ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)]
  let score (v : Fin m → H → ℝ) (s : Fin m → Bool) (h : H) :=
    (1/(m:ℝ)) * ∑ i, sign (s i) * v i h
  let R (v : Fin m → H → ℝ) :=
    (1/2^m : ℝ) * ∑ s : Fin m → Bool, ⨆ h : H, score v s h
  let bd (v : Fin m → H → ℝ) := ∃ C : ℝ, ∀ i h, |v i h| ≤ C
  have sb {v} (b : bd v) (s) : BddAbove (Set.range (score v s)) := by
    obtain ⟨C,hC⟩ := b
    refine ⟨(1/(m:ℝ)) * ∑ _ : Fin m, C, Set.forall_mem_range.mpr fun h => ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    cases e : s i <;> simp [sign, e] <;> linarith [(abs_le.mp (hC i h)).1,(abs_le.mp (hC i h)).2]
  have sc (d : ℝ) (v : Fin m → H → ℝ) (s h) :
      score (fun i h => d*v i h) s h = d * score v s h := by
    simp only [score, mul_left_comm (sign _) d, ← Finset.mul_sum]
    ring
  have scaleR (d : ℝ) (hd : 0 ≤ d) (v) (bv : bd v) :
      R (fun i h => d*v i h) ≤ d * R v := by
    unfold R
    rw [mul_left_comm d, Finset.mul_sum _ _ d]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    apply ciSup_le
    intro h
    rw [sc]
    exact mul_le_mul_of_nonneg_left (le_ciSup (sb bv s) h) hd
  have convertR (v : Fin m → H → ℝ) :
      R v = (1/2^m : ℝ) * total m (fun _ => 0) (fun i h => (1/(m:ℝ))*v i h) := by
    simp only [R,total,score,zero_add,mul_left_comm (sign _) (1/(m:ℝ)), ← Finset.mul_sum]
  have lipR (u v : Fin m → H → ℝ) (bu : bd u) (bv : bd v) (d : ℝ) (hd : 0 ≤ d)
      (hc : ∀ i h j, |v i h - v i j| ≤ d * |u i h - u i j|) : R v ≤ d * R u := by
    apply le_trans _ (scaleR d hd u bu)
    rw [convertR, convertR]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨C,hC⟩ := bu
    obtain ⟨D,hD⟩ := bv
    let t : ℝ := 1/(m:ℝ)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    apply contractTotal (C := t * max (d*C) D) (D := 0)
    · simp
    · intro i h
      change |t*(d*u i h)| ≤ _
      rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hC i h) hd).trans (le_max_left ..)) ht
    · intro i h
      change |t*v i h| ≤ _
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left ((hD i h).trans (le_max_right ..)) ht
    · intro i h j
      simp only [← mul_sub, abs_mul,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (hc i h j) (abs_nonneg _)
  have addR (u v : Fin m → H → ℝ) (bu : bd u) (bv : bd v) :
      R (fun i h => u i h + v i h) ≤ R u + R v := by
    unfold R
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    apply ciSup_le
    intro h
    exact (show score (fun i h => u i h + v i h) s h = score u s h + score v s h by
      simp [score, mul_add, Finset.sum_add_distrib]).le.trans
      (add_le_add (le_ciSup (sb bu s) h) (le_ciSup (sb bv s) h))
  have sqLip (x y B : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
      |x^2-y^2| ≤ (2*B)*|x-y| := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (by linarith)) (abs_nonneg _)
  have prodR (u v : Fin m → H → ℝ) (hu : ∀ i h, |u i h| ≤ κ) (hv : ∀ i h, |v i h| ≤ κ) :
      R (fun i h => u i h*v i h) ≤ 2*κ*(R u + R v) := by
    let p := fun i h => u i h + v i h
    let q := fun i h => u i h - v i h
    have hp (i h) : |p i h| ≤ 2*κ := (abs_add_le ..).trans (by linarith [hu i h,hv i h])
    have hq (i h) : |q i h| ≤ 2*κ := (abs_sub ..).trans (by linarith [hu i h,hv i h])
    have nv : bd (fun i h => -v i h) := ⟨κ, fun i h => by simpa using hv i h⟩
    have negR : R (fun i h => -v i h) ≤ R v := by
      simpa using lipR v (fun i h => -v i h) ⟨κ,hv⟩ nv 1 zero_le_one
        (fun i h j => by rw [neg_sub_neg,abs_sub_comm]; simp)
    have plus := addR u v ⟨κ,hu⟩ ⟨κ,hv⟩
    have minus : R q ≤ R u + R v := by
      simpa [q,sub_eq_add_neg] using (addR u _ ⟨κ,hu⟩ nv).trans (add_le_add_right negR (R u))
    let P := fun i h => p i h ^ 2
    let Q := fun i h => -(q i h ^ 2)
    have sqbd (x : ℝ) (hx : |x| ≤ 2*κ) : |x^2| ≤ (2*κ)^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have bP : bd P := ⟨_,fun i h => sqbd _ (hp i h)⟩
    have bQ : bd Q := ⟨(2*κ)^2,fun i h => by simpa [Q] using sqbd _ (hq i h)⟩
    have RP := lipR p P ⟨_,hp⟩ bP (2*(2*κ)) (by positivity)
      (fun i h j => sqLip _ _ _ (hp i h) (hp i j))
    have RQ := lipR q Q ⟨_,hq⟩ bQ (2*(2*κ)) (by positivity)
      (fun i h j => by dsimp [Q]; rw [neg_sub_neg,abs_sub_comm]; exact sqLip _ _ _ (hq i h) (hq i j))
    have eq : (fun i h => u i h*v i h) = fun i h => (1/4:ℝ)*(P i h+Q i h) := by
      funext i h
      dsimp [P,Q,p,q]
      ring
    have both : bd (fun i h => P i h + Q i h) := by
      obtain ⟨x,hx⟩ := bP
      obtain ⟨y,hy⟩ := bQ
      exact ⟨x+y,fun i h => (abs_add_le ..).trans (add_le_add (hx i h) (hy i h))⟩
    rw [eq]
    apply (scaleR _ (by norm_num) _ both).trans
    have rp := mul_le_mul_of_nonneg_left plus (show 0 ≤ 2*(2*κ) by positivity)
    have rq := mul_le_mul_of_nonneg_left minus (show 0 ≤ 2*(2*κ) by positivity)
    change _ ≤ 2*(2*κ)*(R u+R v) at rp
    change 2*(2*κ)*R p ≤ _ at rp
    linarith [addR P Q bP bQ]
  have coordR (T : Set (X → ℝ)) (c : H → T) (z : Fin m → X)
      (ht : ∀ φ : T, ∀ x, |φ.1 x| ≤ κ) :
      R (fun i h => (c h).1 (z i)) ≤ worstRad m T := by
    apply le_trans _ (le_ciSup (Set.finite_range (empRad m T)).bddAbove z)
    unfold R empRad
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro s _
    let val := fun φ : T => (1/(m:ℝ)) * ∑ i, sign (s i) * φ.1 (z i)
    have bval : BddAbove (Set.range val) := by
      refine ⟨(1/(m:ℝ)) * ∑ _ : Fin m, κ, Set.forall_mem_range.mpr fun φ => ?_⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      cases e : s i <;> simp [sign,e] <;> linarith [(abs_le.mp (ht φ (z i))).1,(abs_le.mp (ht φ (z i))).2]
    apply ciSup_le
    intro h
    exact le_ciSup bval (c h)
  let pred (x : X) (h : H) := h.2.1 (h.1.1 x) a
  let enc (x : X) (h : H) := h.1.1 x
  have pr (l : Fin k) (z : Fin m → X) :
      R (fun i h => pred (z i) h l) ≤ radPred m F G a := by
    apply le_trans _ (le_ciSup (Set.finite_range (fun l => worstRad m (predCoord F G a l))).bddAbove l)
    apply coordR (predCoord F G a l) (fun h => ⟨_,h.1.1,h.1.2,h.2.1,h.2.2,rfl⟩) z
    intro φ x
    obtain ⟨f,hf,g,hg,e⟩ := φ.2
    simpa [e] using (hGκ g hg (f x) a l).le
  have er (l : Fin k) (z : Fin m → X) :
      R (fun i h => enc (z i) h l) ≤ radEnc m F := by
    apply le_trans _ (le_ciSup (Set.finite_range (fun l => worstRad m (encCoord F l))).bddAbove l)
    apply coordR (encCoord F l) (fun h => ⟨_,h.1.1,h.1.2,rfl⟩) z
    intro φ x
    obtain ⟨f,hf,e⟩ := φ.2
    simpa [e] using (hFκ f hf x l).le
  let comp := radPred m F G a + radEnc m F
  have dotR (z y : Fin m → X) :
      R (fun i h => dot (pred (z i) h) (enc (y i) h)) ≤
        (k:ℝ)*(2*κ*comp) := by
    let v := fun (l : Fin k) (i : Fin m) (h : H) => pred (z i) h l * enc (y i) h l
    have bounds (l i h) : |v l i h| ≤ κ^2 := by
      rw [show v l i h = _ * _ from rfl,abs_mul,pow_two]
      exact mul_le_mul (hGκ _ h.2.2 _ a l).le (hFκ _ h.1.2 _ l).le (abs_nonneg _) K.le
    have each (l : Fin k) : R (v l) ≤ 2*κ*comp :=
      (prodR _ _ (fun i h => (hGκ _ h.2.2 _ a l).le) (fun i h => (hFκ _ h.1.2 _ l).le)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (pr l z) (er l y)) (by positivity))
    have sumR (s : Finset (Fin k)) : R (fun i h => ∑ l ∈ s, v l i h) ≤ ∑ l ∈ s, R (v l) := by
      induction s using Finset.induction_on with
      | empty => simp [R,score]
      | insert l s hl ih =>
        simp only [Finset.sum_insert hl]
        apply (addR _ _ ⟨_,bounds l⟩ _).trans (add_le_add_right ih _)
        exact ⟨∑ _ ∈ s, κ^2,fun i h => (Finset.abs_sum_le_sum_abs ..).trans
          (Finset.sum_le_sum fun j _ => bounds j i h)⟩
    exact (sumR Finset.univ).trans ((Finset.sum_le_sum fun j _ => each j).trans_eq (by simp))
  have comp0 : 0 ≤ comp := by
    let l : Fin k := ⟨0,by omega⟩
    let z : Fin m → X := fun _ => Classical.arbitrary X
    have nn (u : Fin m → H → ℝ) (bu : bd u) : 0 ≤ R u := by
      have h := lipR u (fun _ _ => 0) bu ⟨0,by simp⟩ 1 zero_le_one (by simp)
      simpa [R,score] using h
    exact add_nonneg ((nn _ ⟨κ, fun i h => (hGκ _ h.2.2 _ a l).le⟩).trans (pr l z))
      ((nn _ ⟨κ, fun i h => (hFκ _ h.1.2 _ l).le⟩).trans (er l z))
  let b := (k:ℝ)*κ^2
  let loss := fun (S : Fin m → X × X × X) i (h : H) => tupleLoss h.1.1 h.2.1 a (S i)
  let L := (8*(k:ℝ)^2*κ^3+8*k*κ)*comp
  have lossR (S : Fin m → X × X × X) : R (loss S) ≤ L := by
    let d := fun (y : Fin m → X) i h => dot (pred (S i).1 h) (enc (y i) h)
    let pos := fun i => d (fun j => (S j).2.1) i
    let neg := fun i => d (fun j => (S j).2.2) i
    have dd (y i) (h : H) : |d y i h| ≤ b := dotBound _ h.1.2 _ h.2.2 _ _
    have posb (i h) : |pos i h| ≤ b := dd (fun j => (S j).2.1) i h
    have negb (i h) : |neg i h| ≤ b := dd (fun j => (S j).2.2) i h
    have sqb : bd (fun i h => neg i h ^ 2) :=
      ⟨b^2,fun i h => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (negb i h) _⟩
    have linb : bd (fun i h => -(2*pos i h)) :=
      ⟨2*b, fun i h => by
        rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (posb i h) (by norm_num)⟩
    have sq := lipR neg _ ⟨b,negb⟩ sqb (2*b) (by dsimp [b]; positivity)
      (fun i h j => sqLip _ _ _ (negb i h) (negb i j))
    have lin := lipR pos _ ⟨b,posb⟩ linb 2 (by norm_num)
      (fun i h j => by rw [neg_sub_neg,← mul_sub,abs_mul,abs_sub_comm (pos i j)]; norm_num)
    have h := (addR _ _ sqb linb).trans (add_le_add sq lin)
    change R (fun i h => neg i h^2 + -(2*pos i h)) ≤ L
    apply h.trans
    have dp : R pos ≤ (k:ℝ)*(2*κ*comp) := dotR (fun i => (S i).1) (fun i => (S i).2.1)
    have dn : R neg ≤ (k:ℝ)*(2*κ*comp) := dotR (fun i => (S i).1) (fun i => (S i).2.2)
    apply (add_le_add (mul_le_mul_of_nonneg_left dn (by dsimp [b]; positivity))
      (mul_le_mul_of_nonneg_left dp (by norm_num : (0:ℝ) ≤ 2))).trans
    dsimp only [L,b]
    nlinarith [show 0 ≤ (k:ℝ)^2*κ^3*comp by positivity,
      show 0 ≤ (k:ℝ)*κ*comp by positivity]
  let Z := X × X × X
  let Smp := Fin m → Z
  let mass (S : Smp) := ∏ i, tupleProb w a (S i)
  let E (f : Smp → ℝ) := ∑ S, mass S * f S
  have mp (S : Smp) : 0 ≤ mass S := Finset.prod_nonneg fun i _ =>
    mul_nonneg (hw.1 _ _ _) (hw.2.2.2.2 _ a).le
  have monoE {f g : Smp → ℝ} (h : ∀ S, f S ≤ g S) : E f ≤ E g :=
    Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (mp S)
  have constE (c : ℝ) : E (fun _ => c) = c := by
    unfold E
    rw [← Finset.sum_mul,show (∑ S : Smp, mass S) = 1 from sampleMass,one_mul]
  let val (S : Smp) (h : H) := empRiskS h.1.1 h.2.1 a S
  let pop (h : H) := spectralLoss pX w h.1.1 h.2.1 a
  have bl (S : Smp) : ∀ i h, |loss S i h| ≤ b^2+2*b := by
    intro i h
    have e := lossRange _ h.1.2 _ h.2.2 (S i)
    dsimp only [b,loss]
    apply abs_le.mpr
    constructor <;> nlinarith [e.1,e.2,sq_nonneg ((k:ℝ)*κ^2)]
  have massSwap (s : Fin m → Bool) (S T : Smp) :
      mass (fun i => if s i then S i else T i) * mass (fun i => if s i then T i else S i) =
        mass S * mass T := by
    simp only [mass,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by cases e : s i <;> simp [e,mul_comm]
  let mix (s : Fin m → Bool) (S T : Smp) : Smp := fun i => if s i then S i else T i
  have swapE (s : Fin m → Bool) (U : Smp → Smp → ℝ) :
      E (fun S => E (fun T => U (mix s S T) (mix s T S))) = E (fun S => E (U S)) := by
    let swap : Smp × Smp → Smp × Smp := fun p => (mix s p.1 p.2,mix s p.2 p.1)
    have inv : Function.Involutive swap := by
      intro p
      apply Prod.ext <;> funext i <;> cases e : s i <;> simp [swap,mix,e]
    let eqv : Smp × Smp ≃ Smp × Smp := ⟨swap,swap,inv,inv⟩
    have e := eqv.sum_comp (fun p => mass p.1 * mass p.2 * U p.1 p.2)
    simp only [Fintype.sum_prod_type] at e
    change (∑ S : Smp, ∑ T : Smp, mass (mix s S T) * mass (mix s T S) *
      U (mix s S T) (mix s T S)) = _ at e
    simp_rw [show ∀ S T, mass (mix s S T) * mass (mix s T S) = mass S * mass T from massSwap s] at e
    simpa only [E, Finset.mul_sum,mul_assoc] using e
  have bv (S : Smp) (h : H) : |val S h| ≤ (1/(m:ℝ))*∑ _ : Fin m, (b^2+2*b) := by
    unfold val empRiskS
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ))]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i _ => bl S i h)) (by positivity)
  let C := (1/(m:ℝ))*∑ _ : Fin m, (b^2+2*b)
  have symm (d : ℝ) (hd : |d| = 1) :
      E (fun S => ⨆ h : H, d*(pop h-val S h)) ≤ 2*L := by
    let U := fun (S T : Smp) => ⨆ h : H, d*(val T h-val S h)
    have bu (S T : Smp) : BddAbove (Set.range fun h : H => d*(val T h-val S h)) := by
      refine ⟨C+C,Set.forall_mem_range.mpr fun h => (le_abs_self _).trans ?_⟩
      rw [abs_mul,hd,one_mul]
      exact (abs_sub ..).trans (add_le_add (bv T h) (bv S h))
    have ghost (S : Smp) : (⨆ h : H, d*(pop h-val S h)) ≤ E (U S) := by
      apply ciSup_le
      intro h
      have e : E (fun T => d*(val T h-val S h)) = d*(pop h-val S h) := by
        simp only [E,mul_sub,mul_left_comm _ d,Finset.sum_sub_distrib,← Finset.mul_sum,
          ← Finset.sum_mul]
        change d*(∑ T : Smp, mass T * val T h) - d*((∑ T : Smp, mass T)*val S h) = _
        rw [show (∑ T : Smp, mass T) = 1 from sampleMass,one_mul,show (∑ T : Smp, mass T * val T h) = pop h from empMean _ _]
      rw [← e]
      exact monoE fun T => le_ciSup (bu S T) h
    apply (monoE ghost).trans
    let V := fun (s : Fin m → Bool) (S T : Smp) => U (mix s S T) (mix s T S)
    have flipScore (s : Fin m → Bool) (S T : Smp) (h : H) :
        d*(val (mix s T S) h - val (mix s S T) h) =
        score (fun i h => d*loss T i h) s h + score (fun i h => -d*loss S i h) s h := by
      change d*((1/(m:ℝ))*(∑ i, loss (mix s T S) i h) - (1/(m:ℝ))*(∑ i, loss (mix s S T) i h)) = _
      unfold score
      rw [← mul_sub, mul_left_comm d, ← mul_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum _ _ d]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      cases e : s i <;> simp [mix,sign,e,loss] <;> ring
    have br (c : ℝ) (hc : |c| = 1) (S : Smp) : bd (fun i h => c*loss S i h) :=
      ⟨_,fun i h => by rw [abs_mul,hc,one_mul]; exact bl S i h⟩
    have scaled (c : ℝ) (hc : |c| = 1) (S : Smp) : R (fun i h => c*loss S i h) ≤ L := by
      apply le_trans _ (lossR S)
      simpa using lipR (loss S) _ ⟨_,bl S⟩ (br c hc S) 1 zero_le_one
        (fun i h j => by rw [← mul_sub,abs_mul,hc])
    have nd : |-d| = 1 := by simpa using hd
    have paired (S T : Smp) : (1/2^m:ℝ)*∑ s, V s S T ≤ 2*L := by
      apply le_trans _ (show R (fun i h => d*loss T i h) + R (fun i h => -d*loss S i h) ≤ 2*L by
        linarith [scaled d hd T,scaled (-d) nd S])
      unfold R
      rw [← mul_add,← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      apply ciSup_le
      intro h
      rw [flipScore]
      exact add_le_add (le_ciSup (sb (br d hd T) s) h) (le_ciSup (sb (br (-d) nd S) s) h)
    have commute (f : (Fin m → Bool) → Smp → ℝ) :
        E (fun S => (1/2^m:ℝ)*∑ s, f s S) = (1/2^m:ℝ)*∑ s, E (f s) := by
      simp only [E,mul_left_comm (mass _) (1/2^m:ℝ),← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    have avg : E (fun S => E (fun T => (1/2^m:ℝ)*∑ s, V s S T)) =
        E (fun S => E (U S)) := by
      simp_rw [commute]
      simp only [V,swapE, Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [← avg,← constE (2*L)]
    apply monoE
    intro S
    rw [← constE (2*L)]
    exact monoE (paired S)
  have bp (h : H) : |pop h| ≤ C := by
    rw [← show E (fun S => val S h) = pop h from empMean _ _]
    apply abs_le.mpr
    constructor
    · rw [← constE (-C)]
      exact monoE fun S => (abs_le.mp (bv S h)).1
    · rw [← constE C]
      exact monoE fun S => (abs_le.mp (bv S h)).2
  let dev (d : ℝ) (S : Smp) := ⨆ h : H, d*(pop h-val S h)
  have bdev (d : ℝ) (S : Smp) : BddAbove (Set.range fun h : H => d*(pop h-val S h)) :=
    ⟨|d| *(C+C),Set.forall_mem_range.mpr fun h => (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (bp h) (bv S h))) (abs_nonneg _))⟩
  let D := fun S => dev 1 S + dev (-1) S
  have ED : E D ≤ 4*L := by
    have e : E D = E (dev 1) + E (dev (-1)) := by simp only [E,D,mul_add,Finset.sum_add_distrib]
    rw [e]
    linarith [show E (dev 1) ≤ 2*L from symm 1 (by norm_num),
      show E (dev (-1)) ≤ 2*L from symm (-1) (by norm_num)]
  have changeD (S : Smp) (i : Fin m) (z : Z) : |D S - D (Function.update S i z)| ≤ 2*width/m := by
    let T := Function.update S i z
    have step (d : ℝ) (hd : |d| = 1) : |dev d S-dev d T| ≤ width/m := by
      apply supChange _ _ _ (bdev d S) (bdev d T)
      intro h
      rw [← mul_sub,abs_mul,hd,one_mul,sub_sub_sub_cancel_left]
      exact replaceLoss _ h.1.2 _ h.2.2 S i z
    change |dev 1 S + dev (-1) S - (dev 1 T + dev (-1) T)| ≤ _
    rw [show dev 1 S + dev (-1) S - (dev 1 T + dev (-1) T) =
      (dev 1 S-dev 1 T)+(dev (-1) S-dev (-1) T) by ring]
    exact (abs_add_le ..).trans ((add_le_add (step 1 (by simp)) (step (-1) (by simp))).trans_eq (by ring))
  have EDerm (S : Smp) (fh) (hf : fh ∈ F) (gh) (hg : gh ∈ G)
      (hmin : ∀ f ∈ F, ∀ g ∈ G, empRiskS fh gh a S ≤ empRiskS f g a S) :
      sJepaRisk pX w fh gh a - (⨅ t : H, sJepaRisk pX w t.1.1 t.2.1 a) ≤ D S := by
    apply sub_le_comm.mp
    apply le_ciInf
    intro t
    let h : H := (⟨fh,hf⟩,⟨gh,hg⟩)
    have hu : 1*(pop h-val S h) ≤ dev 1 S := le_ciSup (bdev 1 S) h
    have hl : (-1)*(pop t-val S t) ≤ dev (-1) S := le_ciSup (bdev (-1) S) t
    dsimp only [pop,val,h] at hu hl
    dsimp only [D]
    rw [shift,shift]
    linarith [hmin _ t.1.2 _ t.2.2]
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have pn (z : Z) : 0 ≤ tupleProb w a z := mul_nonneg (hw.1 _ _ _) (hw.2.2.2.2 _ a).le
  let pm : PMF Z := PMF.ofFintype (fun z => ENNReal.ofReal (tupleProb w a z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pn i),hprob,ENNReal.ofReal_one])
  let μ := pm.toMeasure
  let ν := MeasureTheory.Measure.pi (fun _ : Fin m => μ)
  have atom (S : Smp) : ν.real {S} = mass S := by
    change ((MeasureTheory.Measure.pi (fun _ : Fin m => μ)) {S}).toReal = _
    rw [MeasureTheory.Measure.pi_singleton (fun _ : Fin m => μ) S,ENNReal.toReal_prod]
    unfold mass
    apply Finset.prod_congr rfl
    intro i _
    rw [show μ {S i} = pm (S i) from pm.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (pn _)
  have integ (f : Smp → ℝ) : ∫ S, f S ∂ν = E f := by
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp only [atom,smul_eq_mul,E]
    first | rfl | congr 1 <;> ext <;> simp
  have prob (U : Set Smp) : ν.real U = sampleProb w a m (fun S => S ∈ U) := by
    rw [← MeasureTheory.integral_indicator_one (μ := ν) (MeasurableSet.of_discrete),integ]
    simp [E,sampleProb,Set.indicator,mass, mul_ite]
    first | rfl | congr 1 <;> ext <;> simp
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have wk : 0 < width := by dsimp [width]; positivity
  let t := Real.sqrt (Real.log (2/δ)/(2*m:ℝ))
  have logpos : 0 ≤ Real.log (2/δ) := Real.log_nonneg ((le_div_iff₀ hδ0).mpr (by linarith))
  have tsq : t^2 = Real.log (2/δ)/(2*m:ℝ) := Real.sq_sqrt (div_nonneg logpos (by positivity))
  let ε := 2*width*t
  let p := tupleProb w a
  let av (n : ℕ) (f : (Fin n → Z) → ℝ) := ∑ S, (∏ i, p (S i))*f S
  have av1 (n : ℕ) : (∑ S : Fin n → Z, ∏ i, p (S i)) = 1 := by
    rw [← Fintype.prod_sum]
    rw [show (∑ z : Z, p z) = 1 from hprob]
    simp
  have splitAv (n : ℕ) (f : (Fin (n+1) → Z) → ℝ) :
      av (n+1) f = ∑ z, p z * av n (fun S => f (Fin.cons z S)) := by
    unfold av
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Z)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv,Fin.prod_univ_succ,Finset.mul_sum,mul_assoc]
    first | rfl | congr 1 <;> ext <;> simp
  have oneInt (f : Z → ℝ) : ∫ z, f z ∂μ = ∑ z, p z*f z := by
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro z _
    change (μ {z}).toReal * f z = _
    rw [pm.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [show pm z = ENNReal.ofReal (p z) from rfl,ENNReal.toReal_ofReal (pn _)]
  let c := 2*width/(m:ℝ)
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have oneMoment (g : Z → ℝ) (hg : ∀ x y, g x ≤ g y+c) (t : ℝ) :
      ∑ z, p z*Real.exp (t*g z) ≤ Real.exp (t*(∑ z, p z*g z)+c^2*t^2/8) := by
    let lo := ⨅ z, g z
    have hb : ∀ z, g z ∈ Set.Icc lo (lo+c) := by
      intro z
      refine ⟨ciInf_le (Set.finite_range g).bddBelow z,?_⟩
      apply sub_le_iff_le_add.mp
      exact le_ciInf fun y => by linarith [hg z y]
    have subg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
      Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall hb)
    have mg := subg.mgf_le t
    unfold ProbabilityTheory.mgf at mg
    simp only [oneInt,add_sub_cancel_left,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,
      coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg c0] at mg
    let M := ∑ z, p z*g z
    calc
      _ = Real.exp (t*M) * ∑ z, p z*Real.exp (t*(g z-M)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [mul_left_comm,← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (t*M) * Real.exp ((c/2)^2*t^2/2) :=
        mul_le_mul_of_nonneg_left mg (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [M]; ring
  have tensor (n : ℕ) (f : (Fin n → Z) → ℝ)
      (hf : ∀ S i z, |f S - f (Function.update S i z)| ≤ c) (t : ℝ) :
      av n (fun S => Real.exp (t*f S)) ≤ Real.exp (t*av n f + n*(c^2*t^2/8)) := by
    induction n with
    | zero => simp [av]
    | succ n ih =>
      let g := fun z => av n (fun S => f (Fin.cons z S))
      have osc (x y : Z) : g x ≤ g y+c := by
        have hh (S : Fin n → Z) : f (Fin.cons x S) ≤ f (Fin.cons y S)+c := by
          have h := hf (Fin.cons x S) 0 y
          rw [Fin.update_cons_zero] at h
          linarith [(abs_le.mp h).2]
        calc
          _ ≤ av n (fun S => f (Fin.cons y S)+c) :=
            Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hh S) (Finset.prod_nonneg fun i _ => pn _)
          _ = _ := by simp only [g,av,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,av1,one_mul]
      let V := c^2*t^2/8
      have each (z : Z) : av n (fun S => Real.exp (t*f (Fin.cons z S))) ≤
          Real.exp (t*g z+n*V) := by
        apply ih
        intro S i y
        simpa only [Fin.cons_update] using hf (Fin.cons z S) i.succ y
      rw [splitAv,splitAv]
      calc
        _ ≤ ∑ z, p z*Real.exp (t*g z+n*V) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (each z) (pn z)
        _ = (∑ z, p z*Real.exp (t*g z))*Real.exp (n*V) := by
          simp only [Real.exp_add,← mul_assoc,Finset.sum_mul]
        _ ≤ Real.exp (t*(∑ z, p z*g z)+V)*Real.exp (n*V) :=
          mul_le_mul_of_nonneg_right (oneMoment g osc t) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [V,g]; push_cast; ring
  have subg : ProbabilityTheory.HasSubgaussianMGF (fun S => D S-E D)
      (⟨(m:ℝ)*c^2/4,by positivity⟩ : NNReal) ν := by
    constructor
    · exact fun _ => MeasureTheory.Integrable.of_finite
    · intro t
      rw [ProbabilityTheory.mgf,integ]
      change (∑ S, mass S * Real.exp (t*(D S-E D))) ≤ Real.exp (((m:ℝ)*c^2/4)*t^2/2)
      simp only [mul_sub,Real.exp_sub,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
      have v := mul_le_mul_of_nonneg_right (tensor m D changeD t) (inv_nonneg.mpr (Real.exp_pos (t*E D)).le)
      apply v.trans
      rw [← Real.exp_neg,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change t*E D + (m:ℝ)*(c^2*t^2/8) + -(t*E D) ≤ _
      ring_nf
      exact le_rfl
  have mc := subg.measure_ge_le (ε := ε) (by dsimp [ε,t]; positivity)
  have event : {S : Smp | ε ≤ D S-E D} = {S | E D+ε ≤ D S} :=
    Set.ext fun _ => by simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [event] at mc
  change ν.real {S : Smp | E D+ε ≤ D S} ≤ Real.exp (-ε^2/(2*((m:ℝ)*c^2/4))) at mc
  have ex : -ε^2/(2*((m:ℝ)*c^2/4)) = -Real.log (2/δ) := by
    dsimp only [ε,c]
    rw [mul_pow,tsq]
    field_simp
    <;> ring
  rw [ex,Real.exp_neg,Real.exp_log (by positivity)] at mc
  let good : Set Smp := {S | E D + ε ≤ D S}ᶜ
  have hg : 1-δ ≤ ν.real good := by
    rw [show ν.real good = 1-ν.real {S | E D + ε ≤ D S} from
      MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    have eq : (2/δ)⁻¹ = δ/2 := inv_div _ _
    rw [eq] at mc
    linarith
  apply hg.trans
  rw [prob]
  unfold sampleProb
  apply Finset.sum_le_sum
  intro S _
  split_ifs with hs hall hall
  · rfl
  · exfalso
    apply hall
    intro fh hf gh hg hmin
    have hs' : D S < E D+ε := lt_of_not_ge hs
    apply (EDerm S fh hf gh hg hmin).trans
    apply (hs'.le.trans (add_le_add_left ED ε)).trans
    dsimp only [L,comp,ε,t,width]
    have extra : 0 ≤ (8*(k:ℝ)*κ^2+2*(k:ℝ)^2*κ^4)*δ := by positivity
    linarith only [extra]
  · exact mp S
  · rfl

end JEPAGeneralization
