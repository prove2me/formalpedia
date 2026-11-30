-- Prove2me | solution 1 for SpectralContrastive.probe_error_eigen_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:55:51.635547+00:00
-- url     : https://prove2.me/submissions/3e47d3eb-dbf6-4c46-94e0-38d10c4802b9

import Mathlib
import Definitions.hex_3f.hex_c7.Def_SpectralContrastive_Basic

open Matrix

namespace SpectralContrastive

theorem _root_.solution {Xbar X : Type*} [Fintype Xbar] [Fintype X] [DecidableEq X]
    {k r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) (y : Xbar → Fin r)
    (hk : 1 ≤ k) (hkN : k + 1 ≤ Fintype.card X)
    (hl : 0 < lapEig (augWeight P A) (k + 1)) (hlk : lapEig (augWeight P A) k < 1)
    (f : X → Fin k → ℝ) (hf : ∀ f' : X → Fin k → ℝ, scLoss P A f ≤ scLoss P A f')
    (yhat : X → Fin r) :
    ∃ B : Matrix (Fin k) (Fin r) ℝ,
      frobNorm B ≤ 1 / (1 - lapEig (augWeight P A) k) ∧
      probeSqLoss P A y f B ≤
        2 * cutWeight (augWeight P A) yhat / lapEig (augWeight P A) (k + 1) +
          4 * labelDisagree P A y yhat ∧
      ∀ g : X → Fin r, IsProbePred f B g →
        labelDisagree P A y g ≤
          4 * cutWeight (augWeight P A) yhat / lapEig (augWeight P A) (k + 1) +
            8 * labelDisagree P A y yhat := by
  classical
  have rounding (B : Matrix (Fin k) (Fin r) ℝ) (g : X → Fin r) (hg : IsProbePred f B g) :
      labelDisagree P A y g ≤ 2 * probeSqLoss P A y f B := by
    unfold labelDisagree probeSqLoss
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro xb _
    rw [mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (hM.1 xb)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (hM.2.2.1 xb x)
    let e := fun c : Fin r => ((if c = y xb then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2
    change (if g x ≠ y xb then (1:ℝ) else 0) ≤ 2 * ∑ c, e c
    by_cases h : g x = y xb
    · simp only [h, ne_self_iff_false, if_false]
      dsimp [e]
      positivity
    · rw [if_pos h]
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := e)
        (Finset.subset_univ ({g x, y xb} : Finset (Fin r))) (fun i _ _ => sq_nonneg _)
      simp [e, h] at hh
      have hscore := hg x (y xb)
      nlinarith [sq_nonneg (Matrix.vecMul (f x) B (g x) - 1/2),
        sq_nonneg (Matrix.vecMul (f x) B (y xb) - 1/2)]
  suffices h : ∃ B : Matrix (Fin k) (Fin r) ℝ,
      frobNorm B ≤ 1 / (1 - lapEig (augWeight P A) k) ∧
      probeSqLoss P A y f B ≤ 2 * cutWeight (augWeight P A) yhat / lapEig (augWeight P A) (k+1) + 4 * labelDisagree P A y yhat by
    obtain ⟨B, hn, he⟩ := h
    refine ⟨B, hn, he, fun g hg => ?_⟩
    calc
      _ ≤ 2 * probeSqLoss P A y f B := rounding B g hg
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hzloss : probeSqLoss P A y f 0 = 1 := by
    simp [probeSqLoss, hM.2.2.2.1, hM.2.1]
  by_cases hbig : 1 ≤ 2 * cutWeight (augWeight P A) yhat / lapEig (augWeight P A) (k+1) + 4 * labelDisagree P A y yhat
  · exact ⟨0, by simpa only [frobNorm, Matrix.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero] using (div_nonneg (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr hlk.le)), hzloss.le.trans hbig⟩
  · let w := augWeight P A
    let d := degree w
    have hd (x : X) : d x = ∑ b, P b * A b x := by
      unfold d degree w augWeight
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hM.2.2.2.1, mul_one]
    have dpos (x : X) : 0 < d x := by
      obtain ⟨b, hb, ha⟩ := hM.2.2.2.2 x
      rw [hd]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hM.1 i) (hM.2.2.1 i x))
        ⟨b, Finset.mem_univ _, mul_pos hb ha⟩
    let scaled (g : X → Fin k → ℝ) (x : X) (i : Fin k) := Real.sqrt (d x) * g x i
    have reorder (t : Xbar → X → X → ℝ) :
        (∑ b, ∑ x, ∑ z, t b x z) = ∑ x, ∑ z, ∑ b, t b x z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    have identity (g : X → Fin k → ℝ) :
        mfLoss w (scaled g) = (∑ x, ∑ z, normAdj w x z ^ 2) + scLoss P A g := by
      let u (x z : X) := ∑ i, g x i * g z i
      have posTerm : (∑ b, P b * ∑ x, ∑ z, A b x * A b z * u x z) =
          ∑ x, ∑ z, w x z * u x z := by
        simp_rw [Finset.mul_sum]
        rw [reorder]
        simp [w, augWeight, Finset.sum_mul, mul_assoc]
      have negTerm : (∑ b, ∑ c, P b * P c * ∑ x, ∑ z, A b x * A c z * u x z ^ 2) =
          ∑ x, ∑ z, d x * d z * u x z ^ 2 := by
        simp_rw [Finset.mul_sum]
        simp_rw [reorder]
        simp [hd, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      unfold mfLoss scLoss
      change _ = _ + (-2 * (∑ b, P b * ∑ x, ∑ z, A b x * A b z * u x z) + _)
      rw [posTerm, negTerm]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      have hprod : (∑ i, scaled g x i * scaled g z i) = Real.sqrt (d x) * Real.sqrt (d z) * u x z := by
        unfold u
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by dsimp [scaled]; ring)
      rw [hprod]
      unfold normAdj
      change (w x z / Real.sqrt (d x * d z) - _) ^ 2 = _
      rw [Real.sqrt_mul (dpos x).le]
      field_simp [Real.sqrt_ne_zero'.mpr (dpos x), Real.sqrt_ne_zero'.mpr (dpos z)]
      ring_nf
      simp [Real.sq_sqrt (dpos x).le, Real.sq_sqrt (dpos z).le]
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul, Real.sq_sqrt (dpos x).le, Real.sq_sqrt (dpos z).le]
      ring
    have optimal (G : X → Fin k → ℝ) : mfLoss w (scaled f) ≤ mfLoss w G := by
      let g (x : X) (i : Fin k) := G x i / Real.sqrt (d x)
      have he : scaled g = G := by
        funext x i
        dsimp [scaled, g]
        field_simp [Real.sqrt_ne_zero'.mpr (dpos x)]
      rw [← he, identity, identity]
      linarith only [hf g]
    let C : Matrix X Xbar ℝ := fun x b => Real.sqrt (P b) * A b x / Real.sqrt (d x)
    have gram : normAdj w = C * Cᴴ := by
      ext x z
      change (∑ b, P b * A b x * A b z) / Real.sqrt (d x * d z) = _
      rw [Real.sqrt_mul (dpos x).le, Finset.sum_div, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro b _
      change _ = (Real.sqrt (P b) * A b x / Real.sqrt (d x)) * (Real.sqrt (P b) * A b z / Real.sqrt (d z))
      field_simp [Real.sqrt_ne_zero'.mpr (dpos x), Real.sqrt_ne_zero'.mpr (dpos z)]
      nlinarith only [congrArg (fun t : ℝ => t * A b x * A b z) (Real.sq_sqrt (hM.1 b))]
    have psd : (normAdj w).PosSemidef := gram ▸ Matrix.posSemidef_self_mul_conjTranspose C
    have hL : (normLap w).IsHermitian := Matrix.isHermitian_one.sub psd.isHermitian
    let roots := (normLap w).charpoly.roots
    have hdsc : roots.sort (· ≥ ·) = List.ofFn hL.eigenvalues₀ := by
      simpa [roots] using hL.sort_roots_charpoly_eq_eigenvalues₀
    have hr : roots.sort (· ≤ ·) = (roots.sort (· ≥ ·)).reverse := by
      have hp : (roots.sort (· ≤ ·)).Perm (roots.sort (· ≥ ·)).reverse :=
        Multiset.coe_eq_coe.mp (by simp)
      apply hp.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _)
      simpa [List.pairwise_reverse] using Multiset.pairwise_sort roots (· ≥ ·)
    have eigAt (s : ℕ) (hs : 1 ≤ s) (hsN : s ≤ Fintype.card X) :
        lapEig w s = hL.eigenvalues₀ ⟨Fintype.card X - s, by omega⟩ := by
      change (roots.sort (· ≤ ·)).getD (s - 1) 0 = _
      rw [hr, hdsc, List.getD_eq_getElem?_getD]
      simp [List.getElem?_eq_getElem (show s - 1 < (List.ofFn hL.eigenvalues₀).reverse.length by simp; omega), List.getElem_reverse]
      congr 2 <;> omega
    let F : Matrix X (Fin k) ℝ := scaled f
    let T := F * Fᴴ
    have hT : T.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose F
    let active := {j : X // hT.isHermitian.eigenvalues j ≠ 0}
    have equalityCase (a : X → ℝ) (v : active → ℝ)
        (q : X → active → ℝ) (b : X → ℝ) (t : ℝ)
        (hq : ∀ i j, 0 ≤ q i j) (ht : 0 ≤ t)
        (mass : (∑ i, ∑ j, q i j) ≤ ∑ i, b i)
        (sign : ∀ i, 0 ≤ (b i - ∑ j, q i j) * (a i ^ 2 - t))
        (opt : (∑ i, b i * a i ^ 2) ≤
          ∑ i, ∑ j, q i j * (2 * a i * v j - v j ^ 2)) :
        (∀ i j, q i j ≠ 0 → v j = a i) ∧
        (∀ i, a i ^ 2 ≠ t → (∑ j, q i j) = b i) := by
      let gap (i : X) := (b i - ∑ j, q i j) * (a i ^ 2 - t)
      let err (i : X) (j : active) := q i j * (a i - v j)^2
      have he (i j) : 0 ≤ err i j := mul_nonneg (hq i j) (sq_nonneg _)
      have ident (i) : b i * a i ^ 2 - (∑ j, q i j * (2 * a i * v j - v j ^ 2)) =
          gap i + (b i - ∑ j, q i j) * t + ∑ j, err i j := by
        unfold gap err
        have expand (j) : q i j * (a i - v j)^2 =
            q i j * a i ^ 2 - q i j * (2 * a i * v j - v j ^ 2) := by ring
        simp only [expand, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      have tot := congrArg (fun s : X → ℝ => ∑ i, s i) (funext ident)
      change (∑ i, (b i * a i ^ 2 - _)) = ∑ i, (gap i + _ + _) at tot
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at tot
      have mass' := mul_nonneg (sub_nonneg.mpr mass) ht
      have gpos : 0 ≤ ∑ i, gap i := Finset.sum_nonneg fun i _ => sign i
      have epos i : 0 ≤ ∑ j, err i j := Finset.sum_nonneg fun j _ => he i j
      have etot := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => epos i)
      have ez : ∑ i, ∑ j, err i j = 0 := by linarith only [tot, opt, gpos, etot, mass']
      have gz : ∑ i, gap i = 0 := by linarith only [tot, opt, gpos, etot, mass']
      constructor
      · intro i j hij
        have row := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => epos i)).mp ez i (Finset.mem_univ _)
        have cell := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => he i j)).mp row j (Finset.mem_univ _)
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp cell).resolve_left hij))).symm
      · intro i hi
        have g := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sign i)).mp gz i (Finset.mem_univ _)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr hi))).symm
    have rankBudget : Fintype.card active ≤ k := by
      change Fintype.card {j // hT.isHermitian.eigenvalues j ≠ 0} ≤ k
      rw [← hT.isHermitian.rank_eq_card_non_zero_eigs]
      exact (Matrix.rank_mul_le_left F Fᴴ).trans (by simpa using Matrix.rank_le_card_width F)
    let U := hL.eigenvectorBasis
    let V := hT.isHermitian.eigenvectorBasis
    let overlap (i j : X) : ℝ := inner ℝ (U i) (V j) ^ 2
    have rowSum (i) : ∑ j, overlap i j = 1 := by
      simpa [overlap, U.orthonormal.norm_eq_one] using V.sum_sq_inner_left (U i)
    have colSum (j) : ∑ i, overlap i j = 1 := by
      simpa [overlap, V.orthonormal.norm_eq_one] using U.sum_sq_inner_right (V j)
    have rowBudget (i : X) : (∑ j : active, overlap i j.val) ≤ 1 := by
      rw [← rowSum i]
      have h := Fintype.sum_subtype_add_sum_subtype (fun j => hT.isHermitian.eigenvalues j ≠ 0) (overlap i)
      exact le_of_le_of_eq (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h
    have massBudget : (∑ i, ∑ j : active, overlap i j.val) ≤ (k : ℝ) := by
      rw [Finset.sum_comm]
      simp only [colSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast rankBudget
    have parseval (E : OrthonormalBasis X ℝ (EuclideanSpace ℝ X)) (v : X → ℝ) :
        (∑ i, (v ⬝ᵥ ⇑(E i)) ^ 2) = ∑ x, v x ^ 2 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq] using
        E.sum_sq_inner_right (WithLp.toLp 2 v)
    have mixedEnergy (D : Matrix X X ℝ) :
        (∑ x, ∑ z, D x z ^ 2) =
        ∑ i, ∑ j, ((⇑(U i)) ⬝ᵥ (D *ᵥ ⇑(V j))) ^ 2 := by
      calc
        _ = ∑ x, ∑ j, ((D *ᵥ ⇑(V j)) x)^2 :=
          Finset.sum_congr rfl fun x _ => (parseval V (D x)).symm
        _ = ∑ j, ∑ x, ((D *ᵥ ⇑(V j)) x)^2 := Finset.sum_comm
        _ = ∑ j, ∑ i, ((⇑(U i)) ⬝ᵥ (D *ᵥ ⇑(V j))) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          simpa only [dotProduct_comm (⇑(U _))] using (parseval U (D *ᵥ ⇑(V j))).symm
        _ = _ := Finset.sum_comm
    let a (i : X) := 1 - hL.eigenvalues i
    let v := hT.isHermitian.eigenvalues
    have aEigen (i : X) : normAdj w *ᵥ ⇑(U i) = a i • ⇑(U i) := by
      have h := hL.mulVec_eigenvectorBasis i
      change (1 - normAdj w) *ᵥ ⇑(U i) = hL.eigenvalues i • ⇑(U i) at h
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
      ext x
      have hx := congrFun h x
      change U i x - _ = hL.eigenvalues i * U i x at hx
      change _ = (1 - hL.eigenvalues i) * U i x
      linarith only [hx]
    have vEigen (j : X) : T *ᵥ ⇑(V j) = v j • ⇑(V j) :=
      hT.isHermitian.mulVec_eigenvectorBasis j
    have energy : mfLoss w (scaled f) = ∑ i, ∑ j, (a i - v j)^2 * overlap i j := by
      change (∑ x, ∑ z, (normAdj w x z - _)^2) = _
      have entry (x z : X) : T x z = ∑ i, scaled f x i * scaled f z i := rfl
      simp_rw [← entry]
      change (∑ x, ∑ z, ((normAdj w - T) x z)^2) = _
      rw [mixedEnergy]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have sym : (normAdj w)ᵀ = normAdj w := psd.isHermitian.eq
      have left : ⇑(U i) ⬝ᵥ (normAdj w *ᵥ ⇑(V j)) = a i * (⇑(U i) ⬝ᵥ ⇑(V j)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym, aEigen, smul_dotProduct]
        rfl
      rw [Matrix.sub_mulVec, dotProduct_sub, left, vEigen, dotProduct_smul]
      change (_ - v j * _)^2 = _
      unfold overlap
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct_comm (WithLp.ofLp (V j))]
      ring
    let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
    let ix (l : Fin k) := e ⟨Fintype.card X - k + l.val, by omega⟩
    have ixi : Function.Injective ix := by
      intro i j h
      have hh := congrArg Fin.val (e.injective h)
      exact Fin.ext (by dsimp at hh; omega)
    have ak (l : Fin k) : 0 < a (ix l) := by
      have hv := hL.eigenvalues₀_antitone (show (⟨Fintype.card X - k, by omega⟩ : Fin _) ≤
        ⟨Fintype.card X - k + l.val, by omega⟩ from Nat.le_add_right _ _)
      have hk' : lapEig w k < 1 := hlk
      rw [eigAt k hk (by omega)] at hk'
      change 0 < 1 - hL.eigenvalues (ix l)
      simpa [ix, e, Matrix.IsHermitian.eigenvalues] using sub_pos.mpr (hv.trans_lt hk')
    let G : Matrix X (Fin k) ℝ := fun x l => Real.sqrt (a (ix l)) * U (ix l) x
    let b (i : X) : ℝ := if i ∈ Set.range ix then 1 else 0
    have orth (s i : X) : ⇑(U s) ⬝ᵥ ⇑(U i) = if i = s then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using orthonormal_iff_ite.mp U.orthonormal i s
    have gt (i : X) (l : Fin k) : (Gᴴ *ᵥ ⇑(U i)) l =
        Real.sqrt (a (ix l)) * (if i = ix l then 1 else 0) := by
      rw [← orth]
      change (∑ x, (Real.sqrt (a (ix l)) * U (ix l) x) * U i x) = _
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    have gEigen (i : X) : (G * Gᴴ) *ᵥ ⇑(U i) = (b i * a i) • ⇑(U i) := by
      rw [← Matrix.mulVec_mulVec]
      ext x
      change (∑ l, G x l * ((Gᴴ *ᵥ ⇑(U i)) l)) = b i * a i * U i x
      simp_rw [gt]
      by_cases hi : i ∈ Set.range ix
      · obtain ⟨l, rfl⟩ := hi
        simp [b, G, ixi.eq_iff, mul_ite, Finset.sum_ite_eq', Set.mem_range_self]
        nlinarith only [congrArg (fun t : ℝ => t * U (ix l) x) (Real.sq_sqrt (ak l).le)]
      · have hn (l) : i ≠ ix l := fun h => hi ⟨l, h.symm⟩
        simp only [b, if_neg hi, zero_mul, if_neg (hn _), mul_zero, Finset.sum_const_zero]
    have competitor : mfLoss w G = ∑ i, (1 - b i) * a i ^ 2 := by
      let D := normAdj w - G * Gᴴ
      change (∑ x, ∑ z, (D x z)^2) = _
      calc
        _ = ∑ x, ∑ i, ((D *ᵥ ⇑(U i)) x)^2 :=
          Finset.sum_congr rfl fun x _ => (parseval U (D x)).symm
        _ = ∑ i, ∑ x, ((D *ᵥ ⇑(U i)) x)^2 := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          have hnorm : (∑ x, (U i x)^2) = 1 := by
            rw [← EuclideanSpace.real_norm_sq_eq, U.orthonormal.norm_eq_one]; norm_num
          simp only [D, Matrix.sub_mulVec, aEigen, gEigen, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            ← sub_mul, mul_pow, ← Finset.mul_sum, hnorm, mul_one]
          by_cases h : i ∈ Set.range ix <;> simp only [b, if_pos, if_neg, if_false, h, one_mul, zero_mul, sub_self, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    have compare := optimal G
    rw [energy, competitor] at compare
    let threshold := 1 - lapEig w (k+1)
    have nonnegA (i : X) : 0 ≤ a i := by
      have h := psd.dotProduct_mulVec_nonneg (⇑(U i))
      simpa [aEigen, dotProduct_smul, orth] using h
    let nextI : Fin (Fintype.card X) := ⟨Fintype.card X - (k+1), by omega⟩
    have thEq : threshold = a (e nextI) := by
      simp [threshold, a, eigAt (k+1) (by omega) hkN, e, nextI, Matrix.IsHermitian.eigenvalues]
    have memIx (i : X) : i ∈ Set.range ix ↔ Fintype.card X - k ≤ (e.symm i).val := by
      constructor
      · rintro ⟨l, rfl⟩
        simp [ix]
      · intro h
        refine ⟨⟨(e.symm i).val - (Fintype.card X - k), by have := (e.symm i).isLt; omega⟩, ?_⟩
        apply e.symm.injective
        simp [ix]
        apply Fin.ext
        simp; omega
    have orderA (s t : Fin (Fintype.card X)) (h : s ≤ t) : a (e s) ≤ a (e t) := by
      simpa [a, e, Matrix.IsHermitian.eigenvalues] using sub_le_sub_left (hL.eigenvalues₀_antitone h) 1
    have sign (i : X) : 0 ≤ (b i - ∑ j : active, overlap i j.val) * (a i^2 - threshold^2) := by
      rw [thEq]
      by_cases hi : i ∈ Set.range ix
      · have hh := (memIx i).mp hi
        have h := orderA nextI (e.symm i) (by change Fintype.card X - (k+1) ≤ _; omega)
        rw [e.apply_symm_apply] at h
        rw [show b i = 1 from if_pos hi]
        exact mul_nonneg (sub_nonneg.mpr (rowBudget i)) (sub_nonneg.mpr (pow_le_pow_left₀ (nonnegA _) h 2))
      · have hh := mt (memIx i).mpr hi
        have h := orderA (e.symm i) nextI (by change _ ≤ Fintype.card X - (k+1); omega)
        rw [e.apply_symm_apply] at h
        rw [show b i = 0 from if_neg hi]
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (sub_nonpos.mpr (pow_le_pow_left₀ (nonnegA _) h 2))
    have bmass : ∑ i, b i = (k : ℝ) := by
      let emb : Fin k ↪ X := ⟨ix, ixi⟩
      have point (i : X) : b i = if i ∈ Finset.univ.map emb then 1 else 0 := by simp [b, emb]
      simp [point, Finset.card_image_of_injective _ emb.injective]
    have gain (i : X) :
        ∑ j, (a i - v j)^2 * overlap i j =
          a i ^ 2 - ∑ j : active, overlap i j.val * (2*a i*v j.val - v j.val^2) := by
      have restrict : (∑ j : active, overlap i j.val * (2*a i*v j.val - v j.val^2)) =
          ∑ j, overlap i j * (2*a i*v j - v j^2) := by
        conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun j => v j ≠ 0) (fun j => overlap i j * (2*a i*v j - v j^2))]
        have z (j : {j // ¬ v j ≠ 0}) : v j.val = 0 := not_not.mp j.property
        simp only [z, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, Finset.sum_const_zero, add_zero]
        rfl
      rw [restrict, ← mul_one (a i ^ 2), ← rowSum i, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have optGain : (∑ i, b i * a i ^ 2) ≤ ∑ i, ∑ j : active, overlap i j.val * (2*a i*v j.val - v j.val^2) := by
      simp_rw [gain, sub_mul, one_mul] at compare
      simp only [Finset.sum_sub_distrib] at compare
      linarith only [compare]
    have sat := equalityCase a (fun j : active => v j.val) (fun i (j : active) => overlap i j.val) b
      (threshold^2) (fun _ _ => sq_nonneg _) (sq_nonneg _) (by rw [bmass]; exact massBudget) sign optGain
    have tpos : 0 ≤ threshold := thEq ▸ nonnegA _
    let c (s : ℝ) := max (s - threshold) 0
    have matchC (i j : X) (h : inner ℝ (U i) (V j) ≠ 0) : c (a i) = c (v j) := by
      have ho : overlap i j ≠ 0 := pow_ne_zero 2 h
      by_cases hj : v j ≠ 0
      · rw [sat.1 i ⟨j, hj⟩ ho]
      · have hv := not_not.mp hj
        rw [hv]
        by_cases hi : threshold < a i
        · exfalso
          have hsq : a i ^ 2 ≠ threshold ^ 2 := by exact ne_of_gt (pow_lt_pow_left₀ hi tpos (by decide))
          have hb : b i = 1 := by
            apply if_pos
            apply (memIx i).mpr
            by_contra! hle
            have hlow := orderA (e.symm i) nextI (by change _ ≤ Fintype.card X - (k+1); omega)
            rw [e.apply_symm_apply, ← thEq] at hlow
            exact hi.not_ge hlow
          have row := sat.2 i hsq
          rw [hb] at row
          have split := Fintype.sum_subtype_add_sum_subtype (fun j => v j ≠ 0) (overlap i)
          change (∑ j : active, overlap i j.val) + _ = _ at split
          rw [row, rowSum i] at split
          have hz : (∑ j : {j // ¬ v j ≠ 0}, overlap i j.val) = 0 := by linarith only [split]
          exact ho ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hz ⟨j,hj⟩ (Finset.mem_univ _))
        · simp [c, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi)), max_eq_right (sub_nonpos.mpr tpos), tpos]
    have transfer (u : EuclideanSpace ℝ X) :
        ∑ i, c (a i) * inner ℝ (U i) u ^ 2 = ∑ j, c (v j) * inner ℝ (V j) u ^ 2 := by
      let p := fun i => inner ℝ (U i) u
      let q := fun j => inner ℝ (V j) u
      let s := fun i j => inner ℝ (U i) (V j)
      have hp (i) : ∑ j, s i j * q j = p i := V.sum_inner_mul_inner (U i) u
      have hq (j) : ∑ i, s i j * p i = q j := by
        simpa only [s, p, q, real_inner_comm (V j)] using U.sum_inner_mul_inner (V j) u
      calc
        _ = ∑ i, ∑ j, c (a i) * p i * (s i j * q j) := by
          simp_rw [← Finset.mul_sum, hp]
          simp only [p, sq, mul_assoc]
        _ = ∑ i, ∑ j, c (v j) * q j * (s i j * p i) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : s i j = 0
          · simp [h]
          · rw [matchC i j h]; ring
        _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hq]; simp [q, sq, mul_assoc]
    let lift (h : X → ℝ) (x : X) := Real.sqrt (d x) * h x
    have liftSq (h : X → ℝ) : lift h ⬝ᵥ lift h = ∑ x, d x * h x ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp [lift]
      nlinarith only [congrArg (fun t : ℝ => t * h x ^ 2) (Real.sq_sqrt (dpos x).le)]
    have liftAdj (h : X → ℝ) : lift h ⬝ᵥ (normAdj w *ᵥ lift h) =
        ∑ x, ∑ z, w x z * h x * h z := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      change Real.sqrt (d x) * h x * (w x z / Real.sqrt (d x * d z) * (Real.sqrt (d z) * h z)) = _
      rw [Real.sqrt_mul (dpos x).le]
      field_simp [Real.sqrt_ne_zero'.mpr (dpos x), Real.sqrt_ne_zero'.mpr (dpos z)]
    have wnn (x z : X) : 0 ≤ w x z := Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (hM.1 i) (hM.2.2.1 i x)) (hM.2.2.1 i z)
    have ws (x z : X) : w x z = w z x := by
      unfold w augWeight; apply Finset.sum_congr rfl; intros; ring
    have contract (u : X → ℝ) : u ⬝ᵥ (normAdj w *ᵥ u) ≤ u ⬝ᵥ u := by
      let h (x : X) := u x / Real.sqrt (d x)
      have hu : lift h = u := by funext x; dsimp [lift, h]; field_simp [Real.sqrt_ne_zero'.mpr (dpos x)]
      rw [← hu, liftSq, liftAdj]
      have row : (∑ x, ∑ z, w x z * h x ^ 2) = ∑ x, d x * h x ^ 2 := by simp only [← Finset.sum_mul]; rfl
      have col : (∑ x, ∑ z, w x z * h z ^ 2) = ∑ x, d x * h x ^ 2 := by
        rw [Finset.sum_comm]; simpa only [ws] using row
      have nn : 0 ≤ ∑ x, ∑ z, w x z * (h x - h z)^2 :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => mul_nonneg (wnn _ _) (sq_nonneg _)
      have exp (x z : X) : w x z * (h x - h z)^2 =
          w x z * h x ^ 2 + w x z * h z ^ 2 - 2 * (w x z * h x * h z) := by ring
      simp_rw [exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at nn
      linarith only [nn, row, col]
    have aBound (i) : a i ≤ 1 := by simpa [aEigen, dotProduct_smul, orth] using contract (⇑(U i))
    have vBound (j) : v j ≤ 1 := by
      by_cases hj : v j = 0
      · simp [hj]
      · obtain ⟨i, hi⟩ : ∃ i, overlap i j ≠ 0 := by
          by_contra! h; simpa [h] using colSum j
        exact (sat.1 i ⟨j,hj⟩ hi) ▸ aBound i
    have vpos (j) : 0 ≤ v j := hT.eigenvalues_nonneg j
    have tBound : threshold < 1 := by dsimp [threshold, w]; linarith only [hl]
    let coeff (E : OrthonormalBasis X ℝ (EuclideanSpace ℝ X)) (u : X → ℝ) (i : X) := u ⬝ᵥ ⇑(E i)
    have transf (u : X → ℝ) : ∑ i, c (a i) * coeff U u i ^ 2 = ∑ j, c (v j) * coeff V u j ^ 2 := by
      simpa [coeff, EuclideanSpace.inner_eq_star_dotProduct] using transfer (WithLp.toLp 2 u)
    have coord (M : Matrix X X ℝ) (sym : Mᵀ = M) (E : OrthonormalBasis X ℝ (EuclideanSpace ℝ X))
        (s : X → ℝ) (he : ∀ i, M *ᵥ ⇑(E i) = s i • ⇑(E i)) (u : X → ℝ) (i : X) :
        coeff E (M *ᵥ u) i = s i * coeff E u i := by
      unfold coeff
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym, he, smul_dotProduct, dotProduct_comm]
      rfl
    have quad (M : Matrix X X ℝ) (sym : Mᵀ = M) (E : OrthonormalBasis X ℝ (EuclideanSpace ℝ X))
        (s : X → ℝ) (he : ∀ i, M *ᵥ ⇑(E i) = s i • ⇑(E i)) (u : X → ℝ) :
        u ⬝ᵥ (M *ᵥ u) = ∑ i, s i * coeff E u i ^ 2 := by
      have h := E.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 (M *ᵥ u))
      simp only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial] at h
      rw [dotProduct_comm, ← h]
      apply Finset.sum_congr rfl
      intro i _
      change (⇑(E i) ⬝ᵥ u) * coeff E (M *ᵥ u) i = _
      rw [coord M sym E s he, dotProduct_comm]
      change coeff E u i * _ = _
      ring
    have scalar (j : X) : (1-threshold) * (1-v j)^2 ≤ (1-threshold) - c (v j) := by
      have hv := vpos j
      have hv' := vBound j
      have sqle : (1-v j)^2 ≤ 1-v j := by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hv')]
      by_cases h : threshold ≤ v j
      · dsimp only [c]
        rw [max_eq_left (sub_nonneg.mpr h)]
        nlinarith only [sqle, mul_nonneg tpos (sq_nonneg (1-v j))]
      · dsimp only [c]
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
        nlinarith only [mul_nonneg (sub_nonneg.mpr tBound.le) (show 0 ≤ 1 - (1-v j)^2 by linarith only [sqle,hv])]
    have normCoord (E : OrthonormalBasis X ℝ (EuclideanSpace ℝ X)) (u : X → ℝ) :
        (∑ i, coeff E u i ^ 2) = u ⬝ᵥ u := by simpa [coeff, dotProduct, sq] using parseval E u
    have boundNorm (u : X → ℝ) : u ⬝ᵥ (T *ᵥ u) ≤ u ⬝ᵥ u := by
      rw [quad T hT.isHermitian.eq V v vEigen, ← normCoord V]
      exact Finset.sum_le_sum fun j _ => by simpa using mul_le_mul_of_nonneg_right (vBound j) (sq_nonneg (coeff V u j))
    have residual (u : X → ℝ) : (1-threshold) * ((u - T *ᵥ u) ⬝ᵥ (u - T *ᵥ u)) ≤
        u ⬝ᵥ u - u ⬝ᵥ (normAdj w *ᵥ u) := by
      have cf (j) : coeff V (u - T *ᵥ u) j = (1-v j) * coeff V u j := by
        change (u - T *ᵥ u) ⬝ᵥ ⇑(V j) = _
        rw [sub_dotProduct]
        change coeff V u j - coeff V (T *ᵥ u) j = _
        rw [coord T hT.isHermitian.eq V v vEigen]; ring
      calc
        _ = ∑ j, ((1-threshold) * (1-v j)^2) * coeff V u j ^ 2 := by
          rw [← normCoord V]; simp_rw [cf, mul_pow, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ j, ((1-threshold) - c (v j)) * coeff V u j ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (scalar j) (sq_nonneg _)
        _ = ∑ i, ((1-threshold) - c (a i)) * coeff U u i ^ 2 := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, normCoord, transf]
        _ ≤ ∑ i, (1-a i) * coeff U u i ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by dsimp [c]; linarith only [le_max_left (a i-threshold) 0]) (sq_nonneg _)
        _ = _ := by simp only [sub_mul, one_mul, Finset.sum_sub_distrib, normCoord, quad (normAdj w) psd.isHermitian.eq U a aEigen u]
    let label (i : Fin r) (x : X) : ℝ := if i = yhat x then 1 else 0
    let u (i : Fin r) := lift (label i)
    let Ulabel : Matrix X (Fin r) ℝ := fun x i => u i x
    let B := Fᴴ * Ulabel
    let score (x : X) (i : Fin r) := Matrix.vecMul (f x) B i
    have bcol (i : Fin r) : (fun l => B l i) = Fᴴ *ᵥ u i := rfl
    have pred (i : Fin r) (x : X) : (T *ᵥ u i) x = Real.sqrt (d x) * score x i := by
      unfold T
      rw [← Matrix.mulVec_mulVec, ← bcol]
      change (∑ l, (Real.sqrt (d x) * f x l) * B l i) = Real.sqrt (d x) * ∑ l, f x l * B l i
      simp [Finset.mul_sum, mul_assoc]
    have totalD : ∑ x, d x = 1 := by
      simp_rw [hd]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hM.2.2.2.1, mul_one]
      exact hM.2.1
    have sumSq : (∑ i, u i ⬝ᵥ u i) = 1 := by
      simp only [u, liftSq]
      rw [Finset.sum_comm]
      simpa [label, ← Finset.mul_sum] using totalD
    have budget : frobNorm B ≤ 1 := by
      have single (i) : (∑ l, B l i ^ 2) ≤ u i ⬝ᵥ u i := by
        have h : (∑ l, B l i ^ 2) = (Fᴴ *ᵥ u i) ⬝ᵥ (Fᴴ *ᵥ u i) := by
          rw [← bcol]; simp [dotProduct, sq]
        rw [h]
        have z := boundNorm (u i)
        change _ ≤ _ at z
        rw [show T = F * Fᴴ from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose] at z
        exact z
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => single i)
      rw [sumSq, Finset.sum_comm] at this
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using this⟩)
    have kpos : 0 ≤ lapEig w k := by
      let idxk : Fin (Fintype.card X) := ⟨Fintype.card X-k, by omega⟩
      have hh := aBound (e idxk)
      simpa [a, Matrix.IsHermitian.eigenvalues, e, idxk, eigAt k hk (by omega)] using
        (show 0 ≤ hL.eigenvalues (e idxk) by dsimp [a] at hh; linarith only [hh])
    have headNorm : frobNorm B ≤ 1 / (1 - lapEig w k) := budget.trans
      ((le_div_iff₀ (sub_pos.mpr hlk)).mpr (by linarith only [kpos]))
    let err (x : X) := ∑ i, (label i x - score x i)^2
    have liftedErr (i) : (u i - T *ᵥ u i) ⬝ᵥ (u i - T *ᵥ u i) =
        ∑ x, d x * (label i x - score x i)^2 := by
      have id : u i - T *ᵥ u i = lift (fun x => label i x - score x i) := by
        funext x
        rw [Pi.sub_apply, pred]
        change Real.sqrt (d x) * _ - _ = Real.sqrt (d x) * _
        ring
      rw [id, liftSq]
    have edge : (∑ i, u i ⬝ᵥ (normAdj w *ᵥ u i)) =
        ∑ x, ∑ z, w x z * (if yhat x = yhat z then 1 else 0) := by
      simp only [u, liftAdj]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp [label, mul_ite, ite_mul, eq_comm]
    have cut : 1 - (∑ i, u i ⬝ᵥ (normAdj w *ᵥ u i)) = cutWeight w yhat := by
      rw [edge]
      nth_rw 1 [← totalD]
      unfold cutWeight
      change (∑ x, ∑ z, w x z) - _ = _
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : yhat x = yhat z <;> simp [h]
    have regr : ∑ x, d x * err x ≤ cutWeight w yhat / lapEig w (k+1) := by
      apply (le_div_iff₀ hl).mpr
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => residual (u i)
      simp only [liftedErr, Finset.sum_sub_distrib, sumSq, cut, ← Finset.mul_sum] at h
      rw [Finset.sum_comm] at h
      simpa [threshold, err, ← Finset.mul_sum, mul_comm (lapEig w (k+1))] using h
    have marginal (h : X → ℝ) : (∑ xb, P xb * ∑ x, A xb x * h x) = ∑ x, d x * h x := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp [hd, Finset.sum_mul, mul_assoc]
    let mis (xb : Xbar) (x : X) : ℝ := if yhat x ≠ y xb then 1 else 0
    let truth (xb : Xbar) (i : Fin r) : ℝ := if i = y xb then 1 else 0
    have distance (xb x) : ∑ i, (truth xb i - label i x)^2 = 2 * mis xb x := by
      by_cases h : yhat x = y xb
      · simp [truth, label, mis, h]
      · have cell (i : Fin r) : (truth xb i - label i x)^2 =
            (if i = y xb then (1:ℝ) else 0) + (if i = yhat x then 1 else 0) := by
          by_cases hi : i = y xb
          · have hn : i ≠ yhat x := fun e => h (e.symm.trans hi)
            simp [truth, label, hi, hn, Ne.symm h]
          · by_cases hh : i = yhat x <;> simp [truth, label, hi, hh, h]
        norm_num [cell, Finset.sum_add_distrib, mis, h]
    have pointwise (xb x) : (∑ i, (truth xb i - score x i)^2) ≤ 2 * err x + 4 * mis xb x := by
      calc
        _ ≤ ∑ i, (2 * (label i x - score x i)^2 + 2 * (truth xb i - label i x)^2) :=
          Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (truth xb i - 2*label i x + score x i)]
        _ = _ := by rw [Finset.sum_add_distrib]; simp only [← Finset.mul_sum, distance, err]; ring
    have sqBound : probeSqLoss P A y f B ≤
        2 * (∑ x, d x * err x) + 4 * labelDisagree P A y yhat := by
      calc
        _ ≤ ∑ xb, P xb * ∑ x, A xb x * (2 * err x + 4 * mis xb x) := by
          apply Finset.sum_le_sum
          intro xb _
          apply mul_le_mul_of_nonneg_left _ (hM.1 xb)
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pointwise xb x) (hM.2.2.1 xb x)
        _ = _ := by
          rw [← marginal]
          unfold labelDisagree
          change _ = 2 * _ + 4 * ∑ xb, P xb * ∑ x, A xb x * mis xb x
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    refine ⟨B, headNorm, sqBound.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left regr (by norm_num : (0:ℝ) ≤ 2)
    change 2 * _ + _ ≤ 2 * cutWeight w yhat / lapEig w (k+1) + _
    rw [mul_div_assoc]
    linarith only [hh]

end SpectralContrastive
