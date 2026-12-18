-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:50:57.058624+00:00
-- url     : https://prove2.me/submissions/dc49a42c-0731-430e-86ec-37f08f4bbc77

import Definitions.hex_b4.hex_b5.Def_QuantumSepPoly_Frobenius_FrankWolfe

open QuantumSepPoly.Frobenius

namespace FW58

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℂ ((Fin d × Fin d) × (Fin d × Fin d))

noncomputable def vec (A : Bip d) : E d := WithLp.toLp 2 (fun p => A p.1 p.2)

lemma vec_add (A B : Bip d) : vec (A + B) = vec A + vec B := by
  unfold vec; rw [← WithLp.toLp_add]; rfl

lemma vec_sub (A B : Bip d) : vec (A - B) = vec A - vec B := by
  unfold vec; rw [← WithLp.toLp_sub]; rfl

lemma vec_smul (c : ℂ) (A : Bip d) : vec (c • A) = c • vec A := by
  unfold vec; rw [← WithLp.toLp_smul]; rfl

lemma norm_vec (A : Bip d) : ‖vec A‖ = frob A := by
  rw [EuclideanSpace.norm_eq, frob, Fintype.sum_prod_type]
  rfl

lemma inner_vec (A B : Bip d) :
    inner ℂ (vec A) (vec B) = ∑ i, ∑ j, star (A i j) * B i j := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [RCLike.inner_apply]
  simp [vec, mul_comm]

lemma frob_nonneg' (A : Bip d) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_eq_zero (A : Bip d) : frob A = 0 ↔ A = 0 := by
  rw [← norm_vec, norm_eq_zero]
  constructor
  · intro h
    ext i j
    have := congrArg (fun v : E d => v.ofLp (i, j)) h
    simpa [vec] using this
  · intro h; rw [h]; rfl

/-- `ip u ω = productValue u x y` for a pure product `ω`. -/
lemma ip_product (u : Bip d) (x y : Vec d) :
    RCLike.re (inner ℂ (vec u) (vec (productDensity x y))) = productValue u x y := by
  rw [inner_vec, productValue]
  have h : (∑ i, ∑ j, star (u i j) * productDensity x y i j) =
      star (∑ i, ∑ j, star (tensorVec x y i) * u i j * tensorVec x y j) := by
    simp only [star_sum, star_mul', star_star, productDensity, QuantumSepPoly.Frobenius.pure]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [h]
  show (star _ : ℂ).re = _
  rw [Complex.star_def, Complex.conj_re]

/-- `ip u ψ = Re Tr (u ψ)` for Hermitian `ψ`. -/
lemma ip_trace (u ψ : Bip d) (hψ : ψ.IsHermitian) :
    RCLike.re (inner ℂ (vec u) (vec ψ)) = (u * ψ).trace.re := by
  rw [inner_vec]
  have h : (∑ i, ∑ j, star (u i j) * ψ i j) = star ((u * ψ).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have : ψ i j = star (ψ j i) := by
      have := congrFun (congrFun hψ i) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [this]
  rw [h]
  show (star _ : ℂ).re = _
  rw [Complex.star_def, Complex.conj_re]

lemma herm_productDensity (x y : Vec d) : (productDensity x y).IsHermitian := by
  ext i j
  simp [productDensity, QuantumSepPoly.Frobenius.pure, Matrix.conjTranspose_apply, mul_comm]

lemma vecSq_tensor (x y : Vec d) :
    (∑ i : Fin d × Fin d, ‖tensorVec x y i‖ ^ 2) = vecSq x * vecSq y := by
  rw [vecSq, vecSq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [tensorVec, norm_mul, mul_pow]

lemma frob_productDensity (x y : Vec d) (hx : vecSq x = 1) (hy : vecSq y = 1) :
    frob (productDensity x y) = 1 := by
  rw [frob]
  have h : (∑ a, ∑ b, ‖productDensity x y a b‖ ^ 2) =
      (∑ i : Fin d × Fin d, ‖tensorVec x y i‖ ^ 2) * (∑ i : Fin d × Fin d, ‖tensorVec x y i‖ ^ 2) := by
    rw [Finset.sum_mul_sum]
    simp [productDensity, QuantumSepPoly.Frobenius.pure, norm_mul, mul_pow]
  rw [h, vecSq_tensor, hx, hy]
  simp


lemma vec_neg (A : Bip d) : vec (-A) = -vec A := by
  unfold vec; rw [← WithLp.toLp_neg]; rfl

def GoodSet (d : ℕ) : Set (Bip d) := {R | R.IsHermitian ∧ frob R ≤ 1}

lemma goodSet_convex : Convex ℝ (GoodSet d) := by
  intro A hA B hB a b ha hb hab
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hA.1.eq, hB.1.eq, star_trivial, star_trivial]
  · show frob (a • A + b • B) ≤ 1
    rw [← norm_vec]
    have : vec (a • A + b • B) = (a:ℂ) • vec A + (b:ℂ) • vec B := by
      rw [← Complex.coe_smul a A, ← Complex.coe_smul b B, vec_add, vec_smul, vec_smul]
    rw [this]
    have hA2 : frob A ≤ 1 := hA.2
    have hB2 : frob B ≤ 1 := hB.2
    calc ‖(a:ℂ) • vec A + (b:ℂ) • vec B‖ ≤ ‖(a:ℂ) • vec A‖ + ‖(b:ℂ) • vec B‖ := norm_add_le _ _
      _ = a * frob A + b * frob B := by
          rw [norm_smul, norm_smul, norm_vec, norm_vec, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith

lemma sep_sub : Sep d ⊆ GoodSet d := by
  apply convexHull_min _ goodSet_convex
  rintro R ⟨x, y, hx, hy, rfl⟩
  exact ⟨herm_productDensity x y, (frob_productDensity x y hx hy).le⟩

lemma firstVector_vecSq (hd : 0 < d) : vecSq (firstVector d) = 1 := by
  rw [vecSq, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [firstVector]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [firstVector, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sep_first (hd : 0 < d) : productDensity (firstVector d) (firstVector d) ∈ Sep d :=
  subset_convexHull ℝ _ ⟨firstVector d, firstVector d, firstVector_vecSq hd,
    firstVector_vecSq hd, rfl⟩

lemma update_mem (t : ℕ) {σ ω : Bip d} (hσ : σ ∈ Sep d) (hω : ω ∈ Sep d) :
    fwUpdate t σ ω ∈ Sep d := by
  unfold fwUpdate
  have ht : (0:ℝ) < (t:ℝ) + 2 := by positivity
  have h1 : (1 - 2 / ((t : ℂ) + 2)) = (((1 - 2 / ((t : ℝ) + 2)) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (2 / ((t : ℂ) + 2)) = (((2 / ((t : ℝ) + 2)) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, Complex.coe_smul, Complex.coe_smul]
  have hle : 2 / ((t : ℝ) + 2) ≤ 1 := by
    rw [div_le_one ht]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  exact convex_convexHull ℝ _ hσ hω (by linarith) (by positivity) (by ring)

lemma state_mem (hd : 0 < d) (ρ : Bip d) (η : ℝ) (P : RAMProgram) (ell : ℕ)
    (tapes : ℕ → ℕ → RandomTape) (hgood : fwGoodEvent P η ρ ell tapes) :
    ∀ t, t < fwIterations η → fwState P η ρ ell tapes t ∈ Sep d := by
  intro t
  induction t with
  | zero => intro _; exact sep_first hd
  | succ t ih =>
    intro ht
    have hσ := ih (by omega)
    by_cases hfrz : fwState P η ρ ell tapes t = ρ
    · have : fwState P η ρ ell tapes (t+1) = fwState P η ρ ell tapes t := by
        show (if fwState P η ρ ell tapes t = ρ then _ else _) = _
        rw [if_pos hfrz]
      rw [this]; exact hσ
    · obtain ⟨hx, hy, _⟩ := hgood t ht hfrz
      have : fwState P η ρ ell tapes (t+1) = fwUpdate (t+1) (fwState P η ρ ell tapes t)
          (productDensity
            (bestProgramPair P (fwAccuracy η) (fwInput ρ (fwState P η ρ ell tapes t)) ell (tapes t)).1
            (bestProgramPair P (fwAccuracy η) (fwInput ρ (fwState P η ρ ell tapes t)) ell (tapes t)).2) := by
        show (if fwState P η ρ ell tapes t = ρ then _ else _) = _
        rw [if_neg hfrz]
      rw [this]
      exact update_mem (t+1) hσ (subset_convexHull ℝ _ ⟨_, _, hx, hy, rfl⟩)


theorem main (d : ℕ) (hd : 0 < d) (ρ : Bip d) (hnorm : frob ρ ≤ 1)
    (η : ℝ) (hη : 0 < η) (P : RAMProgram) (ell : ℕ)
    (tapes : ℕ → ℕ → RandomTape) (hgood : fwGoodEvent P η ρ ell tapes)
    (t : ℕ) (ht : t+1 < fwIterations η) :
    potential ρ (fwState P η ρ ell tapes (t+1)) - 2*fwAccuracy η ≤
      (1 - 2/((t:ℝ)+3)) * (potential ρ (fwState P η ρ ell tapes t) - 2*fwAccuracy η) +
        2*(2/((t:ℝ)+3))^2 := by
  have hτ0 : 0 ≤ fwAccuracy η := by rw [fwAccuracy]; positivity
  have hσSep : fwState P η ρ ell tapes t ∈ Sep d := state_mem hd ρ η P ell tapes hgood t (by omega)
  have hσG := sep_sub hσSep
  set S := (fun ψ => (1/2:ℝ) * frob (ψ - ρ) ^ 2) '' Sep d with hSdef
  have hSne : S.Nonempty := ⟨_, ⟨_, sep_first hd, rfl⟩⟩
  have hm0 : 0 ≤ sInf S := le_csInf hSne (by rintro _ ⟨ψ, _, rfl⟩; positivity)
  have hpot : ∀ X : Bip d, potential ρ X = (1/2) * frob (X - ρ) ^ 2 - sInf S := fun X => rfl
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hγ0 : 0 ≤ 2 / ((t:ℝ) + 3) := by positivity
  have hγ1 : 2 / ((t:ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  by_cases hfrz : fwState P η ρ ell tapes t = ρ
  · have hnext : fwState P η ρ ell tapes (t+1) = fwState P η ρ ell tapes t := by
      show (if fwState P η ρ ell tapes t = ρ then _ else _) = _
      rw [if_pos hfrz]
    rw [hnext, hpot, hfrz, sub_self, (frob_eq_zero (0 : Bip d)).mpr rfl]
    nlinarith
  · obtain ⟨hx, hy, hgt⟩ := hgood t ht hfrz
    set σ := fwState P η ρ ell tapes t with hσdef
    set xy := bestProgramPair P (fwAccuracy η) (fwInput ρ σ) ell (tapes t) with hxy
    set ω := productDensity xy.1 xy.2 with hωdef
    have hωSep : ω ∈ Sep d := subset_convexHull ℝ _ ⟨xy.1, xy.2, hx, hy, rfl⟩
    have hωG := sep_sub hωSep
    have hnext : fwState P η ρ ell tapes (t+1) = fwUpdate (t+1) σ ω := by
      show (if σ = ρ then _ else _) = _
      rw [if_neg hfrz]
    rw [hnext, hpot, hpot]
    set F := frob (ρ - σ) with hFdef
    have hFpos : 0 < F := by
      refine lt_of_le_of_ne (frob_nonneg' _) (fun h => hfrz ?_)
      have := (frob_eq_zero _).mp h.symm
      exact (sub_eq_zero.mp this).symm
    have hF2 : F ≤ 2 := by
      rw [hFdef, ← norm_vec, vec_sub]
      calc ‖vec ρ - vec σ‖ ≤ ‖vec ρ‖ + ‖vec σ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_vec, norm_vec]; linarith [hσG.2]
        _ = 2 := by norm_num
    set u := fwInput ρ σ with hudef
    have hFc : (F : ℂ) ≠ 0 := by exact_mod_cast hFpos.ne'
    have hu : ρ - σ = (F : ℂ) • u := by
      rw [hudef, fwInput, smul_smul, ← hFdef, mul_one_div_cancel hFc, one_smul]
    have hsupp_bdd : BddAbove ((fun R => (u * R).trace.re) '' Sep d) := by
      refine ⟨frob u, ?_⟩
      rintro _ ⟨R, hR, rfl⟩
      have hRG := sep_sub hR
      show (u * R).trace.re ≤ frob u
      rw [← ip_trace u R hRG.1]
      calc RCLike.re (inner ℂ (vec u) (vec R)) ≤ ‖vec u‖ * ‖vec R‖ := re_inner_le_norm _ _
        _ ≤ frob u * 1 := by
            rw [norm_vec, norm_vec]; exact mul_le_mul_of_nonneg_left hRG.2 (frob_nonneg' _)
        _ = frob u := mul_one _
    have hkey : ∀ ψ ∈ Sep d, RCLike.re (inner ℂ (vec u) (vec ψ)) ≤
        RCLike.re (inner ℂ (vec u) (vec ω)) + fwAccuracy η := by
      intro ψ hψ
      have h1 : RCLike.re (inner ℂ (vec u) (vec ψ)) ≤ support u := by
        rw [ip_trace u ψ (sep_sub hψ).1]
        exact le_csSup hsupp_bdd ⟨ψ, hψ, rfl⟩
      have h2 : RCLike.re (inner ℂ (vec u) (vec ω)) = productValue u xy.1 xy.2 :=
        ip_product u xy.1 xy.2
      have h3 : productValue u xy.1 xy.2 ≥ support u - fwAccuracy η := hgt
      linarith
    set a := vec (σ - ρ) with hadef
    set b := vec (σ - ω) with hbdef
    have hb2 : ‖b‖ ≤ 2 := by
      rw [hbdef, vec_sub]
      calc ‖vec σ - vec ω‖ ≤ ‖vec σ‖ + ‖vec ω‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_vec, norm_vec]; linarith [hσG.2, hωG.2]
        _ = 2 := by norm_num
    have ha_u : a = -((F : ℂ) • vec u) := by
      rw [hadef, ← vec_smul, ← hu, ← vec_neg, neg_sub]
    have hinner : ∀ ψ ∈ Sep d, (1/2) * frob (σ - ρ) ^ 2 - 2 * fwAccuracy η -
        RCLike.re (inner ℂ a b) ≤ (1/2) * frob (ψ - ρ) ^ 2 := by
      intro ψ hψ
      set c := vec (σ - ψ) with hcdef
      have e1 : frob (ψ - ρ) = ‖a - c‖ := by
        rw [← norm_vec, hadef, hcdef, ← vec_sub]; congr 2; abel
      have e2 : frob (σ - ρ) = ‖a‖ := (norm_vec _).symm
      have e3 : b = c + (vec ψ - vec ω) := by
        rw [hbdef, hcdef, ← vec_sub, ← vec_add]; congr 1; abel
      have e4 : RCLike.re (inner ℂ a (vec ψ - vec ω)) =
          -F * (RCLike.re (inner ℂ (vec u) (vec ψ)) - RCLike.re (inner ℂ (vec u) (vec ω))) := by
        rw [ha_u, inner_neg_left, inner_smul_left, inner_sub_right]
        simp only [Complex.conj_ofReal, map_neg, RCLike.re_to_complex, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
        ring
      have hk := hkey ψ hψ
      rw [e1, e2, norm_sub_sq (𝕜 := ℂ), e3, inner_add_right, map_add, e4]
      have hcn : 0 ≤ ‖c‖ ^ 2 := by positivity
      nlinarith
    have hre : (1/2) * frob (σ - ρ) ^ 2 - 2 * fwAccuracy η - RCLike.re (inner ℂ a b) ≤ sInf S :=
      le_csInf hSne (by rintro _ ⟨ψ, hψ, rfl⟩; exact hinner ψ hψ)
    have hupd : vec (fwUpdate (t+1) σ ω - ρ) = a - ((2 / ((t:ℝ) + 3) : ℝ) : ℂ) • b := by
      have : fwUpdate (t+1) σ ω - ρ = (σ - ρ) - ((2 / ((t:ℝ) + 3) : ℝ) : ℂ) • (σ - ω) := by
        unfold fwUpdate
        have hc : (2 / (((t+1 : ℕ) : ℂ) + 2)) = ((2 / ((t:ℝ) + 3) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hc, sub_smul, one_smul, smul_sub]
        abel
      rw [this, vec_sub, vec_smul]
    rw [← norm_vec, hupd, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hγ0, show frob (σ - ρ) = ‖a‖ from (norm_vec _).symm]
    have hre' : RCLike.re (((2 / ((t:ℝ) + 3) : ℝ) : ℂ) * inner ℂ a b) =
        (2 / ((t:ℝ) + 3)) * RCLike.re (inner ℂ a b) := by
      show ((((2 / ((t:ℝ) + 3) : ℝ) : ℂ) * inner ℂ a b)).re = (2 / ((t:ℝ) + 3)) * (inner ℂ a b).re
      exact Complex.re_ofReal_mul _ _
    rw [hre']
    rw [show frob (σ - ρ) = ‖a‖ from (norm_vec _).symm] at hre
    have hb4 : ‖b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_left hb4 (sq_nonneg (2 / ((t:ℝ) + 3)))]

end FW58

theorem solution (d : ℕ) (hd : 0 < d) (ρ : Bip d) (hρ : ρ.IsHermitian) (hnorm : frob ρ ≤ 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (P : RAMProgram) (ell : ℕ)
    (hell : (fwIterations η : ℝ) * (3:ℝ)^(-(ell : ℤ)) ≤ 1/3)
    (tapes : ℕ → ℕ → RandomTape) (hgood : fwGoodEvent P η ρ ell tapes)
    (t : ℕ) (ht : t+1 < fwIterations η) :
    potential ρ (fwState P η ρ ell tapes (t+1)) - 2*fwAccuracy η ≤
      (1 - 2/((t:ℝ)+3)) * (potential ρ (fwState P η ρ ell tapes t) - 2*fwAccuracy η) +
        2*(2/((t:ℝ)+3))^2 :=
  FW58.main d hd ρ hnorm η hη P ell tapes hgood t ht
