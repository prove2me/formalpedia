-- Prove2me | solution 1 for Ma2026.thm_direct
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-17T21:00:20.8996+00:00
-- url     : https://prove2.me/submissions/93d55c84-0a86-4bc6-a92a-49bba7120235

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
namespace Ma2026
open Matrix
open scoped ComplexOrder

lemma cs_dot {n : Type*} [Fintype n] (a b : n → ℂ) :
    Complex.normSq (star b ⬝ᵥ a) ≤ (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
  have h := inner_mul_inner_self_le (𝕜 := ℂ) (WithLp.toLp 2 b) (WithLp.toLp 2 a)
  simp only [EuclideanSpace.inner_eq_star_dotProduct] at h
  have h2 : b ⬝ᵥ star a = star (star b ⬝ᵥ a) := by
    simp [dotProduct, mul_comm]
  rw [dotProduct_comm a (star b), h2, norm_star, dotProduct_comm b (star b),
    dotProduct_comm a (star a), RCLike.re_to_complex, RCLike.re_to_complex] at h
  rw [Complex.normSq_eq_norm_sq, sq]
  linarith

lemma vmv_mulVec {n : Type*} [Fintype n] (a b x : n → ℂ) :
    vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc,
    mul_comm, mul_left_comm]

open scoped MatrixOrder in
lemma psd_sub_vecMulVec {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P.PosSemidef) (u : n → ℂ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε * (star u ⬝ᵥ P *ᵥ u).re ≤ 1) :
    (P - (ε : ℂ) • vecMulVec (P *ᵥ u) (star (P *ᵥ u))).PosSemidef := by
  have hR : ((ε : ℂ) • vecMulVec (P *ᵥ u) (star (P *ᵥ u))).PosSemidef :=
    (posSemidef_vecMulVec_self_star (P *ᵥ u)).smul (Complex.zero_le_real.mpr hε0)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hP.1.sub hR.1) fun x => ?_
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have e1 : ∀ x y : n → ℂ, star x ⬝ᵥ (P *ᵥ y) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    intro x y
    rw [hB, ← Matrix.mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  set a := B *ᵥ x with ha
  set b := B *ᵥ u with hb
  have hxw : star x ⬝ᵥ (P *ᵥ u) = star a ⬝ᵥ b := e1 x u
  have hsa : star x ⬝ᵥ (P *ᵥ x) = star a ⬝ᵥ a := e1 x x
  have hsb : star u ⬝ᵥ (P *ᵥ u) = star b ⬝ᵥ b := e1 u u
  have hnn : 0 ≤ star a ⬝ᵥ a := hsa ▸ hP.dotProduct_mulVec_nonneg x
  have hnn' : 0 ≤ star b ⬝ᵥ b := hsb ▸ hP.dotProduct_mulVec_nonneg u
  have hcs := cs_dot b a
  have hwx : star (P *ᵥ u) ⬝ᵥ x = star (star a ⬝ᵥ b) := by
    rw [← hxw, star_dotProduct]
  have hS : star (star a ⬝ᵥ b) * (star a ⬝ᵥ b) = (Complex.normSq (star a ⬝ᵥ b) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hre : star a ⬝ᵥ a = ((star a ⬝ᵥ a).re : ℂ) := by
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp hnn
    apply Complex.ext <;> simp [← h2]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, vmv_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hwx, hxw, hsa, smul_eq_mul, smul_eq_mul]
  rw [hsb] at hε
  have hsa0 : 0 ≤ (star a ⬝ᵥ a).re := (Complex.nonneg_iff.mp hnn).1
  have hkey : 0 ≤ (star a ⬝ᵥ a).re - ε * Complex.normSq (star a ⬝ᵥ b) := by
    have h1 : ε * Complex.normSq (star a ⬝ᵥ b) ≤ ε * ((star b ⬝ᵥ b).re * (star a ⬝ᵥ a).re) :=
      mul_le_mul_of_nonneg_left hcs hε0
    have h2 : ε * ((star b ⬝ᵥ b).re * (star a ⬝ᵥ a).re) ≤ (star a ⬝ᵥ a).re := by
      nlinarith
    linarith
  have : (star a ⬝ᵥ a) - (ε : ℂ) * (star (star a ⬝ᵥ b) * (star a ⬝ᵥ b)) =
      (((star a ⬝ᵥ a).re - ε * Complex.normSq (star a ⬝ᵥ b) : ℝ) : ℂ) := by
    rw [hS]; push_cast; rw [← hre]
  rw [this]
  exact Complex.zero_le_real.mpr hkey

lemma mem_range_iff {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P.PosSemidef) (v : n → ℂ) :
    v ∈ LinearMap.range P.mulVecLin ↔ ∀ z, P *ᵥ z = 0 → star z ⬝ᵥ v = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ z hz
    have h1 : star z ᵥ* P = 0 := by
      have := star_mulVec P z
      rw [hP.1.eq, hz] at this
      simpa using this.symm
    simp only [Matrix.mulVecLin_apply]
    rw [dotProduct_mulVec, h1, zero_dotProduct]
  · intro h
    by_contra hv
    obtain ⟨f, hfv, hle⟩ := Submodule.exists_le_ker_of_notMem hv
    set c : n → ℂ := fun i => f (Pi.single i 1) with hc
    have hf : ∀ x, f x = ∑ i, x i * c i := by
      intro x
      have hs : ∀ i : n, (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 := by
        intro i; ext j; simp [Pi.single_apply, eq_comm]
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [hc, hs, smul_eq_mul]
    have h0 : ∀ u, ∑ i, (P *ᵥ u) i * c i = 0 := by
      intro u
      rw [← hf]
      exact hle ⟨u, rfl⟩
    have hz : star (star c) ⬝ᵥ (P *ᵥ star c) = 0 := by
      have := h0 (star c)
      simpa [dotProduct, mul_comm] using this
    have hz' : P *ᵥ star c = 0 := (hP.dotProduct_mulVec_zero_iff _).mp hz
    have := h (star c) hz'
    apply hfv
    rw [hf]
    simpa [dotProduct, mul_comm] using this

lemma realpart_orth {n : Type*} [Fintype n] (P : Matrix n n ℂ) (v : n → ℝ) :
    (∀ z, P *ᵥ z = 0 → star z ⬝ᵥ realVec v = 0) ↔
      ∀ z, P *ᵥ z = 0 → ∑ i, (z i).re * v i = 0 := by
  have key : ∀ z : n → ℂ, (star z ⬝ᵥ realVec v).re = ∑ i, (z i).re * v i := by
    intro z
    simp [dotProduct, realVec, Complex.re_sum]
  have key2 : ∀ z : n → ℂ, (star z ⬝ᵥ realVec v).im = - ∑ i, (z i).im * v i := by
    intro z
    simp [dotProduct, realVec, Complex.im_sum, Finset.sum_neg_distrib]
  constructor
  · intro h z hz
    have := congrArg Complex.re (h z hz)
    rw [key] at this
    simpa using this
  · intro h z hz
    apply Complex.ext
    · rw [key]; simpa using h z hz
    · rw [key2]
      have h' := h ((-Complex.I) • z) (by rw [Matrix.mulVec_smul, hz, smul_zero])
      have h'' : ∑ i, (z i).im * v i = 0 := by simpa using h'
      simp [h'']

lemma C_iff_V {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (∀ v : n → ℝ, realVec v ∈ LinearMap.range P.mulVecLin →
        realVec v ∈ LinearMap.range Q.mulVecLin → v = 0) ↔
      ∀ v : n → ℝ, (∀ z, P *ᵥ z = 0 → ∑ i, (z i).re * v i = 0) →
        (∀ z, Q *ᵥ z = 0 → ∑ i, (z i).re * v i = 0) → v = 0 := by
  constructor
  · intro h v h1 h2
    exact h v ((mem_range_iff hP _).mpr ((realpart_orth P v).mpr h1))
      ((mem_range_iff hQ _).mpr ((realpart_orth Q v).mpr h2))
  · intro h v h1 h2
    exact h v ((realpart_orth P v).mp ((mem_range_iff hP _).mp h1))
      ((realpart_orth Q v).mp ((mem_range_iff hQ _).mp h2))

lemma S_iff_V {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n ℂ) :
    Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((LinearMap.ker P.mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker Q.mulVecLin : Set (n → ℂ)))) = ⊤ ↔
      ∀ v : n → ℝ, (∀ z, P *ᵥ z = 0 → ∑ i, (z i).re * v i = 0) →
        (∀ z, Q *ᵥ z = 0 → ∑ i, (z i).re * v i = 0) → v = 0 := by
  constructor
  · intro hS v h1 h2
    let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => w ⬝ᵥ v
        map_add' := fun a b => add_dotProduct a b v
        map_smul' := fun r a => by simp [smul_dotProduct] }
    have hle : Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((LinearMap.ker P.mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker Q.mulVecLin : Set (n → ℂ)))) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro w ⟨z, hz | hz, rfl⟩
      · have := h1 z (by simpa using hz)
        simpa [φ, dotProduct] using this
      · have := h2 z (by simpa using hz)
        simpa [φ, dotProduct] using this
    rw [hS] at hle
    funext i
    have := hle (Submodule.mem_top : (Pi.single i (1 : ℝ) : n → ℝ) ∈ ⊤)
    simpa [φ, dotProduct, Pi.single_apply] using this
  · intro hV
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set v : n → ℝ := fun i => f (Pi.single i 1) with hv
    have hfx : ∀ w, f w = ∑ i, w i * v i := by
      intro w
      have hs : ∀ i : n, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
        intro i; ext j; simp [Pi.single_apply, eq_comm]
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      simp [hv, hs, smul_eq_mul]
    have hker : ∀ z : n → ℂ, (z ∈ (LinearMap.ker P.mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker Q.mulVecLin : Set (n → ℂ))) → ∑ i, (z i).re * v i = 0 := by
      intro z hz
      have hmem : (fun i => (z i).re) ∈ Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((LinearMap.ker P.mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker Q.mulVecLin : Set (n → ℂ)))) := Submodule.subset_span ⟨z, hz, rfl⟩
      have := hle hmem
      rw [LinearMap.mem_ker, hfx] at this
      exact this
    have hv0 : v = 0 := hV v (fun z hz => hker z (Or.inl (by simpa using hz)))
      (fun z hz => hker z (Or.inr (by simpa using hz)))
    apply hf0
    refine LinearMap.ext fun w => ?_
    rw [hfx]
    simp [hv0]

open scoped MatrixOrder in
lemma toC_psd {n : Type*} [Fintype n] [DecidableEq n] {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    (toC D).PosSemidef := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  have : toC D = (toC R)ᴴ * toC R := by
    rw [hR]
    ext i j
    simp [toC, Matrix.mul_apply, conjTranspose_apply]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma min_iff_V {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (X : Matrix n n ℝ)
    (hX : IsRealMajorant A B X) :
    IsMinRealMajorant A B X ↔
      ∀ v : n → ℝ, (∀ z, (toC X - A) *ᵥ z = 0 → ∑ i, (z i).re * v i = 0) →
        (∀ z, (toC X - B) *ᵥ z = 0 → ∑ i, (z i).re * v i = 0) → v = 0 := by
  obtain ⟨hXs, hP, hQ⟩ := hX
  constructor
  · intro hM v h1 h2
    by_contra hv
    obtain ⟨uP, huP⟩ := (mem_range_iff hP _).mpr ((realpart_orth _ v).mpr h1)
    obtain ⟨uQ, huQ⟩ := (mem_range_iff hQ _).mpr ((realpart_orth _ v).mpr h2)
    simp only [Matrix.mulVecLin_apply] at huP huQ
    have ha : 0 ≤ (star uP ⬝ᵥ (toC X - A) *ᵥ uP).re :=
      (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg uP)).1
    have hb : 0 ≤ (star uQ ⬝ᵥ (toC X - B) *ᵥ uQ).re :=
      (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg uQ)).1
    set a := (star uP ⬝ᵥ (toC X - A) *ᵥ uP).re with hadef
    set b := (star uQ ⬝ᵥ (toC X - B) *ᵥ uQ).re with hbdef
    have hden : 0 < 1 + a + b := by linarith
    set ε : ℝ := 1 / (1 + a + b) with hε
    have hεpos : 0 < ε := by positivity
    have hεa : ε * a ≤ 1 := by
      rw [hε, one_div_mul_eq_div, div_le_one hden]; linarith
    have hεb : ε * b ≤ 1 := by
      rw [hε, one_div_mul_eq_div, div_le_one hden]; linarith
    have hvv : toC (ε • vecMulVec v v) = (ε : ℂ) • vecMulVec (realVec v) (star (realVec v)) := by
      ext i j
      simp [toC, realVec, vecMulVec_apply]
    have hYA : toC (X - ε • vecMulVec v v) - A =
        (toC X - A) - (ε : ℂ) • vecMulVec ((toC X - A) *ᵥ uP) (star ((toC X - A) *ᵥ uP)) := by
      rw [huP, ← hvv]
      simp [toC, Matrix.map_sub]
      abel
    have hYB : toC (X - ε • vecMulVec v v) - B =
        (toC X - B) - (ε : ℂ) • vecMulVec ((toC X - B) *ᵥ uQ) (star ((toC X - B) *ᵥ uQ)) := by
      rw [huQ, ← hvv]
      simp [toC, Matrix.map_sub]
      abel
    have hvsymm : (vecMulVec v v).IsSymm := by
      ext i j
      simp [vecMulVec_apply, mul_comm]
    have hY : IsRealMajorant A B (X - ε • vecMulVec v v) :=
      ⟨hXs.sub (hvsymm.smul ε), by rw [hYA]; exact psd_sub_vecMulVec hP uP ε hεpos.le hεa,
        by rw [hYB]; exact psd_sub_vecMulVec hQ uQ ε hεpos.le hεb⟩
    have hle : (X - (X - ε • vecMulVec v v)).PosSemidef := by
      have h0 : (vecMulVec v (star v)).PosSemidef := posSemidef_vecMulVec_self_star v
      have h1 : (ε • vecMulVec v (star v)).PosSemidef := h0.smul hεpos.le
      simpa using h1
    have hEq := hM.2 _ hY hle
    have hz : ε • vecMulVec v v = 0 := by
      have := congrArg (fun Z => X - Z) hEq
      simp only [sub_sub_cancel] at this
      simpa using this
    apply hv
    funext i
    have := congrFun (congrFun hz i) i
    simp [vecMulVec_apply, hεpos.ne'] at this
    simpa using this
  · intro hV
    refine ⟨⟨hXs, hP, hQ⟩, fun Y hY hXY => ?_⟩
    obtain ⟨hYs, hYA, hYB⟩ := hY
    have hDc : (toC (X - Y)).PosSemidef := toC_psd hXY
    have hCY : ∀ A' : Matrix n n ℂ, toC Y - A' = (toC X - A') - toC (X - Y) := by
      intro A'
      simp [toC, Matrix.map_sub]
    have key : ∀ A' : Matrix n n ℂ, (toC Y - A').PosSemidef → ∀ z : n → ℂ,
        (toC X - A') *ᵥ z = 0 → (X - Y) *ᵥ (fun i => (z i).re) = 0 := by
      intro A' hYA' z hz
      have hq := hYA'.dotProduct_mulVec_nonneg z
      rw [hCY A', Matrix.sub_mulVec, hz, zero_sub, dotProduct_neg] at hq
      have hs := hDc.dotProduct_mulVec_nonneg z
      have h0 : star z ⬝ᵥ toC (X - Y) *ᵥ z = 0 := le_antisymm (neg_nonneg.mp hq) hs
      have h00 := (hDc.dotProduct_mulVec_zero_iff z).mp h0
      funext i
      have := congrArg Complex.re (congrFun h00 i)
      simpa [Matrix.mulVec, dotProduct, toC, Complex.re_sum] using this
    have hrow : ∀ i, (fun j => (X - Y) i j) = 0 := by
      intro i
      refine hV _ (fun z hz => ?_) (fun z hz => ?_)
      · have := congrFun (key A hYA z hz) i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      · have := congrFun (key B hYB z hz) i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    have : X - Y = 0 := by
      ext i j
      exact congrFun (hrow i) j
    exact (sub_eq_zero.mp this).symm

theorem thm_direct {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : Matrix n n ℝ) (hX : IsRealMajorant A B X) :
    (IsMinRealMajorant A B X ↔
      ∀ v : n → ℝ, realVec v ∈ LinearMap.range (toC X - A).mulVecLin →
        realVec v ∈ LinearMap.range (toC X - B).mulVecLin → v = 0) ∧
    ((∀ v : n → ℝ, realVec v ∈ LinearMap.range (toC X - A).mulVecLin →
        realVec v ∈ LinearMap.range (toC X - B).mulVecLin → v = 0) ↔
      Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((LinearMap.ker (toC X - A).mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker (toC X - B).mulVecLin : Set (n → ℂ)))) = ⊤) := by
  have hC := C_iff_V hX.2.1 hX.2.2
  exact ⟨(min_iff_V A B X hX).trans hC.symm, hC.trans (S_iff_V _ _).symm⟩

theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : Matrix n n ℝ) (hX : IsRealMajorant A B X) :
    (IsMinRealMajorant A B X ↔
      ∀ v : n → ℝ, realVec v ∈ LinearMap.range (toC X - A).mulVecLin →
        realVec v ∈ LinearMap.range (toC X - B).mulVecLin → v = 0) ∧
    ((∀ v : n → ℝ, realVec v ∈ LinearMap.range (toC X - A).mulVecLin →
        realVec v ∈ LinearMap.range (toC X - B).mulVecLin → v = 0) ↔
      Submodule.span ℝ ((fun z : n → ℂ => fun i => (z i).re) ''
        ((LinearMap.ker (toC X - A).mulVecLin : Set (n → ℂ)) ∪
          (LinearMap.ker (toC X - B).mulVecLin : Set (n → ℂ)))) = ⊤) := by
  apply @Ma2026.thm_direct <;> assumption

end Ma2026
