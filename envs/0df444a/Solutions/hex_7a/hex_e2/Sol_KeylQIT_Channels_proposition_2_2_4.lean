-- Prove2me | solution 1 for KeylQIT.Channels.proposition_2_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:28:11.219025+00:00
-- url     : https://prove2.me/submissions/6f9c2b33-1215-4556-a1bf-b544dcb4bb53

import Mathlib
import Definitions.hex_7f.hex_99.Def_KeylQIT_Channels_IsHybridState

open scoped Matrix ComplexOrder

theorem solution {X m : Type} [Fintype X] [DecidableEq X] [Fintype m] [DecidableEq m]
    (B : StarSubalgebra ℂ (Matrix m m ℂ)) (ρ : (X → B) →ₗ[ℂ] ℂ)
    (hρ : KeylQIT.Channels.IsHybridState B ρ) :
    ∃ (lam : X → ℝ) (ρA : X → (X → ℂ) →ₗ[ℂ] ℂ) (ρB : X → (B →ₗ[ℂ] ℂ)),
      (∀ j, 0 < lam j) ∧ (∀ j, KeylQIT.Channels.IsClassicalState (ρA j)) ∧
      (∀ j, KeylQIT.Channels.IsStateOn B (ρB j)) ∧
      ∀ f : X → B, ρ f = ∑ j, (lam j : ℂ) * KeylQIT.Channels.productState B (ρA j) (ρB j) f := by
  classical
  obtain ⟨hρpos, hρ1⟩ := hρ
  -- Block functionals φ_j(b) = ρ(single j b)
  set φ : X → (B →ₗ[ℂ] ℂ) := fun j =>
    ρ.comp (LinearMap.single ℂ (fun _ : X => B) j) with hφdef
  have hφ_apply : ∀ (j : X) (b : B), φ j b = ρ (Pi.single (M := fun _ : X => B) j b) := by
    intro j b
    simp [hφdef]
  have hφ_pos : ∀ (j : X) (b : B), (b : Matrix m m ℂ).PosSemidef → 0 ≤ φ j b := by
    intro j b hb
    rw [hφ_apply]
    apply hρpos
    intro x
    by_cases hx : x = j
    · subst hx
      rw [Pi.single_eq_same]
      exact hb
    · rw [Pi.single_eq_of_ne hx]
      simp only [ZeroMemClass.coe_zero]
      exact Matrix.PosSemidef.zero
  have hsingle_one_psd : ∀ j : X, ∀ x : X,
      (((Pi.single (M := fun _ : X => B) j (1 : B)) x : B) : Matrix m m ℂ).PosSemidef := by
    intro j x
    by_cases hx : x = j
    · subst hx
      rw [Pi.single_eq_same]
      simp only [OneMemClass.coe_one]
      exact Matrix.PosSemidef.one
    · rw [Pi.single_eq_of_ne hx]
      simp only [ZeroMemClass.coe_zero]
      exact Matrix.PosSemidef.zero
  have hφ1_nonneg : ∀ j : X, 0 ≤ φ j 1 := by
    intro j
    rw [hφ_apply]
    exact hρpos _ (hsingle_one_psd j)
  set wt : X → ℝ := fun j => (φ j 1).re with hwtdef
  have hwt_nonneg : ∀ j, 0 ≤ wt j := by
    intro j
    have h := (Complex.le_def.mp (hφ1_nonneg j)).1
    simpa [hwtdef] using h
  have hφ1_eq : ∀ j, φ j 1 = (wt j : ℂ) := by
    intro j
    have h2 := Complex.le_def.mp (hφ1_nonneg j)
    apply Complex.ext
    · simp [hwtdef]
    · simp only [Complex.ofReal_im]
      exact h2.2.symm
  have hdecomp : ∀ f : X → B, ρ f = ∑ j, φ j (f j) := by
    intro f
    have hf : f = ∑ j, Pi.single (M := fun _ : X => B) j (f j) :=
      (LinearMap.sum_single_apply (φ := fun _ : X => B) f).symm
    rw [hf, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hfj : (∑ k, Pi.single (M := fun _ : X => B) k (f k)) j = f j := by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · exact Pi.single_eq_same (M := fun _ : X => B) j (f j)
      · intro k _ hk
        exact Pi.single_eq_of_ne (M := fun _ : X => B) (fun h => hk h.symm) (f k)
      · simp
    rw [hfj]
    exact (hφ_apply j (f j)).symm
  have hsum_wt : ∑ j, wt j = 1 := by
    have h := hdecomp 1
    rw [hρ1] at h
    have h2 : ((∑ j, φ j ((1 : X → B) j))).re = 1 := by
      rw [← h]
      simp
    have h3 : ((∑ j, φ j ((1 : X → B) j))).re = ∑ j, wt j := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [hwtdef]
    rw [h3] at h2
    exact h2
  -- Bound lemma: Hermitian matrices are dominated by a scalar multiple of 1
  have hbound : ∀ A : Matrix m m ℂ, A.IsHermitian →
      ∃ r : ℝ, 0 ≤ r ∧ ((r : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef ∧
        ((r : ℂ) • (1 : Matrix m m ℂ) + A).PosSemidef := by
    intro A hA
    classical
    set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ) with hUdef
    set lamv : m → ℝ := hA.eigenvalues with hlamdef
    have hUunit : U ∈ Matrix.unitaryGroup m ℂ := hA.eigenvectorUnitary.property
    have hUstar2 : U * star U = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp hUunit
      simpa [U] using h
    have hAeq : A = U * Matrix.diagonal (fun i => (lamv i : ℂ)) * star U := by
      rw [hA.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      congr 2
    refine ⟨∑ i, |lamv i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_, ?_⟩
    · have hdiag : Matrix.diagonal (fun i => (((∑ j, |lamv j|) - lamv i : ℝ) : ℂ))
          = ((∑ j, |lamv j| : ℝ) : ℂ) • (1 : Matrix m m ℂ) -
            Matrix.diagonal (fun i => (lamv i : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have heq : ((∑ i, |lamv i| : ℝ) : ℂ) • (1 : Matrix m m ℂ) - A
          = U * Matrix.diagonal (fun i => (((∑ j, |lamv j|) - lamv i : ℝ) : ℂ)) * star U := by
        rw [hAeq, hdiag, Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        · rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; simp [hUstar2]
      rw [heq]
      have hpsd : (Matrix.diagonal (fun i => (((∑ j, |lamv j|) - lamv i : ℝ) : ℂ))).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        have hle : lamv i ≤ ∑ j, |lamv j| :=
          (le_abs_self _).trans
            (Finset.single_le_sum (f := fun j => |lamv j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
        exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle)
      exact hpsd.mul_mul_conjTranspose_same U
    · have hdiag : Matrix.diagonal (fun i => (((∑ j, |lamv j|) + lamv i : ℝ) : ℂ))
          = ((∑ j, |lamv j| : ℝ) : ℂ) • (1 : Matrix m m ℂ) +
            Matrix.diagonal (fun i => (lamv i : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have heq : ((∑ i, |lamv i| : ℝ) : ℂ) • (1 : Matrix m m ℂ) + A
          = U * Matrix.diagonal (fun i => (((∑ j, |lamv j|) + lamv i : ℝ) : ℂ)) * star U := by
        rw [hAeq, hdiag, Matrix.mul_add, Matrix.add_mul]
        congr 1
        rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; simp [hUstar2]
      rw [heq]
      have hpsd : (Matrix.diagonal (fun i => (((∑ j, |lamv j|) + lamv i : ℝ) : ℂ))).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        have hle : -lamv i ≤ ∑ j, |lamv j| :=
          (neg_le_abs _).trans
            (Finset.single_le_sum (f := fun j => |lamv j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
        exact Complex.zero_le_real.mpr (by linarith [hle] : (0 : ℝ) ≤ (∑ j, |lamv j|) + lamv i)
      exact hpsd.mul_mul_conjTranspose_same U
  -- Vanishing lemma
  have hvanish : ∀ j : X, wt j = 0 → φ j = 0 := by
    intro j hj0
    have hφ1_zero : φ j 1 = 0 := by
      rw [hφ1_eq j, hj0]
      simp
    have hself : ∀ b : B, IsSelfAdjoint b → φ j b = 0 := by
      intro b hb
      have hbmat : IsSelfAdjoint (b : Matrix m m ℂ) := by
        have h1 : star (b : Matrix m m ℂ) = ((star b : B) : Matrix m m ℂ) := by simp
        have h2 : star b = b := hb
        have h3 : star (b : Matrix m m ℂ) = (b : Matrix m m ℂ) := by rw [h1, h2]
        exact h3
      letI := Matrix.instPartialOrder (n := m) (𝕜 := ℂ)
      letI : StarOrderedRing (Matrix m m ℂ) := Matrix.instStarOrderedRing
      letI : NonnegSpectrumClass ℝ (Matrix m m ℂ) := Matrix.instNonnegSpectrumClass
      have hclosed : IsClosed (B : Set (Matrix m m ℂ)) :=
        Submodule.closed_of_finiteDimensional B.toSubalgebra.toSubmodule
      haveI : Fact (IsClosed (B : Set (Matrix m m ℂ))) := ⟨hclosed⟩
      set A : Matrix m m ℂ := (b : Matrix m m ℂ) with hAdef
      have hdecompA : A⁺ - A⁻ = A := CFC.posPart_sub_negPart A hbmat
      have hpos_psd : (A⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)
      have hneg_psd : (A⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)
      have hmem_pos : A⁺ ∈ B := cfcₙ_mem (s := B) (𝕜 := ℝ) (𝕜' := ℂ) (·⁺ : ℝ → ℝ) b.2
      have hmem_neg : A⁻ ∈ B := cfcₙ_mem (s := B) (𝕜 := ℝ) (𝕜' := ℂ) (·⁻ : ℝ → ℝ) b.2
      set bp : B := ⟨A⁺, hmem_pos⟩ with hbp
      set bn : B := ⟨A⁻, hmem_neg⟩ with hbn
      have hbp_psd : (bp : Matrix m m ℂ).PosSemidef := hpos_psd
      have hbn_psd : (bn : Matrix m m ℂ).PosSemidef := hneg_psd
      have hb_eq : b = bp - bn := by
        apply Subtype.ext
        simp only [hbp, hbn, Subalgebra.coe_sub, Subtype.coe_mk]
        exact hdecompA.symm
      -- bound bp + bn
      have hherm : (A⁺ + A⁻).IsHermitian := (hpos_psd.add hneg_psd).isHermitian
      obtain ⟨r, hr0, hrminus, -⟩ := hbound (A⁺ + A⁻) hherm
      set d : B := (r : ℂ) • (1 : B) - (bp + bn) with hddef
      have hd_psd : (d : Matrix m m ℂ).PosSemidef := by
        have hcoe : (d : Matrix m m ℂ) = (r : ℂ) • (1 : Matrix m m ℂ) - (A⁺ + A⁻) := by
          simp [hddef, hbp, hbn]
        rw [hcoe]
        exact hrminus
      have hd_nonneg : 0 ≤ φ j d := hφ_pos j d hd_psd
      have hd_eq : φ j d = - φ j bp - φ j bn := by
        simp only [hddef, map_sub, map_add, map_smul, hφ1_zero, smul_zero, zero_sub]
        ring
      have hbp_nonneg : 0 ≤ φ j bp := hφ_pos j bp hbp_psd
      have hbn_nonneg : 0 ≤ φ j bn := hφ_pos j bn hbn_psd
      have hle0 : φ j bp + φ j bn ≤ 0 := by
        rw [hd_eq] at hd_nonneg
        have h := neg_nonpos.mpr hd_nonneg
        have h' : φ j bn + φ j bp ≤ 0 := by simpa using h
        rwa [add_comm]
      have hbp0 : φ j bp = 0 :=
        le_antisymm ((le_add_of_nonneg_right hbn_nonneg).trans hle0) hbp_nonneg
      have hbn0 : φ j bn = 0 := by
        have hle : φ j bn ≤ 0 := by
          have h2 : φ j bn ≤ φ j bp + φ j bn := le_add_of_nonneg_left hbp_nonneg
          exact h2.trans hle0
        exact le_antisymm hle hbn_nonneg
      rw [hb_eq, map_sub, hbp0, hbn0, sub_zero]
    apply LinearMap.ext
    intro b
    simp only [LinearMap.zero_apply]
    -- decompose b into self-adjoint parts
    set s : B := (2 : ℂ)⁻¹ • (b + star b) with hsdef
    set u : B := (-Complex.I) • ((2 : ℂ)⁻¹ • (b - star b)) with hudef
    have hs_sa : IsSelfAdjoint s := by
      have hstar : star s = s := by
        simp only [hsdef, star_smul, star_add, star_star]
        rw [add_comm]
        congr 1 <;> simp [Complex.star_def]
      exact hstar
    have hu_sa : IsSelfAdjoint u := by
      have hstar : star u = u := by
        simp only [hudef, star_smul, star_sub, star_star, Complex.star_def]
        have hIc : (starRingEnd ℂ) (-Complex.I) = Complex.I := by simp
        have h2c : (starRingEnd ℂ) ((2:ℂ)⁻¹) = ((2:ℂ)⁻¹) := by norm_num [Complex.ext_iff]
        rw [hIc, h2c, smul_sub, smul_sub]
        module
      exact hstar
    have hb_eq2 : b = s + Complex.I • u := by
      simp only [hsdef, hudef]
      rw [smul_sub, smul_smul]
      have h1 : Complex.I * (-Complex.I) = 1 := by simp
      rw [h1, one_smul]
      module
    have h1 : φ j (s + Complex.I • u) = 0 := by
      rw [map_add, hself s hs_sa, map_smul, hself u hu_sa]
      simp
    rw [hb_eq2]
    exact h1
  -- Choose j0 with wt j0 > 0
  obtain ⟨j0, hj0wt⟩ : ∃ j0, 0 < wt j0 := by
    by_contra hcon
    push_neg at hcon
    have hzero : ∀ j, wt j = 0 := fun j => le_antisymm (hcon j) (hwt_nonneg j)
    rw [Finset.sum_eq_zero (fun j _ => hzero j)] at hsum_wt
    norm_num at hsum_wt
  have hcard_pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨j0⟩
  set N : ℝ := (Fintype.card X : ℝ) with hNdef
  have hN_pos : 0 < N := by rw [hNdef]; exact_mod_cast hcard_pos
  set Zfin : Finset X := Finset.univ.filter (fun j => wt j = 0) with hZdef
  set Z : ℝ := (Zfin.card : ℝ) with hZdef2
  have hZ_le_N : Z ≤ N := by
    have hcard : Zfin.card ≤ Fintype.card X := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_le _ _
    rw [hZdef2, hNdef]
    exact_mod_cast hcard
  have hZ_nonneg : 0 ≤ Z := Nat.cast_nonneg _
  set c : ℝ := wt j0 / (2 * N) with hcdef
  have hc_pos : 0 < c := by positivity
  have hZc_lt : Z * c < wt j0 := by
    have hNc : N * c = wt j0 / 2 := by
      rw [hcdef]; field_simp
    have h1 : Z * c ≤ N * c :=
      mul_le_mul_of_nonneg_right hZ_le_N hc_pos.le
    rw [hNc] at h1
    linarith [hj0wt]
  set ψ : B →ₗ[ℂ] ℂ := (((wt j0)⁻¹ : ℝ) : ℂ) • φ j0 with hψdef
  have hψ_state : KeylQIT.Channels.IsStateOn B ψ := by
    constructor
    · intro b hb
      simp only [hψdef, LinearMap.smul_apply, smul_eq_mul]
      exact Left.mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hj0wt.le)) (hφ_pos j0 b hb)
    · simp only [hψdef, LinearMap.smul_apply, smul_eq_mul, hφ1_eq]
      have hne : (wt j0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hj0wt
      rw [Complex.ofReal_inv]
      exact inv_mul_cancel₀ hne
  have hψ_mul : ∀ b : B, (wt j0 : ℂ) * ψ b = φ j0 b := by
    intro b
    have hne : (wt j0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hj0wt
    simp only [hψdef, LinearMap.smul_apply, smul_eq_mul]
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  set lam : X → ℝ := fun j => if wt j = 0 then c else if j = j0 then wt j - Z * c else wt j with hlamdef
  set ρB : X → (B →ₗ[ℂ] ℂ) := fun j => if wt j = 0 then ψ else (((wt j)⁻¹ : ℝ) : ℂ) • φ j with hρBdef
  set ρA : X → (X → ℂ) →ₗ[ℂ] ℂ := fun j =>
    if wt j = 0 then LinearMap.proj j0 else LinearMap.proj j with hρAdef
  have hlam_pos : ∀ j, 0 < lam j := by
    intro j
    by_cases hj0z : wt j = 0
    · simp [hlamdef, hj0z, hc_pos]
    · by_cases hjj : j = j0
      · have hwj : 0 < wt j := lt_of_le_of_ne (hwt_nonneg j) (Ne.symm hj0z)
        have hwjj : wt j = wt j0 := by rw [hjj]
        simp only [hlamdef, if_neg hj0z, if_pos hjj]
        rw [hwjj] at hwj ⊢
        linarith [hZc_lt]
      · simp [hlamdef, hj0z, hjj]
        exact lt_of_le_of_ne (hwt_nonneg j) (Ne.symm hj0z)
  have hρB_state : ∀ j, KeylQIT.Channels.IsStateOn B (ρB j) := by
    intro j
    by_cases hj : wt j = 0
    · simp [hρBdef, hj, hψ_state]
    · have hwtnz : (wt j)⁻¹ ≥ 0 := inv_nonneg.mpr (hwt_nonneg j)
      constructor
      · intro b hb
        simp only [hρBdef, if_neg hj, LinearMap.smul_apply, smul_eq_mul]
        exact Left.mul_nonneg (Complex.zero_le_real.mpr hwtnz) (hφ_pos j b hb)
      · simp only [hρBdef, if_neg hj, LinearMap.smul_apply, smul_eq_mul, hφ1_eq]
        have hne : (wt j : ℂ) ≠ 0 := by exact_mod_cast hj
        rw [Complex.ofReal_inv]
        exact inv_mul_cancel₀ hne
  have hρA_state : ∀ j, KeylQIT.Channels.IsClassicalState (ρA j) := by
    intro j
    by_cases hj : wt j = 0
    · constructor
      · intro f hf
        simp only [hρAdef, if_pos hj, LinearMap.proj_apply]
        exact hf j0
      · simp [hρAdef, hj]
    · constructor
      · intro f hf
        simp only [hρAdef, if_neg hj, LinearMap.proj_apply]
        exact hf j
      · simp [hρAdef, hj]
  have hprod_proj : ∀ (y : X) (σ : B →ₗ[ℂ] ℂ) (f : X → B),
      KeylQIT.Channels.productState B (LinearMap.proj y) σ f = σ (f y) := by
    intro y σ f
    unfold KeylQIT.Channels.productState
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
    · simp
    · intro x _ hx
      simp [LinearMap.proj_apply, Pi.single_apply, if_neg (Ne.symm hx)]
  refine ⟨lam, ρA, ρB, hlam_pos, hρA_state, hρB_state, ?_⟩
  intro f
  rw [hdecomp f]
  have hterm : ∀ j : X, (lam j : ℂ) * KeylQIT.Channels.productState B (ρA j) (ρB j) f
      = φ j (f j) + (if wt j = 0 then (c : ℂ) * ψ (f j0)
          else if j = j0 then -((Z * c : ℝ) : ℂ) * ψ (f j0) else 0) := by
    intro j
    by_cases hjz : wt j = 0
    · have hρAj : ρA j = LinearMap.proj j0 := by simp [hρAdef, hjz]
      have hρBj : ρB j = ψ := by simp [hρBdef, hjz]
      have hlamj : lam j = c := by simp [hlamdef, hjz]
      rw [hρAj, hρBj, hprod_proj, hlamj]
      have hφ0 : φ j (f j) = 0 := by rw [hvanish j hjz]; rfl
      rw [if_pos hjz, hφ0]
      simp
    · by_cases hjj : j = j0
      · have hρAj : ρA j = LinearMap.proj j0 := by simp [hρAdef, hjz, hjj]
        have hρBj : ρB j = ψ := by
          have hρBj0 : ρB j0 = ψ := by
            simp only [hρBdef, if_neg (ne_of_gt hj0wt)]
            rfl
          rw [hjj]
          exact hρBj0
        have hlamj : lam j = wt j - Z * c := by simp only [hlamdef, if_neg hjz, if_pos hjj]
        rw [hρAj, hρBj, hprod_proj, hlamj]
        rw [if_neg hjz, if_pos hjj]
        have h1 : φ j (f j) = (wt j0 : ℂ) * ψ (f j0) := by
          rw [hjj]
          exact (hψ_mul (f j0)).symm
        rw [h1]
        have hcast : ((wt j - Z * c : ℝ) : ℂ) = (wt j0 : ℂ) - ((Z * c : ℝ) : ℂ) := by
          rw [hjj]; push_cast; ring
        rw [hcast]
        ring
      · have hρAj : ρA j = LinearMap.proj j := by simp [hρAdef, hjz]
        have hρBj : ρB j = (((wt j)⁻¹ : ℝ) : ℂ) • φ j := by simp [hρBdef, hjz]
        have hlamj : lam j = wt j := by simp [hlamdef, hjz, hjj]
        rw [hρAj, hρBj, hprod_proj, hlamj]
        rw [if_neg hjz, if_neg hjj]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        have hne : (wt j : ℂ) ≠ 0 := by exact_mod_cast hjz
        rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
  have hcorr : (∑ j : X, (if wt j = 0 then (c : ℂ) * ψ (f j0)
        else if j = j0 then -((Z * c : ℝ) : ℂ) * ψ (f j0) else 0)) = 0 := by
    have hfactor : ∀ j : X, (if wt j = 0 then (c : ℂ) * ψ (f j0)
          else if j = j0 then -((Z * c : ℝ) : ℂ) * ψ (f j0) else 0)
        = (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0) * ψ (f j0) := by
      intro j
      by_cases hjz : wt j = 0
      · rw [if_pos hjz, if_pos hjz]
      · by_cases hjj : j = j0
        · rw [if_neg hjz, if_pos hjj, if_neg hjz, if_pos hjj]
        · rw [if_neg hjz, if_neg hjj, if_neg hjz, if_neg hjj]
          simp
    rw [Finset.sum_congr rfl (fun j _ => hfactor j), ← Finset.sum_mul]
    have hsum0 : (∑ j : X, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0)) = 0 := by
      have hj0notz : wt j0 ≠ 0 := ne_of_gt hj0wt
      have hsum_eq : (∑ j : X, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0))
          = (∑ j ∈ Finset.univ \ Zfin, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0))
            + (∑ j ∈ Zfin, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0)) := by
        rw [Finset.sum_sdiff (Finset.subset_univ Zfin)]
      rw [hsum_eq]
      have hfirst : (∑ j ∈ Zfin, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0))
          = ((Z * c : ℝ) : ℂ) := by
        have h1 : (∑ j ∈ Zfin, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0))
            = (∑ j ∈ Zfin, (c : ℂ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hZdef, Finset.mem_filter] at hj
          rw [if_pos hj.2]
        rw [h1, Finset.sum_const]
        simp only [hZdef2, nsmul_eq_mul]
        push_cast
        ring
      have hsecond : (∑ j ∈ Finset.univ \ Zfin, (if wt j = 0 then (c : ℂ) else if j = j0 then -((Z * c : ℝ) : ℂ) else 0))
          = -((Z * c : ℝ) : ℂ) := by
        have hmem : j0 ∈ Finset.univ \ Zfin := by
          rw [Finset.mem_sdiff, hZdef, Finset.mem_filter]
          simp [hj0notz]
        rw [Finset.sum_eq_single_of_mem j0 hmem]
        · rw [if_neg hj0notz, if_pos rfl]
        · intro x hx hxne
          have hxz : wt x ≠ 0 := by
            rw [Finset.mem_sdiff, hZdef, Finset.mem_filter] at hx
            intro h0
            exact hx.2 ⟨Finset.mem_univ x, h0⟩
          rw [if_neg hxz, if_neg hxne]
      rw [hfirst, hsecond]; simp
    rw [hsum0, zero_mul]
  rw [hcorr, add_zero]
