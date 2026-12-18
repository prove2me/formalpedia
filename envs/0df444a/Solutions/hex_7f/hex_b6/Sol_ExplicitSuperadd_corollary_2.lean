-- Prove2me | solution 1 for ExplicitSuperadd.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:19:18.081958+00:00
-- url     : https://prove2.me/submissions/bfdb9ccd-0d63-413e-9785-a6f75764c633

import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Theorems.hex_79.hex_cc.Thm_ExplicitSuperadd_lemma_3
import Theorems.hex_6f.hex_5b.Thm_ExplicitSuperadd_corollary_1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace C2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma hc_mul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g * hS.cfc h = hS.cfc (fun x => g x * h x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2
  calc (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
        ((hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) *
        diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        simp

lemma hc_congr {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ)
    (hgh : ∀ i, g (hS.eigenvalues i) = h (hS.eigenvalues i)) : hS.cfc g = hS.cfc h := by
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [hgh i]

lemma hc_id {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun x => x) = S := by
  rw [← hS.cfc_eq]
  exact cfc_id' ℝ S hS

lemma hc_one {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 1) = 1 := by
  rw [← hS.cfc_eq]
  exact cfc_const_one ℝ S hS

lemma hc_zero {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 0) = 0 := by
  rw [← hS.cfc_eq]
  exact cfc_const_zero ℝ S

lemma hc_herm {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ) : (hS.cfc g)ᴴ = hS.cfc g := by
  rw [← hS.cfc_eq]
  exact (cfc_predicate g S).star_eq

lemma hc_psd {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hS.eigenvalues i)) : (hS.cfc g).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hD : (diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    show (0 : ℂ) ≤ ((g (hS.eigenvalues i) : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (hg i)
  have := hD.mul_mul_conjTranspose_same (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this


lemma hc_sub {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g - hS.cfc h = hS.cfc (fun x => g x - h x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_sub, diagonal_sub]
  congr 2
  funext i
  simp

lemma hc_smul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (c : ℝ) (g : ℝ → ℝ) :
    (c : ℂ) • hS.cfc g = hS.cfc (fun x => c * g x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_smul, ← diagonal_smul]
  congr 2
  funext i
  simp


lemma hc_add {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g + hS.cfc h = hS.cfc (fun x => g x + h x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_add, diagonal_add]
  congr 2
  funext i
  simp

lemma inv_one_add (F : Matrix ι ι ℂ) (hF : F.PosSemidef) :
    (1 + F)⁻¹ = hF.1.cfc (fun x => (1 + x)⁻¹) := by
  have hFH := hF.1
  have h1F : 1 + F = hFH.cfc (fun x => 1 + x) := by
    rw [← hc_add, hc_one, hc_id]
  apply Matrix.inv_eq_left_inv
  rw [h1F, hc_mul, ← hc_one hFH]
  apply hc_congr
  intro i
  have := hF.eigenvalues_nonneg i
  field_simp

lemma HH_eq (F H : Matrix ι ι ℂ) (hF : F.PosSemidef) (γ : ℝ)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) : H * H = hF.1.cfc (fun x => γ * (1 + x)⁻¹) := by
  rw [hHF, inv_one_add F hF, hc_smul]

noncomputable def Gm (F : Matrix ι ι ℂ) (hF : F.PosSemidef) (γ : ℝ) : Matrix ι ι ℂ :=
  hF.1.cfc (fun x => Real.sqrt (1 - γ * (1 + x)⁻¹))

lemma Gm_herm (F : Matrix ι ι ℂ) (hF : F.PosSemidef) (γ : ℝ) : (Gm F hF γ)ᴴ = Gm F hF γ :=
  hc_herm _ _

lemma Gm_sq (F H : Matrix ι ι ℂ) (hF : F.PosSemidef) (γ : ℝ) (hγ1 : γ < 1)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) : Gm F hF γ * Gm F hF γ = 1 - H * H := by
  rw [HH_eq F H hF γ hHF, ← hc_one hF.1, hc_sub, Gm, hc_mul]
  apply hc_congr
  intro i
  have h0 := hF.eigenvalues_nonneg i
  apply Real.mul_self_sqrt
  have h1 : (1 + hF.1.eigenvalues i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : 0 ≤ (1 + hF.1.eigenvalues i)⁻¹ := by positivity
  nlinarith


open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma norm_le_one_of {Z : Matrix ι ι ℂ} (h : (1 - Zᴴ * Z).PosSemidef) : ‖Z‖ ≤ 1 := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ star Z * Z := by
    rw [Matrix.star_eq_conjTranspose]; exact (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg
  have h1 : star Z * Z ≤ 1 := by rw [Matrix.le_iff, Matrix.star_eq_conjTranspose]; exact h
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr h1
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg Z]

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma one_sub_H_psd (H F : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hF : F.PosSemidef) (γ : ℝ)
    (hγ1 : γ < 1) (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) : (1 - H).PosSemidef := by
  have hGG := Gm_sq F H hF γ hγ1 hHF
  have hG := Gm_herm F hF γ
  have h1 : (1 - Hᴴ * H).PosSemidef := by
    have e : 1 - Hᴴ * H = (Gm F hF γ)ᴴ * Gm F hF γ := by rw [hH0.1.eq, hG, hGG]
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hn := norm_le_one_of h1
  have h0 : (0 : Matrix ι ι ℂ) ≤ H := hH0.nonneg
  have hle := (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mp hn
  rw [Matrix.le_iff] at hle
  exact hle

section TT
variable {d M r : ℕ}

lemma tensor_ctmul (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (I J : Fin r → Fin M) (a b : Fin r → Fin d) :
    ((tensorFam T J)ᴴ * tensorFam T I) a b = ∏ u, ((T (J u))ᴴ * T (I u)) (a u) (b u) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorFam]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [star_prod, ← Finset.prod_mul_distrib]

lemma tensor_unitary (T : Fin M → Matrix (Fin d) (Fin d) ℂ)
    (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ) (I : Fin r → Fin M) :
    tensorFam T I ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  rw [tensor_ctmul]
  have hTT : ∀ i, (T i)ᴴ * T i = 1 := fun i => (Matrix.mem_unitaryGroup_iff').mp (hT i)
  simp only [hTT, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]
    have : ∃ u, a u ≠ b u := by
      by_contra hc; push_neg at hc; exact hab (funext hc)
    obtain ⟨u, hu⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu)

end TT

lemma log_bound (M : ℕ) (hM : 2 ≤ M) (γ c : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 1 ≤ c) (r : ℕ) :
    Real.log (1 + (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) ^ 2 * γ ^ 2 / (M : ℝ) ^ r) ≤
      2 * Real.log c + (r : ℝ) * Real.log (1 + 9 / (M : ℝ)) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hpow : (M : ℝ) ^ r ≤ ((M : ℝ) + 9) ^ r := pow_le_pow_left₀ hM0.le (by linarith) r
  have hsq : (Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) ^ 2 = ((M : ℝ) + 9) ^ r - (M : ℝ) ^ r :=
    Real.sq_sqrt (by linarith)
  set x : ℝ := (1 + 9 / (M : ℝ)) ^ r with hx
  have h9 : 0 ≤ 9 / (M : ℝ) := by positivity
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  have hxe : (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r) / (M : ℝ) ^ r = x - 1 := by
    rw [hx, sub_div, div_self (by positivity), ← div_pow]
    congr 2
    field_simp
  have harg : 1 + (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) ^ 2 * γ ^ 2 / (M : ℝ) ^ r =
      1 + c ^ 2 * γ ^ 2 * (x - 1) := by
    rw [mul_pow, hsq, ← hxe]
    field_simp
  rw [harg]
  have hpos : 0 < 1 + c ^ 2 * γ ^ 2 * (x - 1) := by
    have : 0 ≤ c ^ 2 * γ ^ 2 * (x - 1) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hle : 1 + c ^ 2 * γ ^ 2 * (x - 1) ≤ c ^ 2 * x := by
    have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ2) (sub_nonneg.mpr hx1)]
  calc Real.log (1 + c ^ 2 * γ ^ 2 * (x - 1)) ≤ Real.log (c ^ 2 * x) :=
        Real.log_le_log hpos hle
    _ = 2 * Real.log c + (r : ℝ) * Real.log (1 + 9 / (M : ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hx, Real.log_pow]
        push_cast; ring

lemma part1 (M : ℕ) (hM : 2 ≤ M) (γ ε c : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hc : 1 ≤ c)
    (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (hH : H.PosSemidef) (hF : F.PosSemidef)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (d : ℝ) ^ r ≤ ε)
    (h26 : ∀ W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ, IsZeroDiagHerm W →
      SuperaddPerm.opNorm (H * opA (tensorFam T) W * H) ≤
        (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) * γ * hsNorm W) :
    (r : ℝ) * (DM M (sPar γ ε) - 2 * Real.log (1 + 9 / (M : ℝ))) - 4 * Real.log c ≤
      2 * hmin (chanPhi (tensorFam T) H) -
        hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H))) := by
  have hH1 := one_sub_H_psd H F hH hF γ hγ1 hHF
  have hn : 2 ≤ Fintype.card (Fin r → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ r := Nat.pow_le_pow_right (by omega) hr
  have hk : 2 ≤ Fintype.card (Fin r → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ≤ M := hM
      _ = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ r := Nat.pow_le_pow_right (by omega) hr
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hC : 0 < c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r) := by
    apply mul_pos (by linarith)
    apply Real.sqrt_pos.mpr
    have : (M : ℝ) ^ r < ((M : ℝ) + 9) ^ r := pow_lt_pow_left₀ (by linarith) hM0.le (by omega)
    linarith
  have h3 := (lemma_3 hn hk (tensorFam T) (fun I => tensor_unitary T hT I) H hH hH1
    (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) γ hC hγ0 hγ1 h26).2
  have hkR : (Fintype.card (Fin r → Fin M) : ℝ) = (M : ℝ) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  rw [hkR, Real.log_pow] at h3
  obtain ⟨hc1a, hc1b⟩ := corollary_1 d M r hd hM hr T hT H F hH γ ε hF hγ0 hγ1 hε hHF htr
  have hlb := log_bound M hM γ c hγ0 hγ1 hc r
  unfold DM
  nlinarith

end C2

open C2 in
theorem solution (M : ℕ) (hM : 2 ≤ M) (γ ε c : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) (hc : 1 ≤ c) :
    (∀ (d r : ℕ), 2 ≤ d → 1 ≤ r →
      ∀ (T : Fin M → Matrix (Fin d) (Fin d) ℂ), (∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ) →
      ∀ (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ), H.PosSemidef → F.PosSemidef →
        H * H = (γ : ℂ) • (1 + F)⁻¹ → F.trace.re / (d : ℝ) ^ r ≤ ε →
        (∀ W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ, IsZeroDiagHerm W →
          SuperaddPerm.opNorm (H * opA (tensorFam T) W * H) ≤
            (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) * γ * hsNorm W) →
        (r : ℝ) * (DM M (sPar γ ε) - 2 * Real.log (1 + 9 / (M : ℝ))) - 4 * Real.log c ≤
          2 * hmin (chanPhi (tensorFam T) H) -
            hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H)))) ∧
    (2 * Real.log (1 + 9 / (M : ℝ)) < DM M (sPar γ ε) →
      ∀ B : ℝ, ∃ R : ℕ, ∀ (d r : ℕ), R ≤ r → 2 ≤ d → 1 ≤ r →
      ∀ (T : Fin M → Matrix (Fin d) (Fin d) ℂ), (∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ) →
      ∀ (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ), H.PosSemidef → F.PosSemidef →
        H * H = (γ : ℂ) • (1 + F)⁻¹ → F.trace.re / (d : ℝ) ^ r ≤ ε →
        (∀ W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ, IsZeroDiagHerm W →
          SuperaddPerm.opNorm (H * opA (tensorFam T) W * H) ≤
            (c * Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r)) * γ * hsNorm W) →
        B < 2 * hmin (chanPhi (tensorFam T) H) -
            hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H)))) := by
  refine ⟨fun d r hd hr T hT H F hH hF hHF htr h26 =>
    part1 M hM γ ε c hγ0 hγ1 hε hc d r hd hr T hT H F hH hF hHF htr h26, ?_⟩
  intro hgap B
  set δ := DM M (sPar γ ε) - 2 * Real.log (1 + 9 / (M : ℝ)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨R, hR⟩ := exists_nat_gt ((B + 4 * Real.log c) / δ)
  refine ⟨R, fun d r hRr hd hr T hT H F hH hF hHF htr h26 => ?_⟩
  have h1 := part1 M hM γ ε c hγ0 hγ1 hε hc d r hd hr T hT H F hH hF hHF htr h26
  rw [← hδ] at h1
  have hRr' : (R : ℝ) ≤ r := by exact_mod_cast hRr
  have h2 : B + 4 * Real.log c < (R : ℝ) * δ := by
    rw [div_lt_iff₀ hδ0] at hR; linarith
  nlinarith
