-- Prove2me | solution 1 for ExplicitSuperadd.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:15:30.119982+00:00
-- url     : https://prove2.me/submissions/13f1e8cd-877d-4005-ae88-f5dfa2b2d686

import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace L4

lemma trace_cfc_herm {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  have hU : star (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

lemma scalar_klein (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : a - b ≤ a * Real.log a - a * Real.log b := by
  rcases ha.lt_or_eq with ha' | ha'
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos ha' hb)
    rw [Real.log_div ha'.ne' hb.ne', inv_div] at h
    have h2 := mul_le_mul_of_nonneg_left h ha
    have e : a * (1 - b / a) = a - b := by field_simp
    rw [e] at h2
    linarith
  · subst ha'; simp; linarith

/-- trace of `σ P` via the eigenbasis of `σ`. -/
lemma trace_mul_eig {m : Type} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) (hσ : σ.IsHermitian)
    (P : Matrix m m ℂ) :
    (σ * P).trace = ∑ i, ((hσ.eigenvalues i : ℝ) : ℂ) *
      (star ⇑(hσ.eigenvectorBasis i) ⬝ᵥ (P *ᵥ ⇑(hσ.eigenvectorBasis i))) := by
  set U : Matrix m m ℂ := (hσ.eigenvectorUnitary : Matrix m m ℂ) with hU
  set D : Matrix m m ℂ := diagonal (RCLike.ofReal ∘ hσ.eigenvalues) with hD
  have hs : σ = U * D * star U := by
    conv_lhs => rw [hσ.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  conv_lhs => rw [hs]
  rw [show U * D * star U * P = U * (D * (star U * P)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, show D * (star U * P) * U = D * (star U * P * U) by
      simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, hD, Matrix.diagonal_mul, Function.comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  simp only [Matrix.mul_apply, Matrix.star_apply, hU, Matrix.IsHermitian.eigenvectorUnitary_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

lemma sum_eig_quad {m : Type} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) (hσ : σ.IsHermitian)
    (P : Matrix m m ℂ) :
    ∑ i, (star ⇑(hσ.eigenvectorBasis i) ⬝ᵥ (P *ᵥ ⇑(hσ.eigenvectorBasis i))) = P.trace := by
  set U : Matrix m m ℂ := (hσ.eigenvectorUnitary : Matrix m m ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hσ.eigenvectorUnitary.2
  have h1 : P.trace = (star U * P * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, hU,
    Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  simp [Pi.star_apply]
  ring

lemma unit_dot {m : Type} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) (hσ : σ.IsHermitian)
    (i : m) : RCLike.re (star ⇑(hσ.eigenvectorBasis i) ⬝ᵥ ⇑(hσ.eigenvectorBasis i)) = 1 := by
  have hn : ‖hσ.eigenvectorBasis i‖ = 1 := hσ.eigenvectorBasis.orthonormal.1 i
  have h2 := EuclideanSpace.inner_eq_star_dotProduct (hσ.eigenvectorBasis i) (hσ.eigenvectorBasis i)
  rw [dotProduct_comm] at h2
  rw [← h2, inner_self_eq_norm_sq_to_K, hn]
  simp

lemma klein_proj {m : Type} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) {r : ℕ} (P : Fin r → Matrix m m ℂ) (hP : ∀ j, (P j).PosSemidef)
    (hsum : ∑ j, P j = 1) (b : Fin r → ℝ) (hb : ∀ j, 0 < b j)
    (hnorm : ∑ j, b j * (P j).trace.re = 1) :
    WolfAreaLaw.entropy σ ≤ -∑ j, (σ * P j).trace.re * Real.log (b j) := by
  have hH := hσ.1
  set a := hH.eigenvalues with ha
  set q : m → Fin r → ℝ := fun i j =>
    RCLike.re (star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (P j *ᵥ ⇑(hH.eigenvectorBasis i))) with hq
  have hq0 : ∀ i j, 0 ≤ q i j := fun i j => (hP j).re_dotProduct_nonneg _
  have ha0 : ∀ i, 0 ≤ a i := fun i => hσ.eigenvalues_nonneg i
  have hrow : ∀ i, ∑ j, q i j = 1 := by
    intro i
    simp only [hq]
    rw [← map_sum]
    have : ∑ j, star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (P j *ᵥ ⇑(hH.eigenvectorBasis i)) =
        star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ((∑ j, P j) *ᵥ ⇑(hH.eigenvectorBasis i)) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [this, hsum, Matrix.one_mulVec]
    exact unit_dot σ hH i
  have hcol : ∀ j, ∑ i, q i j = (P j).trace.re := by
    intro j
    simp only [hq]
    rw [← map_sum, sum_eig_quad σ hH (P j)]
    rfl
  have htrace : ∀ j, (σ * P j).trace.re = ∑ i, a i * q i j := by
    intro j
    rw [trace_mul_eig σ hH (P j), Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hq, Complex.re_ofReal_mul]
    rfl
  have hsuma : ∑ i, a i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' : ((∑ j, hH.eigenvalues j : ℝ) : ℂ) = 1 := by
      rw [h, Complex.ofReal_sum]; rfl
    exact_mod_cast h'
  have hent : WolfAreaLaw.entropy σ = -∑ i, a i * Real.log (a i) := by
    unfold WolfAreaLaw.entropy
    rw [trace_cfc_herm σ hH, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rfl
  rw [hent]
  simp only [htrace]
  -- goal: -Σ a log a ≤ -Σ_j (Σ_i a_i q_ij) log b_j
  have key : ∑ i, ∑ j, q i j * (a i - b j) ≤
      ∑ i, ∑ j, q i j * (a i * Real.log (a i) - a i * Real.log (b j)) := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact mul_le_mul_of_nonneg_left (scalar_klein (a i) (b j) (ha0 i) (hb j)) (hq0 i j)
  have lhs : ∑ i, ∑ j, q i j * (a i - b j) = 0 := by
    have e1 : ∑ i, ∑ j, q i j * (a i - b j) =
        ∑ i, a i * (∑ j, q i j) - ∑ j, b j * (∑ i, q i j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [e1]
    simp only [hrow, hcol, mul_one, hsuma, hnorm]
    ring
  have rhs : ∑ i, ∑ j, q i j * (a i * Real.log (a i) - a i * Real.log (b j)) =
      ∑ i, a i * Real.log (a i) - ∑ j, (∑ i, a i * q i j) * Real.log (b j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, hrow i, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [lhs, rhs] at key
  linarith

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrices `M_{IJ}`. -/
noncomputable def Mm (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (I J : κ) : Matrix ι ι ℂ :=
  H * (U J)ᴴ * U I * H + (if I = J then 1 - H * H else 0)

lemma trace_single_mid (A B : Matrix ι ι ℂ) (i j : ι) :
    (A * Matrix.single i j (1 : ℂ) * B).trace = (B * A) j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, mul_comm]

lemma phi_single (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (i j : ι) (I J : κ) :
    chanPhi U H (Matrix.single i j 1) I J = (Fintype.card κ : ℂ)⁻¹ * Mm U H I J j i := by
  simp only [chanPhi, Mm]
  have e1 : (U I * H * Matrix.single i j 1 * H * (U J)ᴴ).trace = (H * (U J)ᴴ * U I * H) j i := by
    rw [show U I * H * Matrix.single i j 1 * H * (U J)ᴴ = (U I * H) * Matrix.single i j 1 * (H * (U J)ᴴ)
      by simp only [Matrix.mul_assoc], trace_single_mid]
    simp only [Matrix.mul_assoc]
  have e2 : ((1 - H * H) * Matrix.single i j 1).trace = (1 - H * H) j i := by
    rw [← Matrix.mul_one ((1 - H * H) * Matrix.single i j 1), trace_single_mid, Matrix.one_mul]
  rw [e1, e2, Matrix.add_apply]
  split_ifs <;> simp

lemma sigma_entry (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (I I' J J' : κ) :
    QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) (I, I') (J, J') =
      ((Fintype.card ι : ℂ) * (Fintype.card κ : ℂ) ^ 2)⁻¹ *
        (Mm U H I J * (Mm U H I' J')ᴴ).trace := by
  have hconj : ∀ i j : ι, chanConj (chanPhi U H) (Matrix.single i j 1) I' J' =
      star (chanPhi U H (Matrix.single i j 1) I' J') := by
    intro i j
    have hm : (Matrix.single i j (1 : ℂ)).map (starRingEnd ℂ) = Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply]
    simp only [chanConj, hm, Matrix.map_apply]
    rfl
  have hk : QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) (I, I') (J, J')
      = ∑ i, ∑ j, ∑ i', ∑ j', SuperaddPerm.maxEnt ι (i, i') (j, j') *
        (chanPhi U H (Matrix.single i j 1) I J *
          chanConj (chanPhi U H) (Matrix.single i' j' 1) I' J') := by
    simp only [QFairEx.kronMap, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul]
  have hcol : ∀ (i j : ι) (f : ι → ι → ℂ),
      ∑ i', ∑ j', SuperaddPerm.maxEnt ι (i, i') (j, j') * f i' j' = (Fintype.card ι : ℂ)⁻¹ * f i j := by
    intro i j f
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [SuperaddPerm.maxEnt]
      · intro j' _ hj'
        simp [SuperaddPerm.maxEnt, Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero (fun j' _ => ?_)
      simp [SuperaddPerm.maxEnt, Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hk]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    hcol i j (fun i' j' => chanPhi U H (Matrix.single i j 1) I J *
      chanConj (chanPhi U H) (Matrix.single i' j' 1) I' J')))]
  simp only [hconj, phi_single, star_mul', star_inv₀, star_natCast]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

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

noncomputable def Atil (U : κ → Matrix ι ι ℂ) (H G : Matrix ι ι ℂ) (I : κ) :
    Matrix (ι ⊕ (κ × ι)) ι ℂ :=
  Matrix.of fun p a => match p with
    | Sum.inl l => (U I * H) l a
    | Sum.inr q => if q.1 = I then G q.2 a else 0

lemma Atil_M (U : κ → Matrix ι ι ℂ) (H G : Matrix ι ι ℂ) (hH : Hᴴ = H) (hG : Gᴴ = G)
    (hGG : G * G = 1 - H * H) (I J : κ) :
    (Atil U H G J)ᴴ * Atil U H G I = Mm U H I J := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Mm, Matrix.add_apply]
  simp only [Matrix.conjTranspose_apply, Atil, Matrix.of_apply]
  have e1 : ∑ l, star ((U J * H) l a) * (U I * H) l b = (H * (U J)ᴴ * U I * H) a b := by
    have : H * (U J)ᴴ * U I * H = (U J * H)ᴴ * (U I * H) := by
      rw [Matrix.conjTranspose_mul, hH]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  rw [e1]
  congr 1
  by_cases hIJ : I = J
  · subst hIJ
    simp only [if_true]
    rw [← hGG, Matrix.mul_apply, Finset.sum_eq_single I]
    · simp only [if_true]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have : star (G l a) = G a l := by
        have h := congrFun (congrFun hG a) l
        rw [Matrix.conjTranspose_apply] at h
        exact h
      rw [this]
    · intro K _ hK; simp [hK]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hIJ]
    refine Finset.sum_eq_zero (fun K _ => Finset.sum_eq_zero (fun l _ => ?_))
    by_cases hKJ : K = J
    · subst hKJ; simp [Ne.symm hIJ]
    · simp [hKJ]

lemma sigma_psd (U : κ → Matrix ι ι ℂ) (H F : Matrix ι ι ℂ) (hH : Hᴴ = H) (hF : F.PosSemidef)
    (γ : ℝ) (hγ1 : γ < 1) (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) :
    (QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι)).PosSemidef := by
  set G := Gm F hF γ with hGdef
  have hG : Gᴴ = G := Gm_herm F hF γ
  have hGG : G * G = 1 - H * H := Gm_sq F H hF γ hγ1 hHF
  set A := Atil U H G with hA
  set X : κ × κ → Matrix (ι ⊕ (κ × ι)) (ι ⊕ (κ × ι)) ℂ := fun r => A r.2 * (A r.1)ᴴ with hX
  set V : Matrix ((ι ⊕ (κ × ι)) × (ι ⊕ (κ × ι))) (κ × κ) ℂ :=
    Matrix.of fun pp r => X r pp.1 pp.2 with hV
  set c : ℝ := ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ^ 2)⁻¹ with hc
  have hσ : QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) =
      (c : ℂ) • (Vᴴ * V) := by
    ext ⟨I, I'⟩ ⟨J, J'⟩
    rw [sigma_entry, ← Atil_M U H G hH hG hGG I J, ← Atil_M U H G hH hG hGG I' J']
    rw [Matrix.smul_apply, smul_eq_mul, hc]
    push_cast
    congr 1
    have e1 : ((A J)ᴴ * A I * ((A J')ᴴ * A I')ᴴ).trace =
        ((A I' * (A I)ᴴ)ᴴ * (A J' * (A J)ᴴ)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      rw [show (A J)ᴴ * A I * ((A I')ᴴ * A J') = (A J)ᴴ * (A I * (A I')ᴴ * A J') by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hV,
      Matrix.of_apply, Fintype.sum_prod_type, hX]
    rw [Finset.sum_comm]
  rw [hσ]
  exact (Matrix.posSemidef_conjTranspose_mul_self V).smul
    (Complex.zero_le_real.mpr (by rw [hc]; positivity))

lemma Mm_diag (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ) (H : Matrix ι ι ℂ)
    (I : κ) : Mm U H I I = 1 := by
  have hUU : (U I)ᴴ * U I = 1 := (Matrix.mem_unitaryGroup_iff').mp (hU I)
  simp only [Mm, if_true]
  rw [Matrix.mul_assoc H, hUU, Matrix.mul_one]
  abel

lemma sigma_diag (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ) (H : Matrix ι ι ℂ)
    (hn : 0 < Fintype.card ι) (I I' : κ) :
    QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) (I, I') (I, I') =
      ((Fintype.card κ : ℂ) ^ 2)⁻¹ := by
  rw [sigma_entry, Mm_diag U hU, Mm_diag U hU, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.trace_one]
  have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma sigma_trace (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ) (H : Matrix ι ι ℂ)
    (hn : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ) :
    (QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]
  simp only [sigma_diag U hU H hn]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

lemma tr_conj_diag (F : Matrix ι ι ℂ) (hF : F.IsHermitian) (g : ℝ → ℝ) (W : Matrix ι ι ℂ) :
    (hF.cfc g * W * hF.cfc g * Wᴴ).trace =
      ∑ i, ∑ j, ((g (hF.eigenvalues i) * g (hF.eigenvalues j) *
        ‖(star (hF.eigenvectorUnitary : Matrix ι ι ℂ) * W *
          (hF.eigenvectorUnitary : Matrix ι ι ℂ)) i j‖ ^ 2 : ℝ) : ℂ) := by
  set Uf : Matrix ι ι ℂ := (hF.eigenvectorUnitary : Matrix ι ι ℂ) with hUf
  set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ g ∘ hF.eigenvalues) with hD
  have hc : hF.cfc g = Uf * D * star Uf := by
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  set W' := star Uf * W * Uf with hW'
  have hW'H : W'ᴴ = star Uf * Wᴴ * Uf := by
    rw [hW', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have e1 : hF.cfc g * W * hF.cfc g * Wᴴ = Uf * (D * W' * D * (star Uf * Wᴴ)) := by
    rw [hc, hW']; simp only [Matrix.mul_assoc]
  have e2 : (hF.cfc g * W * hF.cfc g * Wᴴ).trace = (D * W' * D * W'ᴴ).trace := by
    rw [e1, Matrix.trace_mul_comm, hW'H]
    simp only [Matrix.mul_assoc]
  rw [e2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hD, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Function.comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.star_def]
  have : W' i j * (starRingEnd ℂ) (W' i j) = (‖W' i j‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  push_cast
  rw [← this]
  generalize W' i j = w
  have hco : ∀ x : ℝ, (RCLike.ofReal x : ℂ) = (x : ℂ) := fun x => rfl
  simp only [hco]
  ring

lemma unitary_row (W : Matrix ι ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).mp hW) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ j, W i j * star W j i = ((∑ j, ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [h2] at h
  exact_mod_cast h

lemma unitary_col (W : Matrix ι ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, ‖W i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hW) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ i, star W j i * W i j = ((∑ i, ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [h2] at h
  exact_mod_cast h

lemma amgm_unitary (h : ι → ℝ) (hh : ∀ i, 0 < h i) (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (hn : 0 < Fintype.card ι) :
    (Fintype.card ι : ℝ) * (∏ i, h i) ^ (2 / (Fintype.card ι : ℝ)) ≤
      ∑ i, ∑ j, h i * h j * ‖W i j‖ ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hnR
  have hn0 : 0 < n := by rw [hnR]; exact_mod_cast hn
  set w : ι × ι → ℝ := fun p => ‖W p.1 p.2‖ ^ 2 / n with hw
  set z : ι × ι → ℝ := fun p => h p.1 * h p.2 with hz
  have hw0 : ∀ p ∈ (Finset.univ : Finset (ι × ι)), 0 ≤ w p := fun p _ => by
    simp only [hw]; positivity
  have hw1 : ∑ p ∈ (Finset.univ : Finset (ι × ι)), w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hw, ← Finset.sum_div, unitary_row W hW, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [hnR]
    field_simp
  have hz0 : ∀ p ∈ (Finset.univ : Finset (ι × ι)), 0 ≤ z p := fun p _ => by
    simp only [hz]; exact mul_nonneg (hh _).le (hh _).le
  have hAM := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 hz0
  have hrhs : ∑ p ∈ (Finset.univ : Finset (ι × ι)), w p * z p =
      (∑ i, ∑ j, h i * h j * ‖W i j‖ ^ 2) / n := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hw, hz]
    ring
  have hlhs : ∏ p ∈ (Finset.univ : Finset (ι × ι)), z p ^ w p = (∏ i, h i) ^ (2 / n) := by
    rw [Fintype.prod_prod_type]
    simp only [hz, hw]
    have e1 : ∀ i j, (h i * h j) ^ (‖W i j‖ ^ 2 / n) =
        h i ^ (‖W i j‖ ^ 2 / n) * h j ^ (‖W i j‖ ^ 2 / n) := fun i j =>
      Real.mul_rpow (hh i).le (hh j).le
    simp only [e1, Finset.prod_mul_distrib]
    have e2 : ∀ i, ∏ j, h i ^ (‖W i j‖ ^ 2 / n) = h i ^ (1 / n) := by
      intro i
      rw [← Real.rpow_sum_of_pos (hh i), ← Finset.sum_div, unitary_row W hW]
    have e3 : ∏ i, ∏ j, h j ^ (‖W i j‖ ^ 2 / n) = ∏ j, h j ^ (1 / n) := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [← Real.rpow_sum_of_pos (hh j), ← Finset.sum_div, unitary_col W hW]
    rw [Finset.prod_congr rfl (fun i _ => e2 i), e3, ← Finset.prod_mul_distrib]
    rw [← Real.finsetProd_rpow _ _ (fun i _ => (hh i).le)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_add (hh i)]
    ring_nf
  rw [hlhs, hrhs] at hAM
  rw [le_div_iff₀ hn0] at hAM
  linarith

lemma geo_bound (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hn : 0 < Fintype.card ι) (hsum : (∑ i, f i) / (Fintype.card ι : ℝ) ≤ ε) :
    γ ^ 2 / (1 + ε) ^ 2 ≤ (∏ i, (γ * (1 + f i)⁻¹)) ^ (2 / (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hnR
  have hn0 : 0 < n := by rw [hnR]; exact_mod_cast hn
  have h1f : ∀ i, 0 < 1 + f i := fun i => by linarith [hf i]
  set P := ∏ i, (1 + f i) with hP
  have hP0 : 0 < P := Finset.prod_pos (fun i _ => h1f i)
  -- AM-GM: P^(1/n) ≤ 1 + ε
  have hAM : P ^ (1 / n) ≤ 1 + ε := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / n) (fun i => 1 + f i)
      (fun i _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hnR]; field_simp)
      (fun i _ => (h1f i).le)
    rw [Real.finsetProd_rpow _ _ (fun i _ => (h1f i).le)] at h
    have e : ∑ i, 1 / n * (1 + f i) = 1 + (∑ i, f i) / n := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← hnR]
      field_simp
    rw [e] at h
    linarith
  have e1 : ∏ i, (γ * (1 + f i)⁻¹) = γ ^ (Fintype.card ι) * P⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_inv_distrib]
  rw [e1, Real.mul_rpow (by positivity) (by positivity)]
  have e2 : (γ ^ (Fintype.card ι)) ^ (2 / n) = γ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le, ← hnR]
    rw [show n * (2 / n) = (2 : ℝ) by field_simp]
    norm_num
  have e3 : (P⁻¹) ^ (2 / n) = ((P ^ (1 / n)) ^ 2)⁻¹ := by
    rw [Real.inv_rpow hP0.le, ← Real.rpow_natCast (P ^ (1 / n)) 2, ← Real.rpow_mul hP0.le]
    congr 2
    push_cast
    ring
  rw [e2, e3, div_eq_mul_inv]
  have hPn : 0 < P ^ (1 / n) := Real.rpow_pos_of_pos hP0 _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_left₀ hPn.le hAM 2

lemma overlap (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H F : Matrix ι ι ℂ) (hH : Hᴴ = H) (hF : F.PosSemidef) (γ ε : ℝ) (hγ0 : 0 < γ) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (Fintype.card ι : ℝ) ≤ ε)
    (hn : 0 < Fintype.card ι) (I J : κ) (hIJ : I ≠ J) :
    (Fintype.card ι : ℝ) * (γ ^ 2 / (1 + ε) ^ 2) ≤ (Mm U H I J * (Mm U H I J)ᴴ).trace.re := by
  have hM : Mm U H I J = H * ((U J)ᴴ * U I) * H := by
    simp only [Mm, hIJ, if_false, add_zero, Matrix.mul_assoc]
  set W := (U J)ᴴ * U I with hW
  have hWu : W ∈ Matrix.unitaryGroup ι ℂ := by
    have h1 : (U J)ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem (hU J)
    exact Submonoid.mul_mem _ h1 (hU I)
  set g : ℝ → ℝ := fun x => γ * (1 + x)⁻¹ with hg
  have hS : H * H = hF.1.cfc g := HH_eq F H hF γ hHF
  have htr1 : (Mm U H I J * (Mm U H I J)ᴴ).trace = (hF.1.cfc g * W * hF.1.cfc g * Wᴴ).trace := by
    rw [hM, ← hS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH]
    rw [show H * W * H * (H * (Wᴴ * H)) = (H * W * H * H * Wᴴ) * H by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr1, tr_conj_diag F hF.1 g W, Complex.re_sum]
  simp only [Complex.re_sum, Complex.ofReal_re]
  set Uf : Matrix ι ι ℂ := (hF.1.eigenvectorUnitary : Matrix ι ι ℂ) with hUf
  have hW'u : star Uf * W * Uf ∈ Matrix.unitaryGroup ι ℂ := by
    have h1 : star Uf ∈ Matrix.unitaryGroup ι ℂ := Unitary.star_mem hF.1.eigenvectorUnitary.2
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 hWu) hF.1.eigenvectorUnitary.2
  have hgpos : ∀ i, 0 < g (hF.1.eigenvalues i) := by
    intro i
    have := hF.eigenvalues_nonneg i
    simp only [hg]; positivity
  have hAM := amgm_unitary (fun i => g (hF.1.eigenvalues i)) hgpos (star Uf * W * Uf) hW'u hn
  have hsum : (∑ i, hF.1.eigenvalues i) / (Fintype.card ι : ℝ) ≤ ε := by
    have h := hF.1.trace_eq_sum_eigenvalues
    have h2 : F.trace.re = ∑ i, hF.1.eigenvalues i := by
      rw [h, Complex.re_sum]; simp
    rw [← h2]; exact htr
  have hgeo := geo_bound hF.1.eigenvalues hF.eigenvalues_nonneg γ ε hγ0 hε hn hsum
  have hnpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  calc (Fintype.card ι : ℝ) * (γ ^ 2 / (1 + ε) ^ 2)
      ≤ (Fintype.card ι : ℝ) * (∏ i, g (hF.1.eigenvalues i)) ^ (2 / (Fintype.card ι : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hnpos.le
        simpa [hg] using hgeo
    _ ≤ _ := hAM

def Emb (κ : Type) [DecidableEq κ] : Matrix (κ × κ) κ ℂ :=
  fun r J => if r.1 = J ∧ r.2 = J then 1 else 0

noncomputable def Pu' (κ : Type) [Fintype κ] : Matrix κ κ ℂ := fun _ _ => (Fintype.card κ : ℂ)⁻¹

lemma Emb_iso : (Emb κ)ᴴ * Emb κ = 1 := by
  ext J K
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Emb, Matrix.one_apply]
  by_cases hJK : J = K
  · subst hJK
    rw [Finset.sum_eq_single J]
    · rw [Finset.sum_eq_single J] <;> simp (config := {contextual := true})
    · intro b _ hb
      refine Finset.sum_eq_zero (fun c _ => ?_)
      simp [hb]
    · simp
  · rw [if_neg hJK]
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
    by_cases h1 : a = J ∧ b = J
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hJK]
    · simp [h1]

lemma idem_psd {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (hA : Aᴴ = A)
    (hAA : A * A = A) : A.PosSemidef := by
  have : A = Aᴴ * A := by rw [hA, hAA]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self A

lemma Pu'_herm : (Pu' κ)ᴴ = Pu' κ := by
  ext I J; simp [Pu', Matrix.conjTranspose_apply]

lemma Pu'_sq (hk : 0 < Fintype.card κ) : Pu' κ * Pu' κ = Pu' κ := by
  ext I J
  simp only [Matrix.mul_apply, Pu', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

lemma trace_emb (X : Matrix κ κ ℂ) : (Emb κ * X * (Emb κ)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Emb_iso, Matrix.one_mul]

lemma sigma_emb (σ : Matrix (κ × κ) (κ × κ) ℂ) (X : Matrix κ κ ℂ) :
    (σ * (Emb κ * X * (Emb κ)ᴴ)).trace = ((Emb κ)ᴴ * σ * Emb κ * X).trace := by
  rw [show σ * (Emb κ * X * (Emb κ)ᴴ) = (σ * Emb κ * X) * (Emb κ)ᴴ by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma emb_entry (σ : Matrix (κ × κ) (κ × κ) ℂ) (I J : κ) :
    ((Emb κ)ᴴ * σ * Emb κ) I J = σ (I, I) (J, J) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emb, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single J, Finset.sum_eq_single J]
  · simp only [and_self, if_true, mul_one]
    rw [Finset.sum_eq_single I, Finset.sum_eq_single I]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun c _ => ?_)
      simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero (fun c _ => ?_)
    simp [hb]
  · simp

lemma final_alg (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (p : ℝ)
    (hp : (1 + s * ((k : ℝ) - 1)) / (k : ℝ) ^ 2 ≤ p) :
    -(p * Real.log ((1 + s * ((k : ℝ) - 1)) / (k : ℝ) ^ 2) +
      (1 / (k : ℝ) - p) * Real.log ((1 - s) / (k : ℝ) ^ 2) +
      (1 - 1 / (k : ℝ)) * Real.log (1 / (k : ℝ) ^ 2)) ≤ entRho k s := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set α := (1 + s * ((k : ℝ) - 1)) / (k : ℝ) ^ 2 with hα
  set β := (1 - s) / (k : ℝ) ^ 2 with hβ
  have hk0 : (0 : ℝ) < k := by linarith
  have hβ0 : 0 < β := by rw [hβ]; apply div_pos <;> nlinarith
  have hαβ : β ≤ α := by
    rw [hα, hβ]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  have hlog : Real.log β ≤ Real.log α := Real.log_le_log hβ0 hαβ
  unfold entRho
  simp only [Real.negMulLog, ← hα, ← hβ]
  have e1 : 1 / (k : ℝ) - α = ((k : ℝ) - 1) * β := by
    rw [hα, hβ]; field_simp; ring
  have e2 : 1 - 1 / (k : ℝ) = ((k : ℝ) * ((k : ℝ) - 1)) * (1 / (k : ℝ) ^ 2) := by
    field_simp
  have key : -(p * Real.log α + (1 / (k : ℝ) - p) * Real.log β) ≤
      -(α * Real.log α + (1 / (k : ℝ) - α) * Real.log β) := by
    nlinarith
  rw [e1] at key
  rw [e2]
  nlinarith

lemma sum_ite_const (I : κ) (a b : ℝ) :
    ∑ J, (if I = J then a else b) = a + ((Fintype.card κ : ℝ) - 1) * b := by
  have : ∀ J, (if I = J then a else b) = b + (if I = J then a - b else 0) := by
    intro J; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma trace_mul_Pu' (X : Matrix κ κ ℂ) :
    (X * Pu' κ).trace.re = (Fintype.card κ : ℝ)⁻¹ * ∑ I, ∑ J, (X I J).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Pu']
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have : ((Fintype.card κ : ℂ))⁻¹ = (((Fintype.card κ : ℝ))⁻¹ : ℝ) := by push_cast; rfl
  rw [this, Complex.mul_re]
  simp
  ring

lemma p_bound (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H F : Matrix ι ι ℂ) (hH : Hᴴ = H) (hF : F.PosSemidef) (γ ε : ℝ) (hγ0 : 0 < γ) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (Fintype.card ι : ℝ) ≤ ε)
    (hn : 0 < Fintype.card ι) (hk : 0 < Fintype.card κ) :
    (1 + sPar γ ε * ((Fintype.card κ : ℝ) - 1)) / (Fintype.card κ : ℝ) ^ 2 ≤
      ((Emb κ)ᴴ * QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) *
        Emb κ * Pu' κ).trace.re := by
  set σ := QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) with hσ
  set kR : ℝ := (Fintype.card κ : ℝ) with hkR
  have hk0 : 0 < kR := by rw [hkR]; exact_mod_cast hk
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have htrace : ((Emb κ)ᴴ * σ * Emb κ * Pu' κ).trace.re = kR⁻¹ * ∑ I, ∑ J, (σ (I, I) (J, J)).re := by
    rw [trace_mul_Pu']
    simp only [emb_entry]
    rfl
  rw [htrace]
  have hterm : ∀ I J, (if I = J then 1 / kR ^ 2 else sPar γ ε / kR ^ 2) ≤ (σ (I, I) (J, J)).re := by
    intro I J
    by_cases hIJ : I = J
    · subst hIJ
      rw [if_pos rfl, hσ, sigma_diag U hU H hn]
      rw [hkR]
      have : (((Fintype.card κ : ℂ)) ^ 2)⁻¹ = (((Fintype.card κ : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
      simp
    · rw [if_neg hIJ, hσ, sigma_entry]
      have hov := overlap U hU H F hH hF γ ε hγ0 hε hHF htr hn I J hIJ
      have : ((Fintype.card ι : ℂ) * (Fintype.card κ : ℂ) ^ 2)⁻¹ =
          (((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
      rw [sPar, ← hkR]
      have hc : 0 < ((Fintype.card ι : ℝ) * kR ^ 2)⁻¹ := by positivity
      calc γ ^ 2 / (1 + ε) ^ 2 / kR ^ 2
          = ((Fintype.card ι : ℝ) * kR ^ 2)⁻¹ * ((Fintype.card ι : ℝ) * (γ ^ 2 / (1 + ε) ^ 2)) := by
            field_simp
        _ ≤ ((Fintype.card ι : ℝ) * kR ^ 2)⁻¹ *
            (Mm U H I J * (Mm U H I J)ᴴ).trace.re := mul_le_mul_of_nonneg_left hov hc.le
  have hsum : ∑ I, ∑ J, (if I = J then 1 / kR ^ 2 else sPar γ ε / kR ^ 2) ≤
      ∑ I, ∑ J, (σ (I, I) (J, J)).re :=
    Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun J _ => hterm I J))
  simp only [sum_ite_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hkR] at hsum
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk0.le)
  calc (1 + sPar γ ε * (kR - 1)) / kR ^ 2
      = kR⁻¹ * (kR * (1 / kR ^ 2 + (kR - 1) * (sPar γ ε / kR ^ 2))) := by
        field_simp
    _ ≤ _ := this

lemma trace_Pu' (hk : 0 < Fintype.card κ) : (Pu' κ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Pu', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

lemma trace_EE : (Emb κ * (Emb κ)ᴴ).trace = Fintype.card κ := by
  rw [Matrix.trace_mul_comm, Emb_iso, Matrix.trace_one]

lemma entropy_bound (hn : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H F : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (γ ε : ℝ)
    (hF : F.PosSemidef) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (Fintype.card ι : ℝ) ≤ ε) :
    WolfAreaLaw.entropy
        (QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι)) ≤
      entRho (Fintype.card κ) (sPar γ ε) := by
  have hH : Hᴴ = H := hH0.1
  have hn0 : 0 < Fintype.card ι := by omega
  have hk0 : 0 < Fintype.card κ := by omega
  set σ := QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H)) (SuperaddPerm.maxEnt ι) with hσ
  have hσpsd : σ.PosSemidef := sigma_psd U H F hH hF γ hγ1 hHF
  have hσtr : σ.trace = 1 := sigma_trace U hU H hn0 hk0
  set E := Emb κ with hE
  set Q := Pu' κ with hQ
  set kR : ℝ := (Fintype.card κ : ℝ) with hkR
  have hk2 : (2 : ℝ) ≤ kR := by rw [hkR]; exact_mod_cast hk
  set s := sPar γ ε with hs
  have hs0 : 0 ≤ s := by rw [hs, sPar]; positivity
  have hs1 : s < 1 := by
    rw [hs, sPar, div_lt_one (by positivity)]
    have : γ ^ 2 < 1 := by nlinarith
    nlinarith
  have hQpsd : Q.PosSemidef := idem_psd Q Pu'_herm (Pu'_sq hk0)
  have h1Qh : (1 - Q)ᴴ = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ, Pu'_herm]
  have h1Qs : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hQ, Pu'_sq hk0]
    abel
  have hEEh : (1 - E * Eᴴ)ᴴ = 1 - E * Eᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hEEs : (1 - E * Eᴴ) * (1 - E * Eᴴ) = 1 - E * Eᴴ := by
    have h3 : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Emb_iso, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, h3]
    abel
  set P : Fin 3 → Matrix (κ × κ) (κ × κ) ℂ := ![E * Q * Eᴴ, E * (1 - Q) * Eᴴ, 1 - E * Eᴴ] with hP
  have hPpsd : ∀ j, (P j).PosSemidef := by
    intro j
    fin_cases j
    · exact hQpsd.mul_mul_conjTranspose_same E
    · exact (idem_psd (1 - Q) h1Qh h1Qs).mul_mul_conjTranspose_same E
    · exact idem_psd _ hEEh hEEs
  have hPsum : ∑ j, P j = 1 := by
    rw [Fin.sum_univ_three]
    simp only [hP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  set α := (1 + s * (kR - 1)) / kR ^ 2 with hα
  set β := (1 - s) / kR ^ 2 with hβ
  set δ := 1 / kR ^ 2 with hδ
  have hkpos : 0 < kR := by linarith
  set b : Fin 3 → ℝ := ![α, β, δ] with hb
  have hbpos : ∀ j, 0 < b j := by
    intro j
    fin_cases j
    · show 0 < α; rw [hα]; apply div_pos _ (by positivity); nlinarith
    · show 0 < β; rw [hβ]; apply div_pos _ (by positivity); linarith
    · show 0 < δ; rw [hδ]; positivity
  have htrP0 : (P 0).trace = 1 := by
    show (E * Q * Eᴴ).trace = 1
    rw [hE, trace_emb, hQ, trace_Pu' hk0]
  have htrP1 : (P 1).trace = (Fintype.card κ : ℂ) - 1 := by
    show (E * (1 - Q) * Eᴴ).trace = _
    rw [hE, trace_emb, Matrix.trace_sub, Matrix.trace_one, hQ, trace_Pu' hk0]
  have htrP2 : (P 2).trace = (Fintype.card κ : ℂ) * Fintype.card κ - Fintype.card κ := by
    show (1 - E * Eᴴ).trace = _
    rw [Matrix.trace_sub, Matrix.trace_one, hE, trace_EE, Fintype.card_prod]
    push_cast; ring
  have hnorm : ∑ j, b j * (P j).trace.re = 1 := by
    rw [Fin.sum_univ_three]
    rw [htrP0, htrP1, htrP2]
    simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [Complex.one_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
      Complex.natCast_im, mul_zero, sub_zero]
    rw [hα, hβ, hδ, ← hkR]
    field_simp
    ring
  have hklein := klein_proj σ hσpsd hσtr P hPpsd hPsum b hbpos hnorm
  -- compute the three traces
  set σ' := Eᴴ * σ * E with hσ'
  have hTrσ' : σ'.trace.re = 1 / kR := by
    simp only [Matrix.trace, Matrix.diag, hσ', hE, emb_entry, Complex.re_sum]
    simp only [hσ, sigma_diag U hU H hn0]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hkR]
    have : (((Fintype.card κ : ℂ)) ^ 2)⁻¹ = (((Fintype.card κ : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
    have : (Fintype.card κ : ℝ) ≠ 0 := by linarith
    field_simp
  set p := (σ' * Q).trace.re with hp
  have hT0 : (σ * P 0).trace.re = p := by
    show (σ * (E * Q * Eᴴ)).trace.re = _
    rw [hE, sigma_emb]
  have hT1 : (σ * P 1).trace.re = 1 / kR - p := by
    show (σ * (E * (1 - Q) * Eᴴ)).trace.re = _
    rw [hE, sigma_emb, ← hE, ← hσ', Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re, hTrσ']
  have hT2 : (σ * P 2).trace.re = 1 - 1 / kR := by
    show (σ * (1 - E * Eᴴ)).trace.re = _
    have h1 : (σ * (E * Eᴴ)).trace = σ'.trace := by
      rw [show E * Eᴴ = E * (1 : Matrix κ κ ℂ) * Eᴴ by rw [Matrix.mul_one], hE, sigma_emb,
        Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, h1, hTrσ', hσtr,
      Complex.one_re]
  rw [Fin.sum_univ_three, hT0, hT1, hT2] at hklein
  simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hklein
  have hpα : α ≤ p := by
    have := p_bound U hU H F hH hF γ ε hγ0 hε hHF htr hn0 hk0
    rw [hα, hp, hσ', hE, hQ, hσ]
    exact this
  have hfin := final_alg (Fintype.card κ) hk s hs0 hs1 p (by rw [← hkR]; exact hpα)
  rw [← hkR] at hfin
  have e : 1 / kR ^ 2 = δ := rfl
  linarith

lemma maxEnt_density (hn : 0 < Fintype.card ι) : SuperaddPerm.IsDensity (SuperaddPerm.maxEnt ι) := by
  let B : Matrix Unit (ι × ι) ℂ := Matrix.of fun _ r => if r.1 = r.2 then 1 else 0
  have hM : SuperaddPerm.maxEnt ι = ((((Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) • (Bᴴ * B) := by
    ext r c
    rw [Matrix.smul_apply, Matrix.mul_apply]
    simp only [SuperaddPerm.maxEnt, Matrix.conjTranspose_apply, B, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
    push_cast
    split_ifs with h1 h2 h3 <;> simp_all
  constructor
  · rw [hM]
    have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    exact (Matrix.posSemidef_conjTranspose_mul_self B).smul (Complex.zero_le_real.mpr h0)
  · simp only [Matrix.trace, Matrix.diag, SuperaddPerm.maxEnt, and_self]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

lemma entropy_nonneg_density {m : Type} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ)
    (hσ : SuperaddPerm.IsDensity σ) : 0 ≤ WolfAreaLaw.entropy σ := by
  have hH := hσ.1.1
  have hent : WolfAreaLaw.entropy σ = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
    unfold WolfAreaLaw.entropy
    rw [trace_cfc_herm σ hH, Complex.re_sum]
    simp only [Complex.ofReal_re, Real.negMulLog]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hσ.2] at h
    have h' : ((∑ j, hH.eigenvalues j : ℝ) : ℂ) = 1 := by
      rw [h, Complex.ofReal_sum]; rfl
    exact_mod_cast h'
  rw [hent]
  refine Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (hσ.1.eigenvalues_nonneg i) ?_)
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hσ.1.eigenvalues_nonneg j) (Finset.mem_univ i)

end L4


namespace C1

open L4

/-- Klein inequality relative to a resolution of the identity indexed by any finite type. -/
lemma klein_gen {m : Type} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) (hσ : σ.PosSemidef)
    (htr : σ.trace = 1) {J : Type} [Fintype J] (P : J → Matrix m m ℂ) (hP : ∀ j, (P j).PosSemidef)
    (hsum : ∑ j, P j = 1) (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (hnorm : ∑ j, b j * (P j).trace.re = 1) :
    WolfAreaLaw.entropy σ ≤ -∑ j, (σ * P j).trace.re * Real.log (b j) := by
  have hH := hσ.1
  set a := hH.eigenvalues with ha
  set q : m → J → ℝ := fun i j =>
    RCLike.re (star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (P j *ᵥ ⇑(hH.eigenvectorBasis i))) with hq
  have hq0 : ∀ i j, 0 ≤ q i j := fun i j => (hP j).re_dotProduct_nonneg _
  have ha0 : ∀ i, 0 ≤ a i := fun i => hσ.eigenvalues_nonneg i
  have hrow : ∀ i, ∑ j, q i j = 1 := by
    intro i
    simp only [hq]
    rw [← map_sum]
    have : ∑ j, star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (P j *ᵥ ⇑(hH.eigenvectorBasis i)) =
        star ⇑(hH.eigenvectorBasis i) ⬝ᵥ ((∑ j, P j) *ᵥ ⇑(hH.eigenvectorBasis i)) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [this, hsum, Matrix.one_mulVec]
    exact unit_dot σ hH i
  have hcol : ∀ j, ∑ i, q i j = (P j).trace.re := by
    intro j
    simp only [hq]
    rw [← map_sum, sum_eig_quad σ hH (P j)]
    rfl
  have htrace : ∀ j, (σ * P j).trace.re = ∑ i, a i * q i j := by
    intro j
    rw [trace_mul_eig σ hH (P j), Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hq, Complex.re_ofReal_mul]
    rfl
  have hsuma : ∑ i, a i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' : ((∑ j, hH.eigenvalues j : ℝ) : ℂ) = 1 := by
      rw [h, Complex.ofReal_sum]; rfl
    exact_mod_cast h'
  have hent : WolfAreaLaw.entropy σ = -∑ i, a i * Real.log (a i) := by
    unfold WolfAreaLaw.entropy
    rw [trace_cfc_herm σ hH, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rfl
  rw [hent]
  simp only [htrace]
  -- goal: -Σ a log a ≤ -Σ_j (Σ_i a_i q_ij) log b_j
  have key : ∑ i, ∑ j, q i j * (a i - b j) ≤
      ∑ i, ∑ j, q i j * (a i * Real.log (a i) - a i * Real.log (b j)) := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact mul_le_mul_of_nonneg_left (scalar_klein (a i) (b j) (ha0 i) (hb j)) (hq0 i j)
  have lhs : ∑ i, ∑ j, q i j * (a i - b j) = 0 := by
    have e1 : ∑ i, ∑ j, q i j * (a i - b j) =
        ∑ i, a i * (∑ j, q i j) - ∑ j, b j * (∑ i, q i j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [e1]
    simp only [hrow, hcol, mul_one, hsuma, hnorm]
    ring
  have rhs : ∑ i, ∑ j, q i j * (a i * Real.log (a i) - a i * Real.log (b j)) =
      ∑ i, a i * Real.log (a i) - ∑ j, (∑ i, a i * q i j) * Real.log (b j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, hrow i, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [lhs, rhs] at key
  linarith

section PiK
variable {r M : ℕ}

def site (x : (Fin r → Fin M) × (Fin r → Fin M)) (t : Fin r) : Fin M × Fin M := (x.1 t, x.2 t)

lemma sum_prod_site (f : Fin r → (Fin M × Fin M) → ℂ) :
    ∑ x : (Fin r → Fin M) × (Fin r → Fin M), ∏ t, f t (site x t) = ∏ t, ∑ w, f t w := by
  rw [Fintype.prod_sum]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => Fin M) (fun _ => Fin M)).sum_comp]
  rfl

def piK (A : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    Matrix ((Fin r → Fin M) × (Fin r → Fin M)) ((Fin r → Fin M) × (Fin r → Fin M)) ℂ :=
  fun x y => ∏ t, A t (site x t) (site y t)

lemma piK_mul (A B : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    piK A * piK B = piK (fun t => A t * B t) := by
  ext x y
  simp only [Matrix.mul_apply, piK, ← Finset.prod_mul_distrib]
  rw [sum_prod_site (fun t w => A t (site x t) w * B t w (site y t))]

lemma piK_ct (A : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (piK A)ᴴ = piK (fun t => (A t)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, piK]
  rw [star_prod]

lemma site_ext (x y : (Fin r → Fin M) × (Fin r → Fin M)) (h : ∀ t, site x t = site y t) : x = y := by
  have h1 : x.1 = y.1 := funext fun t => congrArg Prod.fst (h t)
  have h2 : x.2 = y.2 := funext fun t => congrArg Prod.snd (h t)
  exact Prod.ext h1 h2

lemma piK_diag (A : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hA : ∀ t w w', w ≠ w' → A t w w' = 0) (x y : (Fin r → Fin M) × (Fin r → Fin M)) (hxy : x ≠ y) :
    piK A x y = 0 := by
  have : ∃ t, site x t ≠ site y t := by
    by_contra hc
    push_neg at hc
    exact hxy (site_ext x y hc)
  obtain ⟨t, ht⟩ := this
  exact Finset.prod_eq_zero (Finset.mem_univ t) (hA t _ _ ht)

lemma piK_one : piK (fun _ : Fin r => (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [piK, Matrix.one_apply]
  · rw [piK_diag _ (fun t w w' h => by simp [Matrix.one_apply, h]) x y hxy, Matrix.one_apply,
      if_neg hxy]

lemma trace_piK (A : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (piK A).trace = ∏ t, (A t).trace := by
  simp only [Matrix.trace, Matrix.diag, piK]
  exact sum_prod_site (fun t w => A t w w)

lemma entrySum_piK (A : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    ∑ x, ∑ y, piK A x y = ∏ t, ∑ w, ∑ w', A t w w' := by
  simp only [piK]
  have : ∀ x : (Fin r → Fin M) × (Fin r → Fin M),
      ∑ y, ∏ t, A t (site x t) (site y t) = ∏ t, ∑ w', A t (site x t) w' :=
    fun x => sum_prod_site (fun t w' => A t (site x t) w')
  simp only [this]
  exact sum_prod_site (fun t w => ∑ w', A t w w')

lemma sum_piK {J : Type} [Fintype J] [DecidableEq J]
    (G : Fin r → J → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    ∑ Jf : Fin r → J, piK (fun t => G t (Jf t)) = piK (fun t => ∑ j, G t j) := by
  ext x y
  simp only [Matrix.sum_apply, piK]
  rw [Fintype.prod_sum]

def siteOp (t : Fin r) (A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    Matrix ((Fin r → Fin M) × (Fin r → Fin M)) ((Fin r → Fin M) × (Fin r → Fin M)) ℂ :=
  piK (fun u => if u = t then A else 1)

lemma siteOp_entry (t : Fin r) (A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (x y : (Fin r → Fin M) × (Fin r → Fin M)) :
    siteOp t A x y = A (site x t) (site y t) *
      ∏ u ∈ Finset.univ.erase t, (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (site x u) (site y u) := by
  unfold siteOp piK
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
  simp only [if_true]
  congr 1
  refine Finset.prod_congr rfl (fun u hu => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hu)]

lemma siteOp_add (t : Fin r) (A B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    siteOp t (A + B) = siteOp t A + siteOp t B := by
  ext x y
  rw [Matrix.add_apply, siteOp_entry, siteOp_entry, siteOp_entry, Matrix.add_apply, add_mul]

lemma siteOp_sub (t : Fin r) (A B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    siteOp t (A - B) = siteOp t A - siteOp t B := by
  ext x y
  rw [Matrix.sub_apply, siteOp_entry, siteOp_entry, siteOp_entry, Matrix.sub_apply, sub_mul]

lemma siteOp_smul (t : Fin r) (c : ℂ) (A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    siteOp t (c • A) = c • siteOp t A := by
  ext x y
  rw [Matrix.smul_apply, siteOp_entry, siteOp_entry, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc]

lemma siteOp_one (t : Fin r) : siteOp t (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) = 1 := by
  unfold siteOp
  rw [← piK_one]
  congr 1
  funext u
  split_ifs <;> rfl

lemma siteOp_sum {J : Type} [Fintype J] (t : Fin r) (f : J → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    siteOp t (∑ j, f j) = ∑ j, siteOp t (f j) := by
  ext x y
  rw [siteOp_entry, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [siteOp_entry]

lemma piK_scale (t : Fin r) (c : ℂ) (A : Fin r → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    piK (fun u => if u = t then c • A u else A u) = c • piK A := by
  ext x y
  simp only [piK, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ (fun u => A u (site x u) (site y u)) (Finset.mem_univ t)]
  simp only [if_true, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl (fun u hu => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hu)]

lemma sum_weighted {J : Type} [Fintype J] [DecidableEq J]
    (P : J → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hP : ∑ j, P j = 1) (t : Fin r) (f : J → ℂ) :
    ∑ Jf : Fin r → J, f (Jf t) • piK (fun u => P (Jf u)) = siteOp t (∑ j, f j • P j) := by
  have h1 : ∀ Jf : Fin r → J, f (Jf t) • piK (fun u => P (Jf u)) =
      piK (fun u => (fun (u : Fin r) (j : J) => if u = t then f j • P j else P j) u (Jf u)) := by
    intro Jf
    rw [← piK_scale t (f (Jf t)) (fun u => P (Jf u))]
    congr 1
    funext u
    by_cases hu : u = t
    · subst hu; simp
    · simp [hu]
  have h2 := sum_piK (r := r) (M := M) (fun (u : Fin r) (j : J) => if u = t then f j • P j else P j)
  rw [Finset.sum_congr rfl (fun Jf _ => h1 Jf), h2]
  unfold siteOp
  congr 1
  funext u
  by_cases hu : u = t
  · simp [hu]
  · simp [hu, hP]

end PiK

section Tensor
variable {d M r : ℕ}

lemma tensor_ctmul (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (I J : Fin r → Fin M) (a b : Fin r → Fin d) :
    ((tensorFam T J)ᴴ * tensorFam T I) a b = ∏ u, ((T (J u))ᴴ * T (I u)) (a u) (b u) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorFam]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [star_prod, ← Finset.prod_mul_distrib]

lemma tensor_W (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (I J I' J' : Fin r → Fin M) (t : Fin r) (h1 : ∀ u, u ≠ t → I u = J u)
    (h2 : ∀ u, u ≠ t → I' u = J' u) (h3 : I t = I' t) (h4 : J t = J' t) :
    (tensorFam T J)ᴴ * tensorFam T I = (tensorFam T J')ᴴ * tensorFam T I' := by
  ext a b
  rw [tensor_ctmul, tensor_ctmul]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  by_cases hu : u = t
  · subst hu; rw [h3, h4]
  · have hTT : ∀ i, (T i)ᴴ * T i = 1 := fun i => (Matrix.mem_unitaryGroup_iff').mp (hT i)
    rw [h1 u hu, h2 u hu, hTT, hTT]

end Tensor

section SiteTr
variable {M r : ℕ}

lemma EQE_entry (w w' : Fin M × Fin M) :
    (Emb (Fin M) * Pu' (Fin M) * (Emb (Fin M))ᴴ) w w' =
      if w.1 = w.2 ∧ w'.1 = w'.2 then ((Fintype.card (Fin M) : ℂ))⁻¹ else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emb, Pu']
  by_cases h1 : w.1 = w.2
  · by_cases h2 : w'.1 = w'.2
    · rw [if_pos ⟨h1, h2⟩]
      rw [Finset.sum_eq_single w'.1]
      · rw [Finset.sum_eq_single w.1]
        · simp [h1, h2]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · intro b _ hb
        have : ¬ (w'.1 = b ∧ w'.2 = b) := fun h => hb h.1.symm
        simp [this]
      · simp
    · rw [if_neg (fun h => h2 h.2)]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      have : ¬ (w'.1 = c ∧ w'.2 = c) := fun h => h2 (h.1.trans h.2.symm)
      simp [this]
  · rw [if_neg (fun h => h1 h.1)]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    have : ∀ b, ¬ (w.1 = b ∧ w.2 = b) := fun b h => h1 (h.1.trans h.2.symm)
    simp [this]

lemma EE_entry (w w' : Fin M × Fin M) :
    (Emb (Fin M) * (Emb (Fin M))ᴴ) w w' = if w = w' ∧ w.1 = w.2 then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emb]
  by_cases h : w = w' ∧ w.1 = w.2
  · rw [if_pos h]
    obtain ⟨rfl, h1⟩ := h
    rw [Finset.sum_eq_single w.1]
    · simp [h1]
    · intro b _ hb
      have : ¬ (w.1 = b ∧ w.2 = b) := fun h => hb h.1.symm
      simp [this]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    by_cases h1 : w.1 = c ∧ w.2 = c
    · by_cases h2 : w'.1 = c ∧ w'.2 = c
      · exfalso; apply h
        refine ⟨Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm), h1.1.trans h1.2.symm⟩
      · simp [h2]
    · simp [h1]

lemma prod_ite_site (t : Fin r) (a b : ℂ) :
    ∏ u : Fin r, (if u = t then a else b) = a * b ^ (r - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
  simp only [if_true]
  congr 1
  rw [Finset.prod_congr rfl (fun u hu => if_neg (Finset.ne_of_mem_erase hu)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]

end SiteTr

section SiteSigma
variable {d M r : ℕ}

lemma trace_mul_diagop {m : Type} [Fintype m] [DecidableEq m] (σ X : Matrix m m ℂ) (c : ℂ)
    (hσ : ∀ x, σ x x = c) (hX : ∀ x y, x ≠ y → X x y = 0) : (σ * X).trace = c * X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · rw [hσ]
  · intro y _ hy; rw [hX y x hy, mul_zero]
  · simp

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

lemma T_EE (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (H : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (hd : 0 < d) (hM : 0 < M) (hr : 1 ≤ r)
    (t : Fin r) :
    (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H))
        (SuperaddPerm.maxEnt (Fin r → Fin d)) * siteOp t (Emb (Fin M) * (Emb (Fin M))ᴴ)).trace =
      (M : ℂ)⁻¹ := by
  have hU : ∀ I, tensorFam T I ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
    intro I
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
  have hn0 : 0 < Fintype.card (Fin r → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  rw [trace_mul_diagop _ _ (((Fintype.card (Fin r → Fin M) : ℂ) ^ 2)⁻¹)
    (fun x => sigma_diag (tensorFam T) hU H hn0 x.1 x.2)]
  · unfold siteOp
    rw [trace_piK]
    have : ∀ u : Fin r, (if u = t then Emb (Fin M) * (Emb (Fin M))ᴴ else
        (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)).trace =
        if u = t then (M : ℂ) else (M : ℂ) * M := by
      intro u
      split_ifs
      · rw [trace_EE, Fintype.card_fin]
      · rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    simp only [this]
    rw [prod_ite_site, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
    ring
  · intro x y hxy
    unfold siteOp
    refine piK_diag _ (fun u w w' hww => ?_) x y hxy
    split_ifs
    · rw [EE_entry]; simp [hww]
    · simp [Matrix.one_apply, hww]

lemma entrySum_EQE (hM : 0 < M) :
    ∑ w, ∑ w', (Emb (Fin M) * Pu' (Fin M) * (Emb (Fin M))ᴴ) w w' = (M : ℂ) := by
  simp only [EQE_entry, Fintype.card_fin]
  have h1 : ∀ w : Fin M × Fin M, ∑ w' : Fin M × Fin M,
      (if w.1 = w.2 ∧ w'.1 = w'.2 then ((M : ℂ))⁻¹ else 0) =
      if w.1 = w.2 then (M : ℂ) * (M : ℂ)⁻¹ else 0 := by
    intro w
    by_cases hw : w.1 = w.2
    · simp only [hw, true_and, if_true]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    · simp [hw]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

lemma entrySum_one : ∑ w : Fin M × Fin M, ∑ w' : Fin M × Fin M,
    (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) w w' = (M : ℂ) * M := by
  simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

lemma T_EQE (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (hH : Hᴴ = H) (hF : F.PosSemidef)
    (γ ε : ℝ) (hγ0 : 0 < γ) (hε : 0 < ε) (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹)
    (htr : F.trace.re / (Fintype.card (Fin r → Fin d) : ℝ) ≤ ε)
    (hd : 0 < d) (hM : 0 < M) (hr : 1 ≤ r) (t : Fin r) :
    (1 + sPar γ ε * ((M : ℝ) - 1)) / (M : ℝ) ^ 2 ≤
      (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H))
        (SuperaddPerm.maxEnt (Fin r → Fin d)) *
          siteOp t (Emb (Fin M) * Pu' (Fin M) * (Emb (Fin M))ᴴ)).trace.re := by
  set U := tensorFam (r := r) T with hUdef
  have hU : ∀ I, U I ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := fun I => tensor_unitary T hT I
  set σ := QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H))
    (SuperaddPerm.maxEnt (Fin r → Fin d)) with hσ
  set S := siteOp t (Emb (Fin M) * Pu' (Fin M) * (Emb (Fin M))ᴴ) with hSdef
  have hn0 : 0 < Fintype.card (Fin r → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  set kR : ℝ := (Fintype.card (Fin r → Fin M) : ℝ) with hkR
  have hkR' : kR = (M : ℝ) ^ r := by rw [hkR, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  set nR : ℝ := (Fintype.card (Fin r → Fin d) : ℝ) with hnR
  have hnpos : 0 < nR := by rw [hnR]; exact_mod_cast hn0
  have hkpos : 0 < kR := by rw [hkR']; positivity
  set s := sPar γ ε with hs
  have hs0 : 0 ≤ s := by rw [hs, sPar]; positivity
  -- real form of S
  set s0 : (Fin r → Fin M) × (Fin r → Fin M) → (Fin r → Fin M) × (Fin r → Fin M) → ℝ :=
    fun y x => (if (site y t).1 = (site y t).2 ∧ (site x t).1 = (site x t).2 then (M : ℝ)⁻¹ else 0) *
      ∏ u ∈ Finset.univ.erase t, (if site y u = site x u then (1 : ℝ) else 0) with hs0def
  have hS : ∀ y x, S y x = ((s0 y x : ℝ) : ℂ) := by
    intro y x
    rw [hSdef, siteOp_entry, EQE_entry, hs0def]
    push_cast
    simp only [Matrix.one_apply, Fintype.card_fin]
    congr 1
    · split_ifs <;> simp
    · refine Finset.prod_congr rfl (fun u _ => ?_)
      split_ifs <;> simp
  have hs0nn : ∀ y x, 0 ≤ s0 y x := by
    intro y x
    simp only [hs0def]
    apply mul_nonneg
    · split_ifs <;> positivity
    · exact Finset.prod_nonneg (fun u _ => by split_ifs <;> norm_num)
  -- expand the trace
  have hexp : (σ * S).trace.re = ∑ x, ∑ y, s0 y x * (σ x y).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, hS]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [mul_comm, Complex.re_ofReal_mul]
  rw [hexp]
  -- pointwise bound
  set g : (Fin r → Fin M) × (Fin r → Fin M) → (Fin r → Fin M) × (Fin r → Fin M) → ℝ :=
    fun x y => s / kR ^ 2 + (if x = y then (1 - s) / kR ^ 2 else 0) with hg
  have hpt : ∀ x y, s0 y x * g x y ≤ s0 y x * (σ x y).re := by
    intro x y
    by_cases h0 : s0 y x = 0
    · rw [h0, zero_mul, zero_mul]
    have hpos : 0 < s0 y x := lt_of_le_of_ne (hs0nn y x) (Ne.symm h0)
    apply mul_le_mul_of_nonneg_left _ (hs0nn y x)
    -- extract the structural conditions
    have hc1 : (site y t).1 = (site y t).2 ∧ (site x t).1 = (site x t).2 := by
      by_contra hc
      apply h0
      simp only [hs0def, hc, if_false, zero_mul]
    have hc2 : ∀ u, u ≠ t → site y u = site x u := by
      intro u hu
      by_contra hc
      apply h0
      simp only [hs0def]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩) (if_neg hc), mul_zero]
    by_cases hxy : x = y
    · subst hxy
      simp only [hg, if_true]
      have hdiag : σ x x = ((Fintype.card (Fin r → Fin M) : ℂ) ^ 2)⁻¹ :=
        sigma_diag U hU H hn0 x.1 x.2
      rw [hdiag]
      have e : (((Fintype.card (Fin r → Fin M) : ℂ) ^ 2)⁻¹) = (((kR ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [hkR]; push_cast; rfl
      rw [e, Complex.ofReal_re]
      field_simp
      ring_nf
      linarith
    · simp only [hg, if_neg hxy, add_zero]
      obtain ⟨I, I'⟩ := x
      obtain ⟨J, J'⟩ := y
      simp only [site] at hc1 hc2
      have hIt : I t = I' t := hc1.2
      have hJt : J t = J' t := hc1.1
      have hoth1 : ∀ u, u ≠ t → I u = J u := fun u hu => (congrArg Prod.fst (hc2 u hu)).symm
      have hoth2 : ∀ u, u ≠ t → I' u = J' u := fun u hu => (congrArg Prod.snd (hc2 u hu)).symm
      have hneq : I t ≠ J t := by
        intro h
        apply hxy
        have e1 : I = J := funext fun u => by
          by_cases hu : u = t
          · subst hu; exact h
          · exact hoth1 u hu
        have e2 : I' = J' := funext fun u => by
          by_cases hu : u = t
          · subst hu; rw [← hIt, ← hJt]; exact h
          · exact hoth2 u hu
        rw [e1, e2]
      have hIJ : I ≠ J := fun h => hneq (congrFun h t)
      have hIJ' : I' ≠ J' := fun h => hneq (by rw [hIt, hJt]; exact congrFun h t)
      have hW : (U J)ᴴ * U I = (U J')ᴴ * U I' := tensor_W T hT I J I' J' t hoth1 hoth2 hIt hJt
      have hMM : Mm U H I' J' = Mm U H I J := by
        simp only [Mm, hIJ, hIJ', if_false, add_zero]
        rw [show H * (U J')ᴴ * U I' * H = H * ((U J')ᴴ * U I') * H by simp only [Matrix.mul_assoc],
          show H * (U J)ᴴ * U I * H = H * ((U J)ᴴ * U I) * H by simp only [Matrix.mul_assoc], hW]
      have hent := sigma_entry U H I I' J J'
      rw [hMM] at hent
      rw [show σ (I, I') (J, J') = _ from hent]
      have hov := overlap U hU H F hH hF γ ε hγ0 hε hHF htr hn0 I J hIJ
      have e : ((Fintype.card (Fin r → Fin d) : ℂ) * (Fintype.card (Fin r → Fin M) : ℂ) ^ 2)⁻¹ =
          (((nR * kR ^ 2)⁻¹ : ℝ) : ℂ) := by rw [hnR, hkR]; push_cast; rfl
      rw [e, Complex.re_ofReal_mul]
      rw [← hnR] at hov
      have hc : 0 < (nR * kR ^ 2)⁻¹ := by positivity
      calc s / kR ^ 2 = (nR * kR ^ 2)⁻¹ * (nR * s) := by field_simp
        _ ≤ (nR * kR ^ 2)⁻¹ * (Mm U H I J * (Mm U H I J)ᴴ).trace.re :=
            mul_le_mul_of_nonneg_left hov hc.le
  have hsum1 : ∑ x, ∑ y, s0 y x * g x y ≤ ∑ x, ∑ y, s0 y x * (σ x y).re :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hpt x y))
  -- entry sum and trace of S
  have hSsumC : ∑ x, ∑ y, S y x = (M : ℂ) * ((M : ℂ) * M) ^ (r - 1) := by
    rw [Finset.sum_comm, hSdef]
    unfold siteOp
    rw [entrySum_piK]
    have : ∀ u : Fin r, ∑ w, ∑ w', (if u = t then Emb (Fin M) * Pu' (Fin M) * (Emb (Fin M))ᴴ else
        (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)) w w' =
        if u = t then (M : ℂ) else (M : ℂ) * M := by
      intro u
      split_ifs
      · exact entrySum_EQE hM
      · exact entrySum_one
    simp only [this]
    exact prod_ite_site t _ _
  have hStrC : ∑ x, S x x = ((M : ℂ) * M) ^ (r - 1) := by
    have : ∑ x, S x x = S.trace := rfl
    rw [this, hSdef]
    unfold siteOp
    rw [trace_piK]
    have hMc : 0 < Fintype.card (Fin M) := by rw [Fintype.card_fin]; exact hM
    have : ∀ u : Fin r, (if u = t then Emb (Fin M) * Pu' (Fin M) * (Emb (Fin M))ᴴ else
        (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)).trace =
        if u = t then (1 : ℂ) else (M : ℂ) * M := by
      intro u
      split_ifs
      · rw [trace_emb, trace_Pu' hMc]
      · rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    simp only [this]
    rw [prod_ite_site, one_mul]
  have hSsum : ∑ x, ∑ y, s0 y x = (M : ℝ) * ((M : ℝ) * M) ^ (r - 1) := by
    have h : ((∑ x, ∑ y, s0 y x : ℝ) : ℂ) = (((M : ℝ) * ((M : ℝ) * M) ^ (r - 1) : ℝ) : ℂ) := by
      push_cast
      rw [← hSsumC]
      simp only [hS]
    exact_mod_cast h
  have hStr : ∑ x, s0 x x = ((M : ℝ) * M) ^ (r - 1) := by
    have h : ((∑ x, s0 x x : ℝ) : ℂ) = ((((M : ℝ) * M) ^ (r - 1) : ℝ) : ℂ) := by
      push_cast
      rw [← hStrC]
      simp only [hS]
    exact_mod_cast h
  have hgsum : ∑ x, ∑ y, s0 y x * g x y =
      s / kR ^ 2 * (∑ x, ∑ y, s0 y x) + (1 - s) / kR ^ 2 * (∑ x, s0 x x) := by
    simp only [hg, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
    · refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hgsum, hSsum, hStr, hkR'] at hsum1
  refine le_trans ?_ hsum1
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [hs]
  apply le_of_eq
  field_simp
  ring

end SiteSigma

section Assembly
variable {d M r : ℕ}

lemma entropy_tensor (hd : 2 ≤ d) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (hH0 : H.PosSemidef) (γ ε : ℝ)
    (hF : F.PosSemidef) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (d : ℝ) ^ r ≤ ε) :
    WolfAreaLaw.entropy (QFairEx.kronMap (chanPhi (tensorFam T) H)
        (chanConj (chanPhi (tensorFam T) H)) (SuperaddPerm.maxEnt (Fin r → Fin d))) ≤
      (r : ℝ) * entRho M (sPar γ ε) := by
  set U := tensorFam (r := r) T with hUdef
  have hU : ∀ I, U I ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := fun I => tensor_unitary T hT I
  have hH : Hᴴ = H := hH0.1
  have hn0 : 0 < Fintype.card (Fin r → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have hk0 : 0 < Fintype.card (Fin r → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have htr' : F.trace.re / (Fintype.card (Fin r → Fin d) : ℝ) ≤ ε := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; exact htr
  set σ := QFairEx.kronMap (chanPhi U H) (chanConj (chanPhi U H))
    (SuperaddPerm.maxEnt (Fin r → Fin d)) with hσ
  have hσpsd : σ.PosSemidef := sigma_psd U H F hH hF γ hγ1 hHF
  have hσtr : σ.trace = 1 := sigma_trace U hU H hn0 hk0
  have hM0 : 0 < M := by omega
  have hMc : 0 < Fintype.card (Fin M) := by rw [Fintype.card_fin]; exact hM0
  set E := Emb (Fin M) with hE
  set Q := Pu' (Fin M) with hQ
  set mR : ℝ := (M : ℝ) with hmR
  have hm2 : (2 : ℝ) ≤ mR := by rw [hmR]; exact_mod_cast hM
  set s := sPar γ ε with hs
  have hs0 : 0 ≤ s := by rw [hs, sPar]; positivity
  have hs1 : s < 1 := by
    rw [hs, sPar, div_lt_one (by positivity)]
    have : γ ^ 2 < 1 := by nlinarith
    nlinarith
  -- single-site projections
  have hQpsd_h : Qᴴ = Q := Pu'_herm
  have hQsq : Q * Q = Q := Pu'_sq hMc
  have h1Qh : (1 - Q)ᴴ = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQpsd_h]
  have h1Qs : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hQsq]
    abel
  have hEiso : Eᴴ * E = 1 := Emb_iso
  have hEEh : (1 - E * Eᴴ)ᴴ = 1 - E * Eᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hEEs : (1 - E * Eᴴ) * (1 - E * Eᴴ) = 1 - E * Eᴴ := by
    have h3 : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEiso, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, h3]
    abel
  have hconj_idem : ∀ X : Matrix (Fin M) (Fin M) ℂ, Xᴴ = X → X * X = X →
      (E * X * Eᴴ)ᴴ = E * X * Eᴴ ∧ (E * X * Eᴴ) * (E * X * Eᴴ) = E * X * Eᴴ := by
    intro X hX hXX
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX,
        Matrix.mul_assoc]
    · rw [show E * X * Eᴴ * (E * X * Eᴴ) = E * X * (Eᴴ * E) * X * Eᴴ by simp only [Matrix.mul_assoc],
        hEiso, Matrix.mul_one, Matrix.mul_assoc E X X, hXX]
  set P : Fin 3 → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
    ![E * Q * Eᴴ, E * (1 - Q) * Eᴴ, 1 - E * Eᴴ] with hP
  have hPh : ∀ j, (P j)ᴴ = P j ∧ P j * P j = P j := by
    intro j
    fin_cases j
    · exact hconj_idem Q hQpsd_h hQsq
    · exact hconj_idem (1 - Q) h1Qh h1Qs
    · exact ⟨hEEh, hEEs⟩
  have hPsum : ∑ j, P j = 1 := by
    rw [Fin.sum_univ_three]
    simp only [hP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  set α := (1 + s * (mR - 1)) / mR ^ 2 with hα
  set β := (1 - s) / mR ^ 2 with hβ
  set δ := 1 / mR ^ 2 with hδ
  have hmpos : 0 < mR := by linarith
  set b : Fin 3 → ℝ := ![α, β, δ] with hb
  have hbpos : ∀ j, 0 < b j := by
    intro j
    fin_cases j
    · show 0 < α; rw [hα]; apply div_pos _ (by positivity); nlinarith
    · show 0 < β; rw [hβ]; apply div_pos _ (by positivity); linarith
    · show 0 < δ; rw [hδ]; positivity
  set c : Fin 3 → ℝ := ![1, mR - 1, mR * mR - mR] with hc
  have hPtr : ∀ j, (P j).trace = ((c j : ℝ) : ℂ) := by
    intro j
    fin_cases j
    · show (E * Q * Eᴴ).trace = _
      rw [hE, trace_emb, hQ, trace_Pu' hMc]; simp [hc]
    · show (E * (1 - Q) * Eᴴ).trace = _
      rw [hE, trace_emb, Matrix.trace_sub, Matrix.trace_one, hQ, trace_Pu' hMc]
      simp [hc, hmR]
    · show (1 - E * Eᴴ).trace = _
      rw [Matrix.trace_sub, Matrix.trace_one, hE, trace_EE, Fintype.card_prod]
      simp [hc, hmR]
  have hbc : ∑ j, b j * c j = 1 := by
    rw [Fin.sum_univ_three]
    simp only [hb, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hα, hβ, hδ]
    field_simp
    ring
  -- global projections
  set Pg : (Fin r → Fin 3) → Matrix ((Fin r → Fin M) × (Fin r → Fin M))
      ((Fin r → Fin M) × (Fin r → Fin M)) ℂ := fun Jf => piK (fun u => P (Jf u)) with hPg
  set bG : (Fin r → Fin 3) → ℝ := fun Jf => ∏ u, b (Jf u) with hbG
  have hPgpsd : ∀ Jf, (Pg Jf).PosSemidef := by
    intro Jf
    have : Pg Jf = (piK (fun u => P (Jf u)))ᴴ * piK (fun u => P (Jf u)) := by
      rw [piK_ct, piK_mul]
      simp only [hPg]
      congr 1
      funext u
      rw [(hPh (Jf u)).1, (hPh (Jf u)).2]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hPgsum : ∑ Jf, Pg Jf = 1 := by
    simp only [hPg]
    rw [sum_piK (fun (u : Fin r) (j : Fin 3) => P j)]
    simp only [hPsum]
    exact piK_one
  have hbGpos : ∀ Jf, 0 < bG Jf := fun Jf => Finset.prod_pos (fun u _ => hbpos (Jf u))
  have hnormG : ∑ Jf, bG Jf * (Pg Jf).trace.re = 1 := by
    have : ∀ Jf : Fin r → Fin 3, bG Jf * (Pg Jf).trace.re = ∏ u, (b (Jf u) * c (Jf u)) := by
      intro Jf
      simp only [hPg, hbG]
      rw [trace_piK]
      simp only [hPtr]
      rw [← Complex.ofReal_prod, Complex.ofReal_re, ← Finset.prod_mul_distrib]
    simp only [this]
    rw [← Fintype.prod_sum (fun (u : Fin r) (j : Fin 3) => b j * c j)]
    simp only [hbc, Finset.prod_const_one]
  have hklein := klein_gen σ hσpsd hσtr Pg hPgpsd hPgsum bG hbGpos hnormG
  -- rewrite the right-hand side as a sum over sites
  have hlog : ∀ Jf, Real.log (bG Jf) = ∑ u, Real.log (b (Jf u)) := by
    intro Jf
    simp only [hbG]
    exact Real.log_prod (fun u _ => (hbpos (Jf u)).ne')
  have hsite : ∀ u : Fin r, ∑ Jf, (σ * Pg Jf).trace.re * Real.log (b (Jf u)) =
      ∑ j, Real.log (b j) * (σ * siteOp u (P j)).trace.re := by
    intro u
    have h1 : ∑ Jf, (σ * Pg Jf).trace.re * Real.log (b (Jf u)) =
        (σ * ∑ Jf : Fin r → Fin 3, ((Real.log (b (Jf u)) : ℝ) : ℂ) • Pg Jf).trace.re := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun Jf _ => ?_)
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
    rw [h1]
    simp only [hPg]
    rw [sum_weighted P hPsum u (fun j => ((Real.log (b j) : ℝ) : ℂ)), siteOp_sum, Matrix.mul_sum,
      Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [siteOp_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hrhs : -∑ Jf, (σ * Pg Jf).trace.re * Real.log (bG Jf) =
      ∑ u : Fin r, -(∑ j, Real.log (b j) * (σ * siteOp u (P j)).trace.re) := by
    simp only [hlog, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [hsite u]
  rw [hrhs] at hklein
  -- per-site bound
  have hper : ∀ u : Fin r, -(∑ j, Real.log (b j) * (σ * siteOp u (P j)).trace.re) ≤ entRho M s := by
    intro u
    have hEE : (σ * siteOp u (E * Eᴴ)).trace = (M : ℂ)⁻¹ := T_EE T hT H (by omega) hM0 hr u
    set p := (σ * siteOp u (E * Q * Eᴴ)).trace.re with hpdef
    have hp : (1 + s * ((M : ℝ) - 1)) / (M : ℝ) ^ 2 ≤ p :=
      T_EQE T hT H F hH hF γ ε hγ0 hε hHF htr' (by omega) hM0 hr u
    have hMinv : ((M : ℂ)⁻¹).re = 1 / mR := by
      rw [hmR, one_div]
      have : ((M : ℂ))⁻¹ = (((M : ℝ))⁻¹ : ℝ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hT1 : (σ * siteOp u (E * (1 - Q) * Eᴴ)).trace.re = 1 / mR - p := by
      rw [show E * (1 - Q) * Eᴴ = E * Eᴴ - E * Q * Eᴴ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one], siteOp_sub, Matrix.mul_sub,
        Matrix.trace_sub, Complex.sub_re, hEE, hMinv]
    have hT2 : (σ * siteOp u (1 - E * Eᴴ)).trace.re = 1 - 1 / mR := by
      rw [siteOp_sub, siteOp_one, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
        hσtr, hEE, hMinv, Complex.one_re]
    rw [Fin.sum_univ_three]
    simp only [hP, hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← hpdef, hT1, hT2]
    have hfin := final_alg M hM s hs0 hs1 p (by rw [← hmR]; exact hp)
    rw [← hmR] at hfin
    linarith
  calc WolfAreaLaw.entropy σ ≤ ∑ u : Fin r, -(∑ j, Real.log (b j) * (σ * siteOp u (P j)).trace.re) :=
        hklein
    _ ≤ ∑ u : Fin r, entRho M s := Finset.sum_le_sum (fun u _ => hper u)
    _ = (r : ℝ) * entRho M s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Assembly

end C1

open L4 C1 in
theorem solution (d M r : ℕ) (hd : 2 ≤ d) (hM : 2 ≤ M) (hr : 1 ≤ r)
    (T : Fin M → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ i, T i ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (H F : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (hH0 : H.PosSemidef) (γ ε : ℝ)
    (hF : F.PosSemidef) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hHF : H * H = (γ : ℂ) • (1 + F)⁻¹) (htr : F.trace.re / (d : ℝ) ^ r ≤ ε) :
    hmin (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H))) ≤
        WolfAreaLaw.entropy (QFairEx.kronMap (chanPhi (tensorFam T) H)
          (chanConj (chanPhi (tensorFam T) H)) (SuperaddPerm.maxEnt (Fin r → Fin d))) ∧
      WolfAreaLaw.entropy (QFairEx.kronMap (chanPhi (tensorFam T) H)
          (chanConj (chanPhi (tensorFam T) H)) (SuperaddPerm.maxEnt (Fin r → Fin d))) ≤
        (r : ℝ) * entRho M (sPar γ ε) := by
  have hn0 : 0 < Fintype.card (Fin r → Fin d) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have hk0 : 0 < Fintype.card (Fin r → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  refine ⟨?_, entropy_tensor hd hM hr T hT H F hH0 γ ε hF hγ0 hγ1 hε hHF htr⟩
  unfold hmin
  by_cases hb : BddBelow ((fun ρ => WolfAreaLaw.entropy
      (QFairEx.kronMap (chanPhi (tensorFam T) H) (chanConj (chanPhi (tensorFam T) H)) ρ)) ''
        {ρ | SuperaddPerm.IsDensity ρ})
  · exact csInf_le hb ⟨SuperaddPerm.maxEnt (Fin r → Fin d), maxEnt_density hn0, rfl⟩
  · rw [Real.sInf_of_not_bddBelow hb]
    exact entropy_nonneg_density _ ⟨sigma_psd (tensorFam T) H F hH0.1 hF γ hγ1 hHF,
      sigma_trace (tensorFam T) (fun I => tensor_unitary T hT I) H hn0 hk0⟩
