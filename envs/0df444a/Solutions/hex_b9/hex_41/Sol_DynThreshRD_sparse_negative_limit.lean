-- Prove2me | solution 1 for DynThreshRD.sparse_negative_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:34:52.190848+00:00
-- url     : https://prove2.me/submissions/ddc599f1-63d1-443a-922d-2b0366306117

import Theorems.hex_5b.hex_5e.Thm_DynThreshRD_sparse_empirical_score
import Theorems.hex_cb.hex_8f.Thm_DynThreshRD_sparse_group_concentration
import Theorems.hex_87.hex_88.Thm_DynThreshRD_sparse_negative_contrast
import Theorems.hex_6d.hex_8d.Thm_DynThreshRD_sparse_conditions
import Theorems.hex_57.hex_40.Thm_DynThreshRD_component_consistency
import Theorems.hex_c2.hex_0f.Thm_DynThreshRD_empirical_design_limit
import Theorems.hex_33.hex_72.Thm_DynThreshRD_empirical_FWL
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set Finset Matrix
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
private lemma cip_map {ι : Type*} [Fintype ι] (X : ι → ∀ n, Ω n → ℝ) (x : ι → ℝ)
    (hX : ∀ i, ConvInProb μ (X i) (x i)) (g : (ι → ℝ) → ℝ) (hg : ContinuousAt g x) :
    ConvInProb μ (fun n ω => g (fun i => X i n ω)) (g x) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg ε hε
  have hsub : ∀ n, {ω | ε ≤ |g (fun i => X i n ω) - g x|} ⊆
      ⋃ i, {ω | δ / 2 ≤ |X i n ω - x i|} := by
    intro n ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hd : dist (fun i => X i n ω) x < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun i => ?_) (by linarith : δ / 2 < δ)
      rw [Real.dist_eq]; exact (hcon i).le
    have := hδg hd
    rw [Real.dist_eq] at this
    exact absurd hω (by simp only [Set.mem_ofPred_eq, not_le]; exact this)
  have hlim : Tendsto (fun n => ∑ i, μ n {ω | δ / 2 ≤ |X i n ω - x i|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _i : ι, 0 by simp]
    exact tendsto_finsetSum _ fun i _ => hX i (δ / 2) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)
private lemma cip_congr {X Y : ∀ n, Ω n → ℝ} {x : ℝ} (hY : ConvInProb μ Y x)
    (hXY : Tendsto (fun n => μ n {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) : ConvInProb μ X x := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ |X n ω - x|} ⊆ {ω | X n ω ≠ Y n ω} ∪ {ω | ε ≤ |Y n ω - x|} := by
    intro n ω hω
    by_cases h : X n ω = Y n ω
    · right; simpa [Set.mem_ofPred_eq, ← h] using hω
    · left; exact h
  have := hXY.add (hY ε hε)
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
end
private abbrev μ (k : ℕ) := sampleLaw model 0 (size k)
private abbrev b (k : ℕ) := width (epoch k)
private def Cmap (i : Fin 3) (v : Bool × Option (Fin 3) → ℝ) :=
  v (false,some i) - v (false,none)*(v (false,some i)+v (true,some i))/(v (false,none)+v (true,none))
private def q (i : Fin 3) := Cmap i (fun j => groupMoment j.1 j.2)
private lemma score_limit (i : Fin 3) : ConvInProb μ
    (fun k D => (b k ^2)⁻¹ * vemp (1/2) 0 triangle (b k) (size k) .Y D i) (q i) := by
  let X (j : Bool × Option (Fin 3)) (k : ℕ) (D : Sample (size k)) := empiricalMoment D (epoch k) j.1 j.2
  let x (j : Bool × Option (Fin 3)) := groupMoment j.1 j.2
  have hX (j) : ConvInProb μ (X j) (x j) := sparse_group_concentration j.1 j.2
  have hC : ContinuousAt (Cmap i) x := by
    have hx : x (false,none) + x (true,none) ≠ 0 := (add_pos sparse_negative_contrast.1 sparse_negative_contrast.2.1).ne'
    unfold Cmap
    have ev (j : Bool × Option (Fin 3)) : ContinuousAt (fun v : Bool × Option (Fin 3) → ℝ => v j) x := (continuous_apply j).continuousAt
    exact (ev _).sub (((ev _).mul ((ev _).add (ev _))).div ((ev _).add (ev _)) hx)
  apply cip_congr (cip_map X x hX (Cmap i) hC)
  convert tendsto_const_nhds (x := (0:ℝ≥0∞)) using 1
  funext k
  exact ae_iff.mp ((sparse_empirical_score k).mono fun D hd => (hd i))

private abbrev J := (Fin 3 × Fin 3) ⊕ Fin 3
private def matOf (v : J → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => v (.inl (i,j))
private def phi (v : J → ℝ) := ((matOf v)⁻¹ *ᵥ (fun i => v (.inr i))) 0
private lemma cm : Continuous matOf := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
private lemma cphi (x : J → ℝ) (hx : (matOf x).det ≠ 0) : ContinuousAt phi x := by
  have hi : ContinuousAt (fun v => (matOf v)⁻¹) x := (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hx)).comp cm.continuousAt
  unfold phi
  simp only [Matrix.mulVec,dotProduct]
  exact tendsto_finsetSum _ fun j _ =>
    ((continuous_apply j).continuousAt.comp ((continuous_apply 0).continuousAt.comp hi)).mul (continuous_apply _).continuousAt

private lemma rates_h (k : ℕ) : bandwidth (size k) = b k := (sparse_rates.2.2.2.2.2.2 k).1
private lemma cip_size {X : ∀ n, Sample n → ℝ} {x : ℝ} (hX : ConvInProb (sampleLaw model 0) X x) :
    ConvInProb μ (fun k => X (size k)) x :=
  fun ε hε => (hX ε hε).comp sparse_rates.2.2.2.2.2.1
private lemma num_limit :
    ∃ z : ℝ, z<0 ∧ ConvInProb μ
      (fun k D => (b k^2)⁻¹ * tauHat (1/2) 0 triangle (b k) (size k) .Y D) z := by
  let F := Fdens model ⊤ (1/2) 0 density 0
  have hf : 0<F := (component_consistency _ _ _ _ _ _ _ _ sparse_conditions.2).1
  let X : J → ∀ k, Sample (size k) → ℝ := Sum.elim
    (fun ij k D => Memp (1/2) 0 triangle (b k) (size k) D ij.1 ij.2)
    (fun i k D => (b k ^ 2)⁻¹ * vemp (1/2) 0 triangle (b k) (size k) .Y D i)
  let x : J → ℝ := Sum.elim (fun ij => F*Mlim triangle ij.1 ij.2) q
  have hX (j) : ConvInProb μ (X j) (x j) := by
    rcases j with ⟨i,l⟩|i
    · dsimp only [X,x,F,Sum.elim_inl]
      simpa only [rates_h,id_eq] using cip_size (empirical_design_limit _ _ _ _ _ _ _ _ sparse_conditions.2 i l)
    · exact score_limit i
  have hmat : matOf x = F • Mlim triangle := rfl
  have hsign : ((Mlim triangle)⁻¹ *ᵥ q) 0 < 0 := sparse_negative_contrast.2.2
  have hunit : IsUnit (Mlim triangle).det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h,Matrix.zero_mulVec] at hsign
    exact lt_irrefl _ hsign
  have hinv : (F • Mlim triangle)⁻¹ = F⁻¹ • (Mlim triangle)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _ hunit,smul_smul,inv_mul_cancel₀ hf.ne',one_smul]
  have hd : (matOf x).det ≠ 0 := by rw [hmat,Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hf.ne') hunit.ne_zero
  refine ⟨phi x,?_,?_⟩
  · unfold phi; rw [hmat,hinv,Matrix.smul_mulVec]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hf) hsign
  · apply cip_congr (cip_map X x hX phi (cphi x hd))
    let det (v : J → ℝ) := (matOf v).det
    have hc : ContinuousAt det x := cm.matrix_det.continuousAt
    have hD := cip_map X x hX det hc (|det x|) (abs_pos.mpr hd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD (fun _ => bot_le) fun k => measure_mono ?_
    intro D hne
    by_contra hsmall
    apply hne
    have hm : (Memp (1/2) 0 triangle (b k) (size k) D).det ≠ 0 := by
      intro hz
      apply hsmall
      change |det x| ≤ |(Memp (1/2) 0 triangle (b k) (size k) D).det - det x|
      rw [hz,zero_sub,abs_neg]
    rw [empirical_FWL (1/2) 0 triangle (b k) (size k) (size k) .Y D (by norm_num) (pow_pos (by norm_num) _) (fun _ => le_max_left _ _) (isUnit_iff_ne_zero.mpr hm)]
    change _ = ((Memp (1/2) 0 triangle (b k) (size k) D)⁻¹ *ᵥ ((b k^2)⁻¹ • (vemp (1/2) 0 triangle (b k) (size k) .Y D))) 0
    rw [Matrix.mulVec_smul]; rfl

theorem solution : ∃ z : ℝ, z<0 ∧ ConvInProb (fun k => sampleLaw model 0 (size k))
    (fun k D => Real.sqrt ((size k:ℝ)*bandwidth (size k)) *
      tauHatRD (1/2) 0 triangle (bandwidth (size k)) (size k) D) z := by
  obtain ⟨z,hz,hn⟩ := num_limit
  let a := tauR model ⊤ (1/2) 0 density .A
  obtain ⟨_,ha,hcomp⟩ := component_consistency _ _ _ _ _ _ _ _ sparse_conditions.2
  have hA : ConvInProb μ (fun k D => tauHat (1/2) 0 triangle (b k) (size k) .A D) a := by
    simpa only [rates_h,id_eq] using cip_size (hcomp .A)
  refine ⟨z/a,div_neg_of_neg_of_pos hz ha,?_⟩
  let X : Bool → ∀ k, Sample (size k) → ℝ := fun tag => if tag then
    (fun k D => tauHat (1/2) 0 triangle (b k) (size k) .A D)
    else (fun k D => (b k^2)⁻¹ * tauHat (1/2) 0 triangle (b k) (size k) .Y D)
  let x (tag : Bool) := if tag then a else z
  have hX (tag : Bool) : ConvInProb μ (X tag) (x tag) := by cases tag; exacts [hn,hA]
  have hl := cip_map X x hX (fun v => v false / v true) ((continuous_apply false).continuousAt.div (continuous_apply true).continuousAt ha.ne')
  have e (k : ℕ) (D : Sample (size k)) : Real.sqrt ((size k:ℝ)*bandwidth (size k)) *
      tauHatRD (1/2) 0 triangle (bandwidth (size k)) (size k) D = X false k D / X true k D := by
    rw [(sparse_rates.2.2.2.2.2.2 k).2.1,rates_h,tauHatRD]
    exact (mul_div_assoc _ _ _).symm
  simp_rw [e]
  exact hl
