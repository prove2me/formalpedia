-- Prove2me | solution 1 for EthierKurtz.SMI.canon_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:04:32.619102+00:00
-- url     : https://prove2.me/submissions/ec272433-befb-46b0-b40b-9ca1b51a2599

import Mathlib
import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_4b.hex_14.Thm_EthierKurtz_SMI_mixing_cov_bound
import Theorems.hex_2f.hex_61.Thm_EthierKurtz_SMI_maximal_sq_le
import Theorems.hex_7b.hex_c7.Thm_EthierKurtz_SMI_canon_condExp_shift
import Theorems.hex_70.hex_4c.Thm_EthierKurtz_SMI_canon_cov
import Theorems.hex_e9.hex_f8.Thm_EthierKurtz_SMI_shift_ergodic_of_mixing
import Theorems.hex_e9.hex_5b.Thm_OAI_EntropyRateDimension_ErgodicAux_ae_tendsto_average

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.ApproxAux

set_option warn.classDefReducibility false in
/-- the past up to `j` -/
noncomputable def F (j : ℤ) : MeasurableSpace (ℤ → ℝ) :=
  ⨆ i : {i : ℤ // i ≤ j}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance

/-- shift by `k` -/
def sh (k : ℕ) (x : ℤ → ℝ) : ℤ → ℝ := fun i => x (i + k)

lemma sh_apply (k : ℕ) (x : ℤ → ℝ) (i : ℤ) : sh k x i = x (i + k) := rfl

lemma sh_sh (a b : ℕ) (x : ℤ → ℝ) : sh a (sh b x) = sh (a + b) x := by
  ext i; simp only [sh]; congr 1; push_cast; ring

lemma sh_zero (x : ℤ → ℝ) : sh 0 x = x := by ext i; simp [sh]

lemma measurable_sh (k : ℕ) : Measurable (sh k) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma F_le (j : ℤ) : F j ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)) :=
  iSup_le fun i => (measurable_pi_apply i.val).comap_le

lemma F_mono {j j' : ℤ} (h : j ≤ j') : F j ≤ F j' :=
  iSup_le fun i => le_iSup_of_le (⟨i.val, i.2.trans h⟩ : {i : ℤ // i ≤ j'}) le_rfl

lemma measurable_coord {i j : ℤ} (h : i ≤ j) : Measurable[F j] (fun x : ℤ → ℝ => x i) :=
  Measurable.of_comap_le (le_iSup_of_le (⟨i, h⟩ : {i : ℤ // i ≤ j}) le_rfl)

lemma comap_sh_F (k : ℕ) (j : ℤ) : (F j).comap (sh k) = F (j + k) := by
  unfold F
  rw [MeasurableSpace.comap_iSup]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (⟨i.val + k, by linarith [i.2]⟩ : {i : ℤ // i ≤ j + k}) le_rfl
  · refine iSup_le fun i => ?_
    refine le_iSup_of_le (⟨i.val - k, by linarith [i.2]⟩ : {i : ℤ // i ≤ j}) ?_
    rw [MeasurableSpace.comap_comp]
    apply le_of_eq
    congr 1
    ext x; simp [sh]

lemma measurable_sh_F (k : ℕ) (j : ℤ) : Measurable[F (j + k), F j] (sh k) := by
  rw [measurable_iff_comap_le, comap_sh_F]

section
variable (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
include hs

lemma map_sh (k : ℕ) : μ.map (sh k) = μ := by
  induction k with
  | zero => rw [show sh 0 = id from funext sh_zero, Measure.map_id]
  | succ k ih =>
    have h1 : sh (k + 1) = sh k ∘ (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) := by
      ext x i; simp only [Function.comp_apply, sh]; congr 1; push_cast; ring
    have hB : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [h1, ← Measure.map_map (measurable_sh k) hB, hs, ih]

lemma mp_sh (k : ℕ) : MeasurePreserving (sh k) μ μ := ⟨measurable_sh k, map_sh μ hs k⟩

lemma integral_sh (k : ℕ) (f : (ℤ → ℝ) → ℝ) (hf : AEStronglyMeasurable f μ) :
    ∫ x, f (sh k x) ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_map (measurable_sh k).aemeasurable (by rwa [map_sh μ hs k]), map_sh μ hs k]

lemma condExp_sh (k : ℕ) (j : ℤ) (g : (ℤ → ℝ) → ℝ) (hg : Integrable g μ) :
    μ[fun x => g (sh k x) | F (j + k)] =ᵐ[μ] fun x => μ[g | F j] (sh k x) :=
  canon_condExp_shift μ hs k j g hg

lemma ae_comp_sh {f g : (ℤ → ℝ) → ℝ} (h : f =ᵐ[μ] g) (k : ℕ) :
    (fun x => f (sh k x)) =ᵐ[μ] fun x => g (sh k x) :=
  (mp_sh μ hs k).quasiMeasurePreserving.ae_eq_comp h

lemma memLp_sh {f : (ℤ → ℝ) → ℝ} {p : ℝ≥0∞} (h : MemLp f p μ) (k : ℕ) :
    MemLp (fun x => f (sh k x)) p μ :=
  h.comp_measurePreserving (mp_sh μ hs k)

lemma eLpNorm_sh {f : (ℤ → ℝ) → ℝ} {p : ℝ≥0∞} (h : AEStronglyMeasurable f μ) (k : ℕ) :
    eLpNorm (fun x => f (sh k x)) p μ = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving h (mp_sh μ hs k)

end


lemma measurable_sh_F' (k : ℕ) (j j' : ℤ) (h : j' = j + k) : Measurable[F j', F j] (sh k) := by
  subst h; exact measurable_sh_F k j

/-- `∑_{i ≤ m} x_i` -/
def g (m : ℕ) (x : ℤ → ℝ) : ℝ := ∑ i ∈ Finset.range (m + 1), x i

lemma g_sh (m : ℕ) (x : ℤ → ℝ) : g m (sh 1 x) = ∑ i ∈ Finset.range (m + 1), x ((i : ℤ) + 1) := by
  simp [g, sh]

lemma g_sub_g_sh (m : ℕ) (x : ℤ → ℝ) : g m x - g m (sh 1 x) = x 0 - x ((m : ℤ) + 1) := by
  rw [g_sh, g, ← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub' (fun i : ℕ => x (i : ℤ)) (m + 1)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
  exact this

lemma measurable_g (m : ℕ) : Measurable (g m) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply _

section
variable (μ : Measure (ℤ → ℝ))

/-- `Θ = E[∑_{i ≤ m} x_i | F_0]` -/
noncomputable def Θ (m : ℕ) : (ℤ → ℝ) → ℝ := μ[g m | F 0]

/-- `V = E[x_{m+1} | F_0]` -/
noncomputable def V (m : ℕ) : (ℤ → ℝ) → ℝ := μ[fun x => x ((m : ℤ) + 1) | F 0]

/-- `D₀ = Θ ∘ T - E[Θ ∘ T | F_0]` -/
noncomputable def D0 (m : ℕ) : (ℤ → ℝ) → ℝ :=
  fun x => Θ μ m (sh 1 x) - μ[fun y => Θ μ m (sh 1 y) | F 0] x

lemma Θ_sm (m : ℕ) : StronglyMeasurable[F 0] (Θ μ m) := stronglyMeasurable_condExp
lemma V_sm (m : ℕ) : StronglyMeasurable[F 0] (V μ m) := stronglyMeasurable_condExp

lemma ΘT_meas (m : ℕ) : Measurable[F 1] (fun x => Θ μ m (sh 1 x)) :=
  (Θ_sm μ m).measurable.comp (measurable_sh_F' 1 0 1 (by norm_num))

lemma D0_meas (m : ℕ) : Measurable[F 1] (D0 μ m) := by
  have h2 : Measurable[F 1] (μ[fun y => Θ μ m (sh 1 y) | F 0]) :=
    (stronglyMeasurable_condExp.measurable).mono (F_mono (by norm_num)) le_rfl
  exact (ΘT_meas μ m).sub h2

lemma Θ_measurable (m : ℕ) : Measurable (Θ μ m) := (Θ_sm μ m).measurable.mono (F_le 0) le_rfl
lemma V_measurable (m : ℕ) : Measurable (V μ m) := (V_sm μ m).measurable.mono (F_le 0) le_rfl
lemma D0_measurable (m : ℕ) : Measurable (D0 μ m) := (D0_meas μ m).mono (F_le 1) le_rfl

variable [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
  {p : ℝ≥0∞} (hp : 1 ≤ p) (hx : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) p μ)

include hp hx in
lemma g_memLp (m : ℕ) : MemLp (g m) p μ := by
  have := memLp_finsetSum' (Finset.range (m + 1)) (fun i _ => hx (i : ℤ))
  convert this using 1
  ext x; simp [g]

include hp hx in
lemma Θ_memLp (m : ℕ) : MemLp (Θ μ m) p μ := (g_memLp μ hp hx m).condExp hp

include hp hx in
lemma V_memLp (m : ℕ) : MemLp (V μ m) p μ := (hx _).condExp hp

include hs hp hx in
lemma D0_memLp (m : ℕ) : MemLp (D0 μ m) p μ := by
  have h1 := memLp_sh μ hs (Θ_memLp μ hp hx m) 1
  exact h1.sub (h1.condExp hp)

include hs hp hx in
/-- `E[Θ ∘ T | F_0] = E[∑_{i ≤ m} x_{i+1} | F_0]` -/
lemma condExp_ΘT (m : ℕ) :
    μ[fun y => Θ μ m (sh 1 y) | F 0] =ᵐ[μ] μ[fun y => g m (sh 1 y) | F 0] := by
  have hint := (g_memLp μ hp hx m).integrable hp
  have h1 := condExp_sh μ hs 1 0 (g m) hint
  rw [show (0 : ℤ) + ((1 : ℕ) : ℤ) = 1 by norm_num] at h1
  refine (condExp_congr_ae h1.symm).trans ?_
  exact condExp_condExp_of_le (F_mono (by norm_num)) (F_le 1)

include hs hp hx in
/-- the key identity at time `0` -/
lemma key0 (m : ℕ) :
    ∀ᵐ x ∂μ, x 0 = D0 μ m x + Θ μ m x - Θ μ m (sh 1 x) + V μ m x := by
  have hint := (g_memLp μ hp hx m).integrable hp
  have hintT : Integrable (fun y => g m (sh 1 y)) μ := (memLp_sh μ hs (g_memLp μ hp hx m) 1).integrable hp
  have hsub := condExp_sub (m := F 0) hint hintT
  have heq : (g m - fun y => g m (sh 1 y)) = (fun x : ℤ → ℝ => x 0) - fun x => x ((m : ℤ) + 1) := by
    ext x; simp only [Pi.sub_apply]; exact g_sub_g_sh m x
  rw [heq] at hsub
  have h0i : Integrable (fun x : ℤ → ℝ => x 0) μ := (hx 0).integrable hp
  have hmi : Integrable (fun x : ℤ → ℝ => x ((m : ℤ) + 1)) μ := (hx _).integrable hp
  have hsub2 := condExp_sub (m := F 0) h0i hmi
  have h0 : μ[fun x : ℤ → ℝ => x 0 | F 0] = fun x => x 0 :=
    condExp_of_stronglyMeasurable (F_le 0) (measurable_coord le_rfl).stronglyMeasurable h0i
  filter_upwards [condExp_ΘT μ hs hp hx m, hsub, hsub2] with x h1 h2 h3
  simp only [Pi.sub_apply] at h2 h3
  rw [h0] at h3
  simp only [D0, V, Θ] at *
  rw [h1]
  linarith

include hs hp hx in
/-- the key identity at time `k` -/
lemma key (m k : ℕ) :
    ∀ᵐ x ∂μ, x k = D0 μ m (sh k x) + Θ μ m (sh k x) - Θ μ m (sh (k + 1) x) + V μ m (sh k x) := by
  have h := ae_comp_sh μ hs (f := fun x : ℤ → ℝ => x 0)
    (g := fun x => D0 μ m x + Θ μ m x - Θ μ m (sh 1 x) + V μ m x) (key0 μ hs hp hx m) k
  filter_upwards [h] with x hx
  simp only [sh_sh] at hx
  have e : x k = sh k x 0 := by simp [sh]
  rw [e, add_comm k 1]; exact hx

end

/-- the filtration `k ↦ F_{k + c}` -/
noncomputable def filt (c : ℕ) : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)) where
  seq k := F ((k : ℤ) + c)
  mono' a b hab := F_mono (by omega)
  le' k := F_le _

lemma filt_apply (c k : ℕ) : filt c k = F ((k : ℤ) + c) := rfl

section
variable (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
  (hx : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ)

include hs hx in
lemma condExp_D0 (m : ℕ) : μ[D0 μ m | F 0] =ᵐ[μ] 0 := by
  have h1 := memLp_sh μ hs (Θ_memLp μ one_le_two hx m) 1
  have hi1 : Integrable (fun y => Θ μ m (sh 1 y)) μ := h1.integrable one_le_two
  have hsub := condExp_sub (m := F 0) hi1 (integrable_condExp (m := F 0) (f := fun y => Θ μ m (sh 1 y)))
  have hcc : μ[μ[fun y => Θ μ m (sh 1 y) | F 0] | F 0] = μ[fun y => Θ μ m (sh 1 y) | F 0] :=
    condExp_of_stronglyMeasurable (F_le 0) stronglyMeasurable_condExp integrable_condExp
  have e : D0 μ m = (fun y => Θ μ m (sh 1 y)) - μ[fun y => Θ μ m (sh 1 y) | F 0] := rfl
  rw [e]
  filter_upwards [hsub] with x hx
  rw [hx, hcc]; simp

include hs hx in
lemma integral_D0 (m : ℕ) : ∫ x, D0 μ m x ∂μ = 0 := by
  rw [← integral_condExp (F_le 0), integral_congr_ae (condExp_D0 μ hs hx m)]
  simp

include hs hx in
lemma condExp_D0_sh (m k : ℕ) :
    μ[fun x => D0 μ m (sh k x) | F k] =ᵐ[μ] 0 := by
  have h := condExp_sh μ hs k 0 (D0 μ m) ((D0_memLp μ hs one_le_two hx m).integrable one_le_two)
  rw [zero_add] at h
  refine h.trans ?_
  have h2 := ae_comp_sh μ hs (condExp_D0 μ hs hx m) k
  exact h2

/-- The output martingale differences `D k = D₀ ∘ θ^{k+1}`. -/
noncomputable def Dk (m k : ℕ) : (ℤ → ℝ) → ℝ := fun x => D0 μ m (sh (k + 1) x)

lemma Dk_meas (m k : ℕ) : Measurable[filt 2 k] (Dk μ m k) := by
  rw [filt_apply]
  exact (D0_meas μ m).comp (measurable_sh_F' (k + 1) 1 _ (by push_cast; ring))

include hs hx in
lemma Dk_memLp (m k : ℕ) : MemLp (Dk μ m k) 2 μ :=
  memLp_sh μ hs (D0_memLp μ hs one_le_two hx m) (k + 1)

include hs in
lemma identDistrib_sh (f : (ℤ → ℝ) → ℝ) (hf : Measurable f) (k : ℕ) :
    IdentDistrib (fun x => f (sh k x)) f μ μ where
  aemeasurable_fst := (hf.comp (measurable_sh k)).aemeasurable
  aemeasurable_snd := hf.aemeasurable
  map_eq := by
    rw [show (fun x => f (sh k x)) = f ∘ sh k from rfl, ← Measure.map_map hf (measurable_sh k),
      map_sh μ hs k]

include hs in
lemma Dk_ident (m k : ℕ) : IdentDistrib (Dk μ m k) (Dk μ m 0) μ μ :=
  (identDistrib_sh μ hs _ (D0_measurable μ m) (k + 1)).trans
    (identDistrib_sh μ hs _ (D0_measurable μ m) 1).symm

include hs hx in
lemma Dk_mart (m k : ℕ) : μ[Dk μ m (k + 1) | filt 2 k] =ᵐ[μ] 0 := by
  rw [filt_apply]
  have := condExp_D0_sh μ hs hx m (k + 2)
  convert this using 3
  all_goals first | rfl | (push_cast; ring)

include hs hx in
lemma integral_Dk0 (m : ℕ) : ∫ x, Dk μ m 0 x ∂μ = 0 := by
  show ∫ x, D0 μ m (sh (0 + 1) x) ∂μ = 0
  rw [integral_sh μ hs _ _ (D0_measurable μ m).aestronglyMeasurable, integral_D0 μ hs hx]

include hs hx in
/-- error decomposition: `R_j = Θ_1 - Θ_{j+1} + ∑_{k<j} V_{k+1}` -/
lemma R_decomp (m : ℕ) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, ∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x) =
      Θ μ m (sh 1 x) - Θ μ m (sh (j + 1) x) + ∑ k ∈ Finset.range j, V μ m (sh (k + 1) x) := by
  have h := ae_all_iff.2 fun k : ℕ => key μ hs one_le_two hx m (k + 1)
  filter_upwards [h] with x hx j
  have e : ∀ k ∈ Finset.range j, x ((k : ℤ) + 1) - Dk μ m k x =
      (Θ μ m (sh (k + 1) x) - Θ μ m (sh (k + 1 + 1) x)) + V μ m (sh (k + 1) x) := by
    intro k _
    have := hx k
    push_cast at this
    rw [Dk, this]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun k => Θ μ m (sh (k + 1) x)) j]

end

lemma two_le_r {δ : ℝ} (hδ : 0 < δ) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
  rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma one_le_r {δ : ℝ} (hδ : 0 < δ) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) :=
  one_le_two.trans (two_le_r hδ)

section
variable (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
  {δ : ℝ} (hδ : 0 < δ) (hr : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) (ENNReal.ofReal (2 + δ)) μ)
  (hc : ∀ k : ℤ, ∫ x, x k ∂μ = 0)

/-- the mixing coefficient `φ(L)^a` as a real number -/
noncomputable def phiA (μ : Measure (ℤ → ℝ)) (δ : ℝ) (L : ℕ) : ℝ :=
  ((stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) L).toReal) ^ (δ / (1 + δ))

lemma phiA_nonneg (L : ℕ) : 0 ≤ phiA μ δ L := Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- `‖x_0‖_r` -/
noncomputable def C0 (μ : Measure (ℤ → ℝ)) (δ : ℝ) : ℝ :=
  (eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ).toReal

include hs hr in
lemma eLpNorm_coord (L : ℕ) :
    eLpNorm (fun x : ℤ → ℝ => x L) (ENNReal.ofReal (2 + δ)) μ =
      eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ := by
  have := eLpNorm_sh μ hs (f := fun x : ℤ → ℝ => x 0) (p := ENNReal.ofReal (2 + δ))
    (hr 0).aestronglyMeasurable L
  rw [← this]
  congr 1
  ext x; simp [sh]

include hs hδ hr hc in
lemma abs_mul_condExp_le (Z : (ℤ → ℝ) → ℝ) (hZ : StronglyMeasurable[F 0] Z)
    (hZr : MemLp Z (ENNReal.ofReal (2 + δ)) μ) (L : ℕ) :
    ∫ x, |Z x * μ[fun y : ℤ → ℝ => y (L : ℤ) | F 0] x| ∂μ ≤
      4 * (1 + 1 / δ) * (eLpNorm Z (ENNReal.ofReal (2 + δ)) μ).toReal * C0 μ δ * phiA μ δ L := by
  set c := μ[fun y : ℤ → ℝ => y (L : ℤ) | F 0] with hcdef
  set Z' : (ℤ → ℝ) → ℝ := fun x => if 0 ≤ c x then |Z x| else -|Z x| with hZ'def
  have hcm : Measurable[F 0] c := stronglyMeasurable_condExp.measurable
  have hZ'm : Measurable[F 0] Z' :=
    Measurable.ite (hcm measurableSet_Ici) (continuous_abs.measurable.comp hZ.measurable)
      ((continuous_abs.neg).measurable.comp hZ.measurable)
  have hnorm : ∀ x, ‖Z' x‖ = ‖Z x‖ := by
    intro x; simp only [hZ'def, Real.norm_eq_abs]; split_ifs <;> simp
  have hZ'r : MemLp Z' (ENNReal.ofReal (2 + δ)) μ :=
    hZr.congr_norm (hZ'm.mono (F_le 0) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun x => (hnorm x).symm)
  have hZ'n : eLpNorm Z' (ENNReal.ofReal (2 + δ)) μ = eLpNorm Z (ENNReal.ofReal (2 + δ)) μ :=
    eLpNorm_congr_norm_ae (Eventually.of_forall hnorm)
  have hpt : ∀ x, |Z x * c x| = Z' x * c x := by
    intro x; simp only [hZ'def]
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg h]
    · rw [abs_mul, abs_of_neg (not_le.1 h)]; ring
  have hxL2 : MemLp (fun y : ℤ → ℝ => y (L : ℤ)) 2 μ := (hr _).mono_exponent (two_le_r hδ)
  have hint : Integrable (Z' * fun y : ℤ → ℝ => y (L : ℤ)) μ :=
    (hZ'r.mono_exponent (two_le_r hδ)).integrable_mul hxL2
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := F 0) hZ'm.stronglyMeasurable hint
    (hxL2.integrable one_le_two)
  have h1 : ∫ x, |Z x * c x| ∂μ = ∫ x, Z' x * (fun y : ℤ → ℝ => y (L : ℤ)) x ∂μ := by
    simp_rw [hpt]
    have h2 : ∫ x, (μ[Z' * fun y : ℤ → ℝ => y (L : ℤ) | F 0]) x ∂μ =
        ∫ x, (Z' * fun y : ℤ → ℝ => y (L : ℤ)) x ∂μ := integral_condExp (F_le 0)
    refine (integral_congr_ae ?_).trans h2
    filter_upwards [hpull] with x hx
    rw [hx]; rfl
  have hmix := mixing_cov_bound μ (fun k (x : ℤ → ℝ) => x k) (fun k => measurable_pi_apply k) δ hδ L
    (hr L) Z' hZ'm hZ'r
  simp only at hmix
  rw [hc, mul_zero, sub_zero, eLpNorm_coord μ hs hr L, hZ'n] at hmix
  rw [h1]
  exact (le_abs_self _).trans hmix

include hs hr in
lemma V_norm_le (hδ : 0 < δ) (m : ℕ) :
    (eLpNorm (V μ m) (ENNReal.ofReal (2 + δ)) μ).toReal ≤ C0 μ δ := by
  have h1 := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := F 0)
    (fun x : ℤ → ℝ => x ((m : ℤ) + 1)) (one_le_r hδ)
  have h2 := eLpNorm_coord μ hs hr (m + 1)
  push_cast at h2
  rw [h2] at h1
  exact ENNReal.toReal_mono (hr 0).2.ne h1

lemma C0_nonneg : 0 ≤ C0 μ δ := ENNReal.toReal_nonneg

/-- the constant `K = 4 (1 + 1/δ) ‖x_0‖_r²` -/
noncomputable def K (μ : Measure (ℤ → ℝ)) (δ : ℝ) : ℝ := 4 * (1 + 1 / δ) * C0 μ δ * C0 μ δ

include hδ in
lemma K_nonneg : 0 ≤ K μ δ := by
  unfold K; have := C0_nonneg μ (δ := δ); have : 0 < 1 / δ := by positivity
  positivity

include hs hδ hr hc in
lemma abs_mul_condExp_le' (Z : (ℤ → ℝ) → ℝ) (hZ : StronglyMeasurable[F 0] Z)
    (hZr : MemLp Z (ENNReal.ofReal (2 + δ)) μ)
    (hZn : (eLpNorm Z (ENNReal.ofReal (2 + δ)) μ).toReal ≤ C0 μ δ) (L : ℕ) :
    ∫ x, |Z x * μ[fun y : ℤ → ℝ => y (L : ℤ) | F 0] x| ∂μ ≤ K μ δ * phiA μ δ L := by
  refine (abs_mul_condExp_le μ hs hδ hr hc Z hZ hZr L).trans ?_
  unfold K
  have h0 := C0_nonneg μ (δ := δ)
  have h1 := phiA_nonneg μ (δ := δ) L
  have : 0 < 1 / δ := by positivity
  gcongr

include hs hδ hr hc in
lemma V_sq_le (m : ℕ) : ∫ x, V μ m x ^ 2 ∂μ ≤ K μ δ * phiA μ δ (m + 1) := by
  have h := abs_mul_condExp_le' μ hs hδ hr hc (V μ m) (V_sm μ m) (V_memLp μ (one_le_r hδ) hr m)
    (V_norm_le μ hs hr hδ m) (m + 1)
  have e : (fun y : ℤ → ℝ => y (((m + 1 : ℕ)) : ℤ)) = fun y => y ((m : ℤ) + 1) := by
    ext; push_cast; rfl
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [V]; rw [abs_mul_self, sq]

include hs hδ hr in
lemma condExp_V_sh (m l : ℕ) :
    μ[fun y => V μ m (sh l y) | F 0] =ᵐ[μ] μ[fun y : ℤ → ℝ => y ((l + m + 1 : ℕ) : ℤ) | F 0] := by
  have hi : Integrable (fun x : ℤ → ℝ => x ((m : ℤ) + 1)) μ := (hr _).integrable (one_le_r hδ)
  have h1 := condExp_sh μ hs l 0 _ hi
  rw [zero_add] at h1
  refine (condExp_congr_ae h1.symm).trans ?_
  have e : (fun x => (fun x : ℤ → ℝ => x ((m : ℤ) + 1)) (sh l x)) =
      fun y : ℤ → ℝ => y ((l + m + 1 : ℕ) : ℤ) := by
    ext x; simp only [sh]; congr 1; push_cast; ring
  rw [e]
  exact condExp_condExp_of_le (F_mono (by positivity)) (F_le _)

include hs hδ hr hc in
lemma cross_le (m l : ℕ) :
    ∫ x, |V μ m x * μ[fun y => V μ m (sh l y) | F 0] x| ∂μ ≤ K μ δ * phiA μ δ (l + m + 1) := by
  have h := abs_mul_condExp_le' μ hs hδ hr hc (V μ m) (V_sm μ m) (V_memLp μ (one_le_r hδ) hr m)
    (V_norm_le μ hs hr hδ m) (l + m + 1)
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae ?_
  filter_upwards [condExp_V_sh μ hs hδ hr m l] with x hx
  rw [hx]

include hs hδ hr hc in
/-- one cross term of the maximal inequality -/
lemma cross_term (m k j : ℕ) (hkj : k + 1 ≤ j) :
    ∫ x, |V μ m (sh (k + 1) x) * (μ[fun y => V μ m (sh (j + 1) y) | F ((k : ℤ) + ((1 : ℕ) : ℤ))]) x| ∂μ ≤
      K μ δ * phiA μ δ (j - k + m + 1) := by
  set l := j - k with hl
  have hVi : Integrable (fun y => V μ m (sh l y)) μ :=
    (memLp_sh μ hs (V_memLp μ (one_le_r hδ) hr m) l).integrable (one_le_r hδ)
  have h1 := condExp_sh μ hs (k + 1) 0 _ hVi
  have e1 : (0 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) + ((1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : (fun x => (fun y => V μ m (sh l y)) (sh (k + 1) x)) = fun y => V μ m (sh (j + 1) y) := by
    ext x; simp only [sh_sh]; congr 2; omega
  rw [e1, e2] at h1
  have h2 : ∫ x, |V μ m (sh (k + 1) x) *
      (μ[fun y => V μ m (sh (j + 1) y) | F ((k : ℤ) + ((1 : ℕ) : ℤ))]) x| ∂μ =
      ∫ x, (fun z => |V μ m z * (μ[fun y => V μ m (sh l y) | F 0]) z|) (sh (k + 1) x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [hx]
  rw [h2, integral_sh μ hs (k + 1) (fun z => |V μ m z * (μ[fun y => V μ m (sh l y) | F 0]) z|)]
  · exact cross_le μ hs hδ hr hc m l
  · exact ((V_measurable μ m).mul (stronglyMeasurable_condExp.measurable.mono (F_le 0) le_rfl)).abs.aestronglyMeasurable

include hs hδ hr hc in
lemma W_max (hsum : Summable (phiA μ δ)) (m n : ℕ) :
    ∫ x, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, V μ m (sh (k + 1) x)) ^ 2) ∂μ ≤
      8 * n * (K μ δ * phiA μ δ (m + 1)) + 24 * n * (K μ δ * ∑' i, phiA μ δ (i + (m + 2))) := by
  have hr2 : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ :=
    fun k => (hr k).mono_exponent (two_le_r hδ)
  set X : ℕ → (ℤ → ℝ) → ℝ := fun k x => V μ m (sh (k + 1) x) with hX
  have hadapt : ∀ k, Measurable[filt 1 k] (X k) := fun k => by
    rw [filt_apply]
    exact (V_sm μ m).measurable.comp (measurable_sh_F' (k + 1) 0 _ (by push_cast; ring))
  have hL2 : ∀ k, MemLp (X k) 2 μ := fun k =>
    memLp_sh μ hs (V_memLp μ one_le_two hr2 m) (k + 1)
  refine (maximal_sq_le μ (filt 1) X hadapt hL2 n).trans ?_
  have hA : ∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ ≤ n * (K μ δ * phiA μ δ (m + 1)) := by
    have : ∀ k, ∫ x, X k x ^ 2 ∂μ = ∫ x, V μ m x ^ 2 ∂μ := fun k =>
      integral_sh μ hs (k + 1) (fun z => V μ m z ^ 2)
        ((V_measurable μ m).pow_const 2).aestronglyMeasurable
    simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (V_sq_le μ hs hδ hr hc m) (Nat.cast_nonneg n)
  have hKn := K_nonneg μ hδ
  have hB : ∀ k ∈ Finset.range n,
      ∫ x, |X k x * (μ[fun ω' => ∑ j ∈ Finset.Ico (k + 1) n, X j ω' | filt 1 k]) x| ∂μ ≤
        K μ δ * ∑' i, phiA μ δ (i + (m + 2)) := by
    intro k _
    have hXi : ∀ j, Integrable (X j) μ := fun j => (hL2 j).integrable one_le_two
    have hsumfn : (fun ω' => ∑ j ∈ Finset.Ico (k + 1) n, X j ω') =
        ∑ j ∈ Finset.Ico (k + 1) n, X j := by
      ext; simp [Finset.sum_apply]
    have hce := condExp_finsetSum (μ := μ) (s := Finset.Ico (k + 1) n) (fun j _ => hXi j)
      (filt 1 k)
    rw [← hsumfn] at hce
    have hint : ∀ j, Integrable (fun x => |X k x * (μ[X j | filt 1 k]) x|) μ := fun j =>
      ((hL2 k).integrable_mul ((hL2 j).condExp one_le_two)).abs
    calc ∫ x, |X k x * (μ[fun ω' => ∑ j ∈ Finset.Ico (k + 1) n, X j ω' | filt 1 k]) x| ∂μ
        ≤ ∫ x, ∑ j ∈ Finset.Ico (k + 1) n, |X k x * (μ[X j | filt 1 k]) x| ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (integrable_finsetSum _ fun j _ => hint j) ?_
          filter_upwards [hce] with x hx
          rw [hx, Finset.sum_apply, Finset.mul_sum]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Ico (k + 1) n, ∫ x, |X k x * (μ[X j | filt 1 k]) x| ∂μ :=
          integral_finsetSum _ fun j _ => hint j
      _ ≤ ∑ j ∈ Finset.Ico (k + 1) n, K μ δ * phiA μ δ (j - k + m + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact cross_term μ hs hδ hr hc m k j (Finset.mem_Ico.1 hj).1
      _ = K μ δ * ∑ i ∈ Finset.range (n - (k + 1)), phiA μ δ (i + (m + 2)) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; omega
      _ ≤ K μ δ * ∑' i, phiA μ δ (i + (m + 2)) := by
          gcongr
          exact ((summable_nat_add_iff (m + 2)).2 hsum).sum_le_tsum _
            (fun i _ => phiA_nonneg μ _)
  have hB' := Finset.sum_le_sum hB
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hB'
  linarith

end

section
variable {μ : Measure (ℤ → ℝ)}

lemma integrable_sup' {f : ℕ → (ℤ → ℝ) → ℝ} (N : ℕ) (hf : ∀ j, Integrable (f j) μ)
    (hm : ∀ j, Measurable (f j)) (hnn : ∀ j x, 0 ≤ f j x) :
    Integrable (fun x => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => f j x)) μ := by
  refine Integrable.mono' (integrable_finsetSum (Finset.range (N + 1)) fun j _ => hf j)
    (Finset.measurable_range_sup'' fun j _ => hm j).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun j => f j x) :=
    (hnn 0 x).trans (Finset.le_sup' (fun j => f j x) (Finset.mem_range.2 (Nat.succ_pos N)))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact Finset.sup'_le _ _ fun j hj =>
    Finset.single_le_sum (f := fun j => f j x) (fun i _ => hnn i x) hj

lemma tail_tendsto [IsFiniteMeasure μ] {f : (ℤ → ℝ) → ℝ} (hf : Integrable f μ) (hm : Measurable f)
    (hnn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n : ℕ => ∫ x, max (f x - n) 0 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) x => max (f x - n) 0) (f := fun _ => (0 : ℝ)) f
    (fun n => ((hm.sub_const _).max measurable_const).aestronglyMeasurable) hf
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (hnn x))
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f x⌉₊] with n hn
      have : f x ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [max_eq_right (by linarith)])
  simpa using this

end

section
variable (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
  (hx : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ)

include hs hx in
lemma Θ_max (m N : ℕ) (c : ℝ) (hc0 : 0 ≤ c) :
    ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => Θ μ m (sh (j + 1) x) ^ 2) ∂μ ≤
      c + (N + 1) * ∫ x, max (Θ μ m x ^ 2 - c) 0 ∂μ := by
  have hΘ2 : Integrable (fun x => Θ μ m x ^ 2) μ := (Θ_memLp μ one_le_two hx m).integrable_sq
  have hmeas : Measurable (fun x => max (Θ μ m x ^ 2 - c) 0) :=
    (((Θ_measurable μ m).pow_const 2).sub_const _).max measurable_const
  have hint : Integrable (fun x => max (Θ μ m x ^ 2 - c) 0) μ :=
    Integrable.mono' hΘ2 hmeas.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (sq_nonneg _))
  have hint' : ∀ i : ℕ, Integrable (fun x => max (Θ μ m (sh (i + 1) x) ^ 2 - c) 0) μ := fun i =>
    (mp_sh μ hs (i + 1)).integrable_comp_of_integrable hint
  calc ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => Θ μ m (sh (j + 1) x) ^ 2) ∂μ
      ≤ ∫ x, (c + ∑ i ∈ Finset.range (N + 1), max (Θ μ m (sh (i + 1) x) ^ 2 - c) 0) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
          ((integrable_const c).add (integrable_finsetSum _ fun i _ => hint' i))
          (Eventually.of_forall fun x => ?_)
        · exact (sq_nonneg _).trans (Finset.le_sup' (fun j => Θ μ m (sh (j + 1) x) ^ 2)
            (Finset.mem_range.2 (Nat.succ_pos N)))
        · refine Finset.sup'_le _ _ fun j hj => ?_
          have := Finset.single_le_sum (f := fun i => max (Θ μ m (sh (i + 1) x) ^ 2 - c) 0)
            (fun i _ => le_max_right _ _) hj
          linarith [le_max_left (Θ μ m (sh (j + 1) x) ^ 2 - c) 0]
    _ = c + (N + 1) * ∫ x, max (Θ μ m x ^ 2 - c) 0 ∂μ := by
        rw [integral_add (integrable_const c) (integrable_finsetSum _ fun i _ => hint' i),
          integral_finsetSum _ fun i _ => hint' i,
          Finset.sum_congr rfl fun i _ => integral_sh μ hs (i + 1)
          (fun z => max (Θ μ m z ^ 2 - c) 0) hmeas.aestronglyMeasurable]
        simp

end

lemma sq3 (a b w : ℝ) : (a - b + w) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - w), sq_nonneg (b + w)]

section
variable (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
  {δ : ℝ} (hδ : 0 < δ) (hr : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) (ENNReal.ofReal (2 + δ)) μ)
  (hc : ∀ k : ℤ, ∫ x, x k ∂μ = 0)

include hs hδ hr hc in
lemma err_bound (hsum : Summable (phiA μ δ)) (m N : ℕ) (c : ℝ) (hc0 : 0 ≤ c) :
    ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2) ∂μ ≤
      3 * ((∫ x, Θ μ m x ^ 2 ∂μ) + (c + (N + 1) * ∫ x, max (Θ μ m x ^ 2 - c) 0 ∂μ) +
        (8 * N * (K μ δ * phiA μ δ (m + 1)) + 24 * N * (K μ δ * ∑' i, phiA μ δ (i + (m + 2))))) := by
  have hx2 : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ :=
    fun k => (hr k).mono_exponent (two_le_r hδ)
  have hΘ := Θ_memLp μ one_le_two hx2 m
  have hV := V_memLp μ one_le_two hx2 m
  set A : (ℤ → ℝ) → ℝ := fun x => Θ μ m (sh 1 x) ^ 2 with hA
  set B : (ℤ → ℝ) → ℝ := fun x => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => Θ μ m (sh (j + 1) x) ^ 2) with hB
  set W : (ℤ → ℝ) → ℝ := fun x => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, V μ m (sh (k + 1) x)) ^ 2) with hW
  have hAi : Integrable A μ := (memLp_sh μ hs hΘ 1).integrable_sq
  have hBi : Integrable B μ :=
    integrable_sup' N (fun j => (memLp_sh μ hs hΘ (j + 1)).integrable_sq)
      (fun j => ((Θ_measurable μ m).comp (measurable_sh _)).pow_const 2) (fun _ _ => sq_nonneg _)
  have hWi : Integrable W μ := by
    refine integrable_sup' N (fun j => ?_) (fun j => ?_) (fun _ _ => sq_nonneg _)
    · have := memLp_finsetSum' (Finset.range j) (fun k _ => memLp_sh μ hs hV (k + 1))
      have e : (fun x => ∑ k ∈ Finset.range j, V μ m (sh (k + 1) x)) =
          ∑ k ∈ Finset.range j, fun x => V μ m (sh (k + 1) x) := by
        ext x; simp [Finset.sum_apply]
      rw [← e] at this
      exact this.integrable_sq
    · exact (Finset.measurable_sum _ fun k _ =>
        (V_measurable μ m).comp (measurable_sh _)).pow_const 2
  have hpt : ∀ᵐ x ∂μ, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2) ≤
      3 * (A x + B x + W x) := by
    filter_upwards [R_decomp μ hs hx2 m] with x hx
    refine Finset.sup'_le _ _ fun j hj => ?_
    rw [hx j]
    refine (sq3 _ _ _).trans ?_
    have h1 : Θ μ m (sh (j + 1) x) ^ 2 ≤ B x :=
      Finset.le_sup' (fun j => Θ μ m (sh (j + 1) x) ^ 2) hj
    have h2 : (∑ k ∈ Finset.range j, V μ m (sh (k + 1) x)) ^ 2 ≤ W x :=
      Finset.le_sup' (fun j => (∑ k ∈ Finset.range j, V μ m (sh (k + 1) x)) ^ 2) hj
    simp only [hA]
    linarith
  have h0 : ∀ᵐ x ∂μ, 0 ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2) :=
    Eventually.of_forall fun x => (sq_nonneg _).trans (Finset.le_sup'
      (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2)
      (Finset.mem_range.2 (Nat.succ_pos N)))
  refine (integral_mono_of_nonneg h0 (((hAi.add hBi).add hWi).const_mul 3) hpt).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (f := fun a => A a + B a) (hAi.add hBi) hWi, integral_add hAi hBi]
  have eA : ∫ x, A x ∂μ = ∫ x, Θ μ m x ^ 2 ∂μ :=
    integral_sh μ hs 1 (fun z => Θ μ m z ^ 2) ((Θ_measurable μ m).pow_const 2).aestronglyMeasurable
  have hBb := Θ_max μ hs hx2 m N c hc0
  have hWb := W_max μ hs hδ hr hc hsum m N
  rw [eA]
  linarith

end

lemma iterate_T (k : ℕ) (x : ℤ → ℝ) :
    (fun (x : ℤ → ℝ) (j : ℤ) => x (j + 1))^[k] x = sh k x := by
  induction k generalizing x with
  | zero => exact (sh_zero x).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    ext j; simp only [sh]; congr 1; push_cast; ring

section
variable (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
  (hs : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
  (hx : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ)

include hs hx in
lemma Dk_orth (m k n : ℕ) (hkn : k < n) : ∫ x, Dk μ m k x * Dk μ m n x ∂μ = 0 := by
  have hk := Dk_memLp μ hs hx m k
  have hn := Dk_memLp μ hs hx m n
  have hkm : StronglyMeasurable[F ((n + 1 : ℕ) : ℤ)] (Dk μ m k) := by
    refine ((Dk_meas μ m k).mono ?_ le_rfl).stronglyMeasurable
    rw [filt_apply]; exact F_mono (by push_cast; omega)
  have hpull := condExp_mul_of_stronglyMeasurable_left hkm (hk.integrable_mul hn)
    (hn.integrable one_le_two)
  have h0 := condExp_D0_sh μ hs hx m (n + 1)
  have h2 : ∫ x, (μ[Dk μ m k * Dk μ m n | F ((n + 1 : ℕ) : ℤ)]) x ∂μ =
      ∫ x, (Dk μ m k * Dk μ m n) x ∂μ := integral_condExp (F_le _)
  rw [← show ∫ x, (Dk μ m k * Dk μ m n) x ∂μ = ∫ x, Dk μ m k x * Dk μ m n x ∂μ from rfl, ← h2]
  rw [integral_congr_ae (hpull.trans (EventuallyEq.rfl.mul h0))]
  simp

include hs hx in
lemma M_sq (m N : ℕ) :
    ∫ x, (∑ k ∈ Finset.range N, Dk μ m k x) ^ 2 ∂μ = N * ∫ x, D0 μ m x ^ 2 ∂μ := by
  have hD : ∀ k, MemLp (Dk μ m k) 2 μ := Dk_memLp μ hs hx m
  have hsq : ∀ k, ∫ x, Dk μ m k x ^ 2 ∂μ = ∫ x, D0 μ m x ^ 2 ∂μ := fun k =>
    integral_sh μ hs (k + 1) (fun z => D0 μ m z ^ 2)
      ((D0_measurable μ m).pow_const 2).aestronglyMeasurable
  induction N with
  | zero => simp
  | succ N ih =>
    have hS : MemLp (fun x => ∑ k ∈ Finset.range N, Dk μ m k x) 2 μ := by
      have := memLp_finsetSum' (Finset.range N) (fun k _ => hD k)
      convert this using 1; ext x; simp [Finset.sum_apply]
    have e : ∀ x, (∑ k ∈ Finset.range (N + 1), Dk μ m k x) ^ 2 =
        (∑ k ∈ Finset.range N, Dk μ m k x) ^ 2 +
          2 * ((∑ k ∈ Finset.range N, Dk μ m k x) * Dk μ m N x) + Dk μ m N x ^ 2 := by
      intro x; rw [Finset.sum_range_succ]; ring
    simp_rw [e]
    have i1 := hS.integrable_sq
    have i2 : Integrable (fun x => (∑ k ∈ Finset.range N, Dk μ m k x) * Dk μ m N x) μ :=
      hS.integrable_mul (hD N)
    have i3 := (hD N).integrable_sq
    rw [integral_add (f := fun x => (∑ k ∈ Finset.range N, Dk μ m k x) ^ 2 +
          2 * ((∑ k ∈ Finset.range N, Dk μ m k x) * Dk μ m N x)) (i1.add (i2.const_mul 2)) i3,
      integral_add (f := fun x => (∑ k ∈ Finset.range N, Dk μ m k x) ^ 2)
        (g := fun x => 2 * ((∑ k ∈ Finset.range N, Dk μ m k x) * Dk μ m N x)) i1 (i2.const_mul 2),
      integral_const_mul, ih, hsq]
    have hcross : ∫ x, (∑ k ∈ Finset.range N, Dk μ m k x) * Dk μ m N x ∂μ = 0 := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum (f := fun k x => Dk μ m k x * Dk μ m N x) _
        fun k _ => (hD k).integrable_mul (hD N)]
      exact Finset.sum_eq_zero fun k hk => Dk_orth μ hs hx m k N (Finset.mem_range.1 hk)
    rw [hcross]; push_cast; ring

include hs hx in
lemma birkhoff_D (hT : Ergodic (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ) (m : ℕ) :
    TendstoInMeasure μ
      (fun (n : ℕ) x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Dk μ m k x ^ 2) atTop
      (fun _ => ∫ x, D0 μ m x ^ 2 ∂μ) := by
  set f : (ℤ → ℝ) → ℝ := fun x => D0 μ m (sh 1 x) ^ 2 with hf
  have hfm : Measurable f := ((D0_measurable μ m).comp (measurable_sh 1)).pow_const 2
  have hfi : Integrable f μ := (memLp_sh μ hs (D0_memLp μ hs one_le_two hx m) 1).integrable_sq
  have hB := OAI.EntropyRateDimension.ErgodicAux.ae_tendsto_average hT hfm hfi
  have hint : ∫ x, f x ∂μ = ∫ x, D0 μ m x ^ 2 ∂μ :=
    integral_sh μ hs 1 (fun z => D0 μ m z ^ 2)
      ((D0_measurable μ m).pow_const 2).aestronglyMeasurable
  rw [hint] at hB
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      ((D0_measurable μ m).comp (measurable_sh _)).pow_const 2)).aestronglyMeasurable
  · filter_upwards [hB] with x hx
    refine hx.congr fun n => ?_
    rw [birkhoffSum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf, Dk, iterate_T, sh_sh, add_comm 1 k]

end

lemma phiA_summable (μ : Measure (ℤ → ℝ)) (δ : ℝ)
    (hmix : (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) m) ^
        (δ / (1 + δ))) < ∞) : Summable (phiA μ δ) := by
  have := ENNReal.summable_toReal hmix.ne
  convert this using 1
  ext L; simp only [phiA, ENNReal.toReal_rpow]

lemma phi_tendsto (μ : Measure (ℤ → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hmix : (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) m) ^
        (δ / (1 + δ))) < ∞) :
    Tendsto (fun m => stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) m)
      atTop (𝓝 0) := by
  have ha : 0 < δ / (1 + δ) := by positivity
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hmix.ne
  have h2 : Tendsto (fun y : ℝ≥0∞ => y ^ (δ / (1 + δ))⁻¹) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (δ / (1 + δ))⁻¹)).tendsto (0 : ℝ≥0∞)
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 ha)] at this
  exact (h2.comp h1).congr fun m => ENNReal.rpow_rpow_inv ha.ne' _

lemma one_le_p {δ : ℝ} (hδ : 0 < δ) : (1 : ℝ) ≤ (2 + δ) / (1 + δ) := by
  rw [le_div_iff₀ (by linarith)]; linarith

lemma sq_add_le (a b t : ℝ) (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  have h := sq_nonneg (t * a - b)
  have e : (1 + 1 / t) * b ^ 2 = b ^ 2 + b ^ 2 / t := by ring
  rw [e]
  have h2 : 2 * a * b ≤ t * a ^ 2 + b ^ 2 / t := by
    rw [← sub_nonneg]
    have : t * a ^ 2 + b ^ 2 / t - 2 * a * b = (t * a - b) ^ 2 / t := by field_simp; ring
    rw [this]; positivity
  nlinarith

lemma final_arith {σ2 s ε ε' : ℝ} (hσ : 0 ≤ σ2) (hε : 0 < ε) (hε'1 : ε' ≤ 1)
    (hε'2 : ε' ≤ ε / 3) (hε'3 : ε' ≤ ε / (3 * (2 * σ2 + 2)) * ε / 3)
    (H : ∀ t : ℝ, 0 < t → σ2 ≤ (1 + t) * s + (1 + 1 / t) * ε' ∧ s ≤ (1 + t) * σ2 + (1 + 1 / t) * ε') :
    |s - σ2| ≤ ε := by
  set t := ε / (3 * (2 * σ2 + 2)) with htdef
  have ht : 0 < t := by positivity
  have h1 := (H 1 one_pos).2
  norm_num at h1
  have h2 := H t ht
  have q1 : t * (2 * σ2 + 2) = ε / 3 := by rw [htdef]; field_simp
  have q2 : ε' / t ≤ ε / 3 := by
    rw [div_le_iff₀ ht]; linarith
  have e : (1 + 1 / t) * ε' = ε' + ε' / t := by ring
  rw [e] at h2
  have q3 : t * σ2 ≤ t * (2 * σ2 + 2) := mul_le_mul_of_nonneg_left (by linarith) ht.le
  have q4 : t * s ≤ t * (2 * σ2 + 2) := mul_le_mul_of_nonneg_left (by linarith) ht.le
  rw [abs_sub_le_iff]
  constructor <;> nlinarith [h2.1, h2.2]

end EthierKurtz.SMI.ApproxAux

open EthierKurtz EthierKurtz.SMI EthierKurtz.SMI.ApproxAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)))
      (D : ℕ → (ℤ → ℝ) → ℝ) (s : ℝ),
      (∀ k, Measurable[ℱ k] (D k)) ∧ (∀ k, MemLp (D k) 2 μ) ∧
      (∀ k, IdentDistrib (D k) (D 0) μ μ) ∧
      (∀ k, μ[D (k + 1) | ℱ k] =ᵐ[μ] 0) ∧ (∫ x, D 0 x ∂μ = 0) ∧ 0 ≤ s ∧
      TendstoInMeasure μ
        (fun (n : ℕ) x => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D k x ^ 2) atTop (fun _ => s) ∧
      |s - canonVar μ| ≤ ε ∧
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
        ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x)) ^ 2) ∂μ ≤ ε * N := by
  have hcov := (canon_cov μ δ h).2
  obtain ⟨hs, hc, hδ, hr, hmix⟩ := h
  have hx2 : ∀ k : ℤ, MemLp (fun x : ℤ → ℝ => x k) 2 μ :=
    fun k => (hr k).mono_exponent (two_le_r hδ)
  have hsum := phiA_summable μ δ hmix
  have hT := shift_ergodic_of_mixing μ hs _ (one_le_p hδ) (phi_tendsto μ hδ hmix)
  set σ2 := canonVar μ with hσ2
  have hσ : 0 ≤ σ2 := ge_of_tendsto' hcov fun N =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (integral_nonneg fun x => sq_nonneg _)
  set t := ε / (3 * (2 * σ2 + 2)) with htdef
  have ht : 0 < t := by positivity
  set ε' := min (min 1 (ε / 3)) (t * ε / 3) with hε'def
  have hε'pos : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε'2 : ε' ≤ ε / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hε'3 : ε' ≤ t * ε / 3 := min_le_right _ _
  -- choice of `m`
  have hlim : Tendsto (fun m : ℕ => 24 * K μ δ * phiA μ δ (m + 1) +
      72 * K μ δ * ∑' i, phiA μ δ (i + (m + 2))) atTop (𝓝 0) := by
    have h1 := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_sum_nat_add (phiA μ δ)).comp (tendsto_add_atTop_nat 2)
    have := (h1.const_mul (24 * K μ δ)).add (h2.const_mul (72 * K μ δ))
    simpa using this
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε' / 4))).exists
  -- choice of the truncation level `c`
  have hΘ2 : Integrable (fun x => Θ μ m x ^ 2) μ := (Θ_memLp μ one_le_two hx2 m).integrable_sq
  have htail := tail_tendsto hΘ2 ((Θ_measurable μ m).pow_const 2) (fun x => sq_nonneg _)
  obtain ⟨c, hcc⟩ := (htail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε' / 24))).exists
  -- choice of `N₀`
  set N₀ := ⌈6 * ((∫ x, Θ μ m x ^ 2 ∂μ) + c) / ε'⌉₊ + 1 with hN₀
  have herr : ∀ N, N₀ ≤ N →
      ∫ x, (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2) ∂μ ≤ ε' * N := by
    intro N hN
    have hb := err_bound μ hs hδ hr hc hsum m N c (Nat.cast_nonneg c)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_left 1 _).trans hN
    have hNc : 6 * ((∫ x, Θ μ m x ^ 2 ∂μ) + c) / ε' ≤ N := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (Nat.le_succ _).trans hN
    rw [div_le_iff₀ hε'pos] at hNc
    have hN0 : (0 : ℝ) ≤ N := by linarith
    have a1 := mul_le_mul_of_nonneg_left hm.le hN0
    have a2 := mul_le_mul_of_nonneg_left hcc.le (by linarith : (0 : ℝ) ≤ N + 1)
    nlinarith
  -- the variance comparison
  set s := ∫ x, D0 μ m x ^ 2 ∂μ with hsdef
  have hD := Dk_memLp μ hs hx2 m
  have hRmem : ∀ j, MemLp (fun x => ∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) 2 μ := by
    intro j
    have := memLp_finsetSum' (Finset.range j) (fun k _ => (hx2 ((k : ℤ) + 1)).sub (hD k))
    convert this using 1; ext x; simp [Finset.sum_apply]
  have hMmem : ∀ j, MemLp (fun x => ∑ k ∈ Finset.range j, Dk μ m k x) 2 μ := by
    intro j
    have := memLp_finsetSum' (Finset.range j) (fun k _ => hD k)
    convert this using 1; ext x; simp [Finset.sum_apply]
  have hSmem : ∀ j, MemLp (fun x => ∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) 2 μ := by
    intro j
    have := memLp_finsetSum' (Finset.range j) (fun k _ => hx2 ((k : ℤ) + 1))
    convert this using 1; ext x; simp [Finset.sum_apply]
  have hRN : ∀ N, N₀ ≤ N →
      ∫ x, (∑ k ∈ Finset.range N, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2 ∂μ ≤ ε' * N := by
    intro N hN
    refine le_trans ?_ (herr N hN)
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (integrable_sup' N (fun j => (hRmem j).integrable_sq) (fun j => ?_) (fun _ _ => sq_nonneg _))
      (Eventually.of_forall fun x => ?_)
    · exact (Finset.measurable_sum (f := fun k x => x ((k : ℤ) + 1) - Dk μ m k x) _
        fun k _ => ((measurable_pi_apply _).sub ((D0_measurable μ m).comp (measurable_sh (k + 1))) :)).pow_const 2
    · exact Finset.le_sup' (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2)
        (Finset.mem_range.2 (Nat.lt_succ_self N))
  have hcomp : ∀ τ : ℝ, 0 < τ → ∀ N, N₀ ≤ N →
      (∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ ≤
        (1 + τ) * (N * s) + (1 + 1 / τ) * (ε' * N)) ∧
      (N * s ≤ (1 + τ) * ∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ +
        (1 + 1 / τ) * (ε' * N)) := by
    intro τ hτ N hN
    have hM := M_sq μ hs hx2 m N
    have hR := hRN N hN
    have iS := (hSmem N).integrable_sq
    have iM := (hMmem N).integrable_sq
    have iR := (hRmem N).integrable_sq
    have hc1 : 0 ≤ 1 + τ := by linarith
    have hc2 : 0 ≤ 1 + 1 / τ := by positivity
    constructor
    · have := integral_mono_of_nonneg
        (f := fun x => (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2)
        (g := fun x => (1 + τ) * (∑ k ∈ Finset.range N, Dk μ m k x) ^ 2 +
          (1 + 1 / τ) * (∑ k ∈ Finset.range N, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2)
        (Eventually.of_forall fun x => sq_nonneg _)
        ((iM.const_mul (1 + τ)).add (iR.const_mul (1 + 1 / τ)))
        (Eventually.of_forall fun x => by
          have e : ∑ k ∈ Finset.range N, x ((k : ℤ) + 1) = ∑ k ∈ Finset.range N, Dk μ m k x +
              ∑ k ∈ Finset.range N, (x ((k : ℤ) + 1) - Dk μ m k x) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
          beta_reduce; rw [e]; exact sq_add_le _ _ τ hτ)
      rw [integral_add (iM.const_mul (1 + τ)) (iR.const_mul (1 + 1 / τ)), integral_const_mul,
        integral_const_mul, hM] at this
      nlinarith
    · have := integral_mono_of_nonneg
        (f := fun x => (∑ k ∈ Finset.range N, Dk μ m k x) ^ 2)
        (g := fun x => (1 + τ) * (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 +
          (1 + 1 / τ) * (∑ k ∈ Finset.range N, (x ((k : ℤ) + 1) - Dk μ m k x)) ^ 2)
        (Eventually.of_forall fun x => sq_nonneg _)
        ((iS.const_mul (1 + τ)).add (iR.const_mul (1 + 1 / τ)))
        (Eventually.of_forall fun x => by
          have e : ∑ k ∈ Finset.range N, Dk μ m k x = ∑ k ∈ Finset.range N, x ((k : ℤ) + 1) +
              -∑ k ∈ Finset.range N, (x ((k : ℤ) + 1) - Dk μ m k x) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
          beta_reduce; rw [e]
          have := sq_add_le (∑ k ∈ Finset.range N, x ((k : ℤ) + 1))
            (-∑ k ∈ Finset.range N, (x ((k : ℤ) + 1) - Dk μ m k x)) τ hτ
          rwa [neg_sq] at this)
      rw [integral_add (iS.const_mul (1 + τ)) (iR.const_mul (1 + 1 / τ)), integral_const_mul,
        integral_const_mul, hM] at this
      nlinarith
  have H : ∀ τ : ℝ, 0 < τ → σ2 ≤ (1 + τ) * s + (1 + 1 / τ) * ε' ∧
      s ≤ (1 + τ) * σ2 + (1 + 1 / τ) * ε' := by
    intro τ hτ
    constructor
    · refine le_of_tendsto hcov (eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
      rw [inv_mul_le_iff₀ hNpos]
      have := (hcomp τ hτ N hN).1
      nlinarith
    · refine ge_of_tendsto ((hcov.const_mul (1 + τ)).add_const ((1 + 1 / τ) * ε'))
        (eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
      have := (hcomp τ hτ N hN).2
      set I := ∫ x, (∑ k ∈ Finset.range N, x ((k : ℤ) + 1)) ^ 2 ∂μ
      have eI : I = N * ((N : ℝ)⁻¹ * I) := by
        rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [eI] at this
      have : (N : ℝ) * s ≤ N * ((1 + τ) * ((N : ℝ)⁻¹ * I) + (1 + 1 / τ) * ε') := by nlinarith
      exact le_of_mul_le_mul_left this hNpos
  refine ⟨filt 2, Dk μ m, s, Dk_meas μ m, hD, Dk_ident μ hs m, Dk_mart μ hs hx2 m,
    integral_Dk0 μ hs hx2 m, integral_nonneg fun x => sq_nonneg _, birkhoff_D μ hs hx2 hT m,
    final_arith hσ hε hε'1 hε'2 hε'3 H, N₀, fun N hN => ?_⟩
  refine (herr N hN).trans ?_
  have hε'ε : ε' ≤ ε := by linarith
  exact mul_le_mul_of_nonneg_right hε'ε (Nat.cast_nonneg N)
