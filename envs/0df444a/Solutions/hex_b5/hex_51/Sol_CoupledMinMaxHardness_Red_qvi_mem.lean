-- Prove2me | solution 1 for CoupledMinMaxHardness.Red.qvi_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:21:47.384997+00:00
-- url     : https://prove2.me/submissions/0b7a6ebc-b63c-49c6-9a5b-9c4257175b32

import Mathlib
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
import Definitions.hex_94.hex_d2.Def_NadlerCLS_Circ
import Definitions.hex_fc.hex_38.Def_CoupledMinMaxHardness_RedCodec2
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_c3.hex_0e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeListMap
import Definitions.hex_65.hex_f9.Def_NadlerCLS_l1
import Theorems.hex_be.hex_bc.Thm_NadlerCLS_circ_eval_polyTime
import Theorems.hex_3a.hex_71.Thm_CorrelatedAuctionComplexity_Main_box_fixpoint_eol
import Theorems.hex_db.hex_e8.Thm_ContiguousCake597_Approximate_eol_total
set_option autoImplicit false
open scoped Matrix
namespace CoupledMinMaxHardness.Red.QMEM
theorem abs_le_nrm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ nrm v := by
  unfold nrm
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
theorem nrm_le_sum_abs {d : ℕ} (v : Fin d → ℝ) : nrm v ≤ ∑ i, |v i| := by
  unfold nrm
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
    (fun i _ => abs_nonneg _)
  simpa [sq_abs] using h
theorem mem_cube {d : ℕ} {z : Fin d → ℝ} : z ∈ cube d ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  unfold cube
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
theorem zero_mem_cube (d : ℕ) : (0 : Fin d → ℝ) ∈ cube d :=
  mem_cube.2 fun _ => ⟨le_rfl, zero_le_one⟩
theorem single_mem_cube {d : ℕ} (j : Fin d) : (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ cube d := by
  refine mem_cube.2 fun i => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]
theorem nrm_le_of_abs_le {d : ℕ} (v : Fin d → ℝ) (δ : ℝ) (h : ∀ i, |v i| ≤ δ) :
    nrm v ≤ d * δ := by
  refine (nrm_le_sum_abs v).trans ?_
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ => h i
    _ = d * δ := by simp
theorem nrm_cube_le {d : ℕ} {z : Fin d → ℝ} (hz : z ∈ cube d) : nrm z ≤ d := by
  have := nrm_le_of_abs_le z 1 (fun i => by
    have := (mem_cube.1 hz) i; rw [abs_le]; constructor <;> linarith)
  simpa using this
variable {d n : ℕ} (P : QVIFun d n)
theorem A_entry_eq (z : Fin d → ℝ) (k : Fin n) (j : Fin d) :
    P.A z k j = (P.A z *ᵥ (Pi.single j (1 : ℝ))) k := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
theorem A_entry_lip {L : ℝ} (hA : P.ALipschitz L) {z z' : Fin d → ℝ} (hz : z ∈ cube d)
    (hz' : z' ∈ cube d) (k : Fin n) (j : Fin d) :
    |P.A z k j - P.A z' k j| ≤ L * nrm (z - z') := by
  rw [A_entry_eq P z, A_entry_eq P z']
  have := abs_le_nrm (P.A z *ᵥ Pi.single j 1 - P.A z' *ᵥ Pi.single j 1) k
  exact this.trans (hA _ (single_mem_cube j) z hz z' hz')
theorem b_entry_lip {L : ℝ} (hb : P.bLipschitz L) {z z' : Fin d → ℝ} (hz : z ∈ cube d)
    (hz' : z' ∈ cube d) (k : Fin n) :
    |P.b z k - P.b z' k| ≤ L * nrm (z - z') :=
  (abs_le_nrm (P.b z - P.b z') k).trans (hb z hz z' hz')
theorem F_entry_lip {G : ℝ} (hF : P.OpLipschitz G) (z z' : Fin d → ℝ) (i : Fin d) :
    |P.F z i - P.F z' i| ≤ G * nrm (z - z') :=
  (abs_le_nrm (P.F z - P.F z') i).trans (hF z z')
noncomputable def phi (ν' : ℝ) (z : Fin d → ℝ) (k : Fin n) : ℝ :=
  max 0 ((P.A z *ᵥ z) k - P.b z k - ν')
noncomputable def Gv (μ ν' : ℝ) (z : Fin d → ℝ) (i : Fin d) : ℝ :=
  P.F z i + μ * ∑ k, phi P ν' z k * P.A z k i
noncomputable def Tmap (μ ν' : ℝ) (z : Fin d → ℝ) (i : Fin d) : ℝ :=
  max 0 (min 1 (z i - Gv P μ ν' z i))
theorem Tmap_mem (μ ν' : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    0 ≤ Tmap P μ ν' z i ∧ Tmap P μ ν' z i ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
structure Hyp (G L ε ν M0 BF BA R θ ν' μ Bφ BG Lf : ℝ) : Prop where
  hG : 0 ≤ G
  hL : 0 ≤ L
  hε : 0 < ε
  hν : 0 < ν
  hM0 : 0 ≤ M0
  hBF : BF = M0 + G * d
  hBA : BA = M0 + L * d
  hR : R = d * BF + 1
  hθ0 : 0 < θ
  hθ1 : θ ≤ ν / 2
  hθ2 : θ ≤ ε * ν / (4 * R)
  hν' : ν' = ν - θ
  hμ : μ = 2 * R / (ν * θ)
  hBφ : Bφ = d * BA + BA
  hBG : BG = BF + μ * n * Bφ * BA
  hLf : Lf = 1 + G * d + μ * n * (Bφ * L * d + BA * (2 * L * d + d * BA))
section bounds
variable {P}
variable {G L M0 : ℝ} (hP : P.Promise G L) (hG : 0 ≤ G) (hL : 0 ≤ L)
  (hF0 : ∀ i, |P.F 0 i| ≤ M0) (hA0 : ∀ k j, |P.A 0 k j| ≤ M0) (hb0 : ∀ k, |P.b 0 k| ≤ M0)
include hP hG hF0
theorem F_bound {z : Fin d → ℝ} (hz : z ∈ cube d) (i : Fin d) : |P.F z i| ≤ M0 + G * d := by
  have h1 := F_entry_lip P hP.1 z 0 i
  have h2 : nrm (z - 0) ≤ d := by simpa using nrm_cube_le hz
  have h3 := hF0 i
  have := abs_sub_abs_le_abs_sub (P.F z i) (P.F 0 i)
  nlinarith [mul_le_mul_of_nonneg_left h2 hG]
omit hG hF0
include hL hA0
theorem A_bound {z : Fin d → ℝ} (hz : z ∈ cube d) (k : Fin n) (j : Fin d) :
    |P.A z k j| ≤ M0 + L * d := by
  have h1 := A_entry_lip P hP.2.1 hz (zero_mem_cube d) k j
  have h2 : nrm (z - 0) ≤ d := by simpa using nrm_cube_le hz
  have h3 := hA0 k j
  have := abs_sub_abs_le_abs_sub (P.A z k j) (P.A 0 k j)
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]
omit hA0
include hb0
theorem b_bound {z : Fin d → ℝ} (hz : z ∈ cube d) (k : Fin n) :
    |P.b z k| ≤ M0 + L * d := by
  have h1 := b_entry_lip P hP.2.2.1 hz (zero_mem_cube d) k
  have h2 : nrm (z - 0) ≤ d := by simpa using nrm_cube_le hz
  have h3 := hb0 k
  have := abs_sub_abs_le_abs_sub (P.b z k) (P.b 0 k)
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]
end bounds
theorem max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0
theorem clamp_lip (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  refine (max0_lip _ _).trans ?_
  rw [min_comm 1 a, min_comm 1 b]
  refine (abs_min_sub_min_le_max a 1 b 1).trans ?_
  simp
section main
variable {P}
variable {G L ε ν M0 BF BA R θ ν' μ Bφ BG Lf : ℝ}
  (H : Hyp (d := d) (n := n) G L ε ν M0 BF BA R θ ν' μ Bφ BG Lf)
  (hP : P.Promise G L)
  (hF0 : ∀ i, |P.F 0 i| ≤ M0) (hA0 : ∀ k j, |P.A 0 k j| ≤ M0) (hb0 : ∀ k, |P.b 0 k| ≤ M0)
include H
theorem Hyp.BF_nn : 0 ≤ BF := by
  rw [H.hBF]; have := H.hM0; have := H.hG; positivity
theorem Hyp.BA_nn : 0 ≤ BA := by
  rw [H.hBA]; have := H.hM0; have := H.hL; positivity
theorem Hyp.R_pos : 1 ≤ R := by
  rw [H.hR]; have := H.BF_nn; have : (0:ℝ) ≤ d := by positivity
  nlinarith
theorem Hyp.ν'_pos : ν / 2 ≤ ν' := by rw [H.hν']; linarith [H.hθ1]
theorem Hyp.μ_pos : 0 < μ := by
  rw [H.hμ]; have := H.R_pos; have := H.hν; have := H.hθ0; positivity
theorem Hyp.Bφ_nn : 0 ≤ Bφ := by
  rw [H.hBφ]; have := H.BA_nn; positivity
theorem Hyp.Lf_nn : 0 ≤ Lf := by
  rw [H.hLf]
  have := H.μ_pos; have := H.Bφ_nn; have := H.BA_nn; have := H.hL; have := H.hG
  positivity
theorem Hyp.BG_nn : 0 ≤ BG := by
  rw [H.hBG]
  have := H.μ_pos; have := H.Bφ_nn; have := H.BA_nn; have := H.BF_nn
  positivity
include hP hF0 hA0 hb0
theorem mulVec_bound {z : Fin d → ℝ} (hz : z ∈ cube d) (k : Fin n) :
    |(P.A z *ᵥ z) k| ≤ d * BA := by
  have hz' := mem_cube.1 hz
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |P.A z k j * z j| ≤ ∑ _j : Fin d, BA := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h1 := A_bound hP H.hL hA0 hz k j
        rw [← H.hBA] at h1
        have h2 : |z j| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hz' j]
        have := abs_nonneg (P.A z k j)
        nlinarith [abs_nonneg (z j)]
    _ = d * BA := by simp
theorem phi_bound {z : Fin d → ℝ} (hz : z ∈ cube d) (k : Fin n) :
    0 ≤ phi P ν' z k ∧ phi P ν' z k ≤ Bφ := by
  refine ⟨le_max_left _ _, max_le H.Bφ_nn ?_⟩
  have h1 := mulVec_bound H hP hF0 hA0 hb0 hz k
  have h2 := b_bound hP H.hL hb0 hz k
  rw [← H.hBA] at h2
  have h3 := H.ν'_pos; have := H.hν
  rw [H.hBφ]
  have := (abs_le.1 h1).2; have := (abs_le.1 h2).1
  linarith
theorem Gv_bound {z : Fin d → ℝ} (hz : z ∈ cube d) (i : Fin d) : |Gv P μ ν' z i| ≤ BG := by
  unfold Gv
  have hF := F_bound hP H.hG hF0 hz i
  rw [← H.hBF] at hF
  have hμ := H.μ_pos
  have hs : |∑ k, phi P ν' z k * P.A z k i| ≤ n * (Bφ * BA) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |phi P ν' z k * P.A z k i| ≤ ∑ _k : Fin n, Bφ * BA := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h1 := phi_bound H hP hF0 hA0 hb0 hz k
          have h2 := A_bound hP H.hL hA0 hz k i
          rw [← H.hBA] at h2
          rw [abs_of_nonneg h1.1]
          exact mul_le_mul h1.2 h2 (abs_nonneg _) H.Bφ_nn
      _ = n * (Bφ * BA) := by simp
  calc |P.F z i + μ * ∑ k, phi P ν' z k * P.A z k i|
      ≤ |P.F z i| + μ * |∑ k, phi P ν' z k * P.A z k i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hμ]
    _ ≤ BF + μ * (n * (Bφ * BA)) := by gcongr
    _ = BG := by rw [H.hBG]; ring
theorem phi_lip {z z' : Fin d → ℝ} (hz : z ∈ cube d) (hz' : z' ∈ cube d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzz : ∀ i, |z i - z' i| ≤ δ) (k : Fin n) :
    |phi P ν' z k - phi P ν' z' k| ≤ (2 * L * d + d * BA) * δ := by
  unfold phi
  refine (max0_lip _ _).trans ?_
  have hn : nrm (z - z') ≤ d * δ := nrm_le_of_abs_le _ δ (fun i => by simpa using hzz i)
  have e : (P.A z *ᵥ z) k - P.b z k - ν' - ((P.A z' *ᵥ z') k - P.b z' k - ν') =
      (P.A z *ᵥ z - P.A z' *ᵥ z) k + (P.A z' *ᵥ (z - z')) k - (P.b z k - P.b z' k) := by
    simp [Matrix.mulVec_sub]; ring
  rw [e]
  have h1 : |(P.A z *ᵥ z - P.A z' *ᵥ z) k| ≤ L * (d * δ) :=
    (abs_le_nrm _ k).trans ((hP.2.1 z hz z hz z' hz').trans (mul_le_mul_of_nonneg_left hn H.hL))
  have h2 : |(P.A z' *ᵥ (z - z')) k| ≤ d * BA * δ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |P.A z' k j * (z - z') j| ≤ ∑ _j : Fin d, BA * δ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have h1 := A_bound hP H.hL hA0 hz' k j
          rw [← H.hBA] at h1
          exact mul_le_mul h1 (by simpa using hzz j) (abs_nonneg _) H.BA_nn
      _ = d * BA * δ := by simp; ring
  have h3 : |P.b z k - P.b z' k| ≤ L * (d * δ) :=
    (b_entry_lip P hP.2.2.1 hz hz' k).trans (mul_le_mul_of_nonneg_left hn H.hL)
  calc _ ≤ |(P.A z *ᵥ z - P.A z' *ᵥ z) k| + |(P.A z' *ᵥ (z - z')) k| +
        |P.b z k - P.b z' k| := by
        refine (abs_sub _ _).trans ?_
        gcongr; exact abs_add_le _ _
    _ ≤ L * (d * δ) + d * BA * δ + L * (d * δ) := by gcongr
    _ = (2 * L * d + d * BA) * δ := by ring
theorem T_lip {z z' : Fin d → ℝ} (hz : z ∈ cube d) (hz' : z' ∈ cube d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzz : ∀ i, |z i - z' i| ≤ δ) (i : Fin d) :
    |Tmap P μ ν' z i - Tmap P μ ν' z' i| ≤ Lf * δ := by
  unfold Tmap
  refine (clamp_lip _ _).trans ?_
  have hn : nrm (z - z') ≤ d * δ := nrm_le_of_abs_le _ δ (fun i => by simpa using hzz i)
  have hμ := H.μ_pos
  have hF : |P.F z i - P.F z' i| ≤ G * (d * δ) :=
    (F_entry_lip P hP.1 z z' i).trans (mul_le_mul_of_nonneg_left hn H.hG)
  have hterm : ∀ k, |phi P ν' z k * P.A z k i - phi P ν' z' k * P.A z' k i| ≤
      (Bφ * L * d + BA * (2 * L * d + d * BA)) * δ := by
    intro k
    have e : phi P ν' z k * P.A z k i - phi P ν' z' k * P.A z' k i =
        phi P ν' z k * (P.A z k i - P.A z' k i) + P.A z' k i * (phi P ν' z k - phi P ν' z' k) := by
      ring
    rw [e]
    have hφ := phi_bound H hP hF0 hA0 hb0 hz k
    have hAl : |P.A z k i - P.A z' k i| ≤ L * (d * δ) :=
      (A_entry_lip P hP.2.1 hz hz' k i).trans (mul_le_mul_of_nonneg_left hn H.hL)
    have hA' := A_bound hP H.hL hA0 hz' k i
    rw [← H.hBA] at hA'
    have hφl := phi_lip H hP hF0 hA0 hb0 hz hz' hδ hzz k
    calc _ ≤ |phi P ν' z k * (P.A z k i - P.A z' k i)| +
          |P.A z' k i * (phi P ν' z k - phi P ν' z' k)| := abs_add_le _ _
      _ ≤ Bφ * (L * (d * δ)) + BA * ((2 * L * d + d * BA) * δ) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hφ.1]
          gcongr
          · exact H.Bφ_nn
          · exact hφ.2
          · exact H.BA_nn
      _ = _ := by ring
  have hsum : |∑ k, phi P ν' z k * P.A z k i - ∑ k, phi P ν' z' k * P.A z' k i| ≤
      n * ((Bφ * L * d + BA * (2 * L * d + d * BA)) * δ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : Fin n, (Bφ * L * d + BA * (2 * L * d + d * BA)) * δ :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = _ := by simp
  have e : z i - Gv P μ ν' z i - (z' i - Gv P μ ν' z' i) =
      (z i - z' i) - (P.F z i - P.F z' i) -
        μ * (∑ k, phi P ν' z k * P.A z k i - ∑ k, phi P ν' z' k * P.A z' k i) := by
    unfold Gv; ring
  rw [e]
  calc _ ≤ |z i - z' i| + |P.F z i - P.F z' i| +
        |μ * (∑ k, phi P ν' z k * P.A z k i - ∑ k, phi P ν' z' k * P.A z' k i)| := by
        refine (abs_sub _ _).trans ?_
        gcongr; exact abs_sub _ _
    _ ≤ δ + G * (d * δ) + μ * (n * ((Bφ * L * d + BA * (2 * L * d + d * BA)) * δ)) := by
        rw [abs_mul, abs_of_pos hμ]
        gcongr
        exact hzz i
    _ = Lf * δ := by rw [H.hLf]; ring
theorem coord_ineq {z : Fin d → ℝ} (hz : z ∈ cube d) {τ : ℝ}
    (hτ : ∀ i, |Tmap P μ ν' z i - z i| ≤ τ) {y : Fin d → ℝ} (hy : y ∈ cube d) (i : Fin d) :
    -(τ * (1 + BG)) ≤ Gv P μ ν' z i * (y i - z i) := by
  set g := Gv P μ ν' z i with hg
  set w := Tmap P μ ν' z i with hw
  have hyi := (mem_cube.1 hy) i
  have hzi := (mem_cube.1 hz) i
  have hwi := Tmap_mem P μ ν' z i
  rw [← hw] at hwi
  have key : (z i - g - w) * (y i - w) ≤ 0 := by
    have hw' : w = max 0 (min 1 (z i - g)) := rfl
    rcases le_total (z i - g) 0 with h | h
    · have : w = 0 := by rw [hw', min_eq_right (by linarith)]; exact max_eq_left h
      rw [this]; nlinarith
    · rcases le_total (z i - g) 1 with h' | h'
      · have : w = z i - g := by rw [hw', min_eq_right h']; exact max_eq_right h
        rw [this]; simp
      · have : w = 1 := by rw [hw', min_eq_left h']; exact max_eq_right zero_le_one
        rw [this]; nlinarith
  have hzw : |z i - w| ≤ τ := by rw [abs_sub_comm]; exact hτ i
  have hgb : |g| ≤ BG := Gv_bound H hP hF0 hA0 hb0 hz i
  have h1 : -τ ≤ (z i - w) * (y i - w) := by
    have : |(z i - w) * (y i - w)| ≤ τ * 1 := by
      rw [abs_mul]
      exact mul_le_mul hzw (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
        ((abs_nonneg _).trans hzw)
    have := neg_abs_le ((z i - w) * (y i - w)); linarith
  have h2 : -(BG * τ) ≤ g * (w - z i) := by
    have : |g * (w - z i)| ≤ BG * τ := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul hgb hzw (abs_nonneg _)
        ((abs_nonneg _).trans hgb)
    have := neg_abs_le (g * (w - z i)); linarith
  have e : g * (y i - z i) = g * (y i - w) + g * (w - z i) := by ring
  nlinarith
theorem proj_ineq {z : Fin d → ℝ} (hz : z ∈ cube d) {τ : ℝ}
    (hτ : ∀ i, |Tmap P μ ν' z i - z i| ≤ τ) {y : Fin d → ℝ} (hy : y ∈ cube d) :
    -(τ * (d * (1 + BG))) ≤ ∑ i, Gv P μ ν' z i * (y i - z i) := by
  have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    coord_ineq H hP hF0 hA0 hb0 hz hτ hy i
  simp at this
  linarith
omit H hP hF0 hA0 hb0 in
theorem sum_Gv_eq (z y : Fin d → ℝ) :
    ∑ i, Gv P μ ν' z i * (y i - z i) =
      dot (P.F z) (y - z) + μ * ∑ k, phi P ν' z k * ((P.A z *ᵥ y) k - (P.A z *ᵥ z) k) := by
  have e : ∀ k, (P.A z *ᵥ y) k - (P.A z *ᵥ z) k = ∑ i, P.A z k i * (y i - z i) := by
    intro k; simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  simp_rw [e]
  unfold Gv dot
  simp only [Pi.sub_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
omit hA0 hb0 in
theorem dotF_le {z y : Fin d → ℝ} (hz : z ∈ cube d) (hy : y ∈ cube d) :
    dot (P.F z) (y - z) ≤ d * BF := by
  unfold dot
  calc ∑ i, P.F z i * (y - z) i ≤ ∑ _i : Fin d, BF := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := F_bound hP H.hG hF0 hz i
        rw [← H.hBF] at h1
        have hyi := (mem_cube.1 hy) i; have hzi := (mem_cube.1 hz) i
        have h2 : |(y - z) i| ≤ 1 := by
          simp only [Pi.sub_apply]; rw [abs_le]; constructor <;> linarith
        have := le_abs_self (P.F z i * (y - z) i)
        rw [abs_mul] at this
        nlinarith [abs_nonneg (P.F z i), abs_nonneg ((y - z) i)]
    _ = d * BF := by simp
theorem approx_sol {z : Fin d → ℝ} (hz : z ∈ cube d) {τ : ℝ}
    (hτ : ∀ i, |Tmap P μ ν' z i - z i| ≤ τ) (hE1 : τ * (d * (1 + BG)) ≤ 1)
    (hE2 : τ * (d * (1 + BG)) ≤ ε / 2) : P.IsSol ε ν z := by
  have hμ := H.μ_pos
  have hν' := H.ν'_pos
  have hν := H.hν
  have hθ := H.hθ0
  have hR := H.R_pos
  have hφ := fun k => phi_bound H hP hF0 hA0 hb0 hz k
  obtain ⟨y0, hy0c, hy0⟩ := hP.2.2.2 z hz
  have hstep : ∀ k, phi P ν' z k * ((P.A z *ᵥ y0) k - (P.A z *ᵥ z) k) ≤ -(ν' * phi P ν' z k) := by
    intro k
    have hk := hy0 k
    unfold phi
    rcases le_total ((P.A z *ᵥ z) k - P.b z k - ν') 0 with h | h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right h]; nlinarith
  have hA := proj_ineq H hP hF0 hA0 hb0 hz hτ hy0c
  rw [sum_Gv_eq] at hA
  have hF := dotF_le H hP hF0 hz hy0c
  have hsum : ∑ k, phi P ν' z k * ((P.A z *ᵥ y0) k - (P.A z *ᵥ z) k) ≤
      -(ν' * ∑ k, phi P ν' z k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ => hstep k
  have hS : μ * ν' * (∑ k, phi P ν' z k) ≤ R := by
    have := mul_le_mul_of_nonneg_left hsum hμ.le
    rw [H.hR]; nlinarith
  have hSnn : 0 ≤ ∑ k, phi P ν' z k := Finset.sum_nonneg fun k _ => (hφ k).1
  have hR' : R ≤ μ * ν' * θ := by
    rw [H.hμ]
    have : 2 * R / (ν * θ) * ν' * θ = R * (2 * ν' / ν) := by field_simp
    rw [this]
    have : 1 ≤ 2 * ν' / ν := by rw [le_div_iff₀ hν]; linarith
    nlinarith
  have hφθ : ∀ k, phi P ν' z k ≤ θ := by
    intro k
    have h1 : phi P ν' z k ≤ ∑ k, phi P ν' z k :=
      Finset.single_le_sum (f := fun k => phi P ν' z k) (fun k _ => (hφ k).1) (Finset.mem_univ k)
    have hμν : 0 < μ * ν' := mul_pos hμ (by linarith)
    have h2 : μ * ν' * phi P ν' z k ≤ μ * ν' * θ := by
      have := mul_le_mul_of_nonneg_left h1 hμν.le; linarith
    exact le_of_mul_le_mul_left h2 hμν
  have hfeas : z ∈ P.Q ν z := by
    refine ⟨hz, fun k => ?_⟩
    have h1 : (P.A z *ᵥ z) k - P.b z k - ν' ≤ phi P ν' z k := le_max_right _ _
    have := hφθ k; have := H.hν'; linarith
  refine ⟨hfeas, fun y hy => ?_⟩
  have hA := proj_ineq H hP hF0 hA0 hb0 hz hτ hy.1
  rw [sum_Gv_eq] at hA
  have hstep2 : ∀ k, phi P ν' z k * ((P.A z *ᵥ y) k - (P.A z *ᵥ z) k) ≤ θ * phi P ν' z k := by
    intro k
    have hk := hy.2 k
    unfold phi
    rcases le_total ((P.A z *ᵥ z) k - P.b z k - ν') 0 with h | h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right h]
      have := H.hν'
      nlinarith
  have hsum2 : ∑ k, phi P ν' z k * ((P.A z *ᵥ y) k - (P.A z *ᵥ z) k) ≤
      θ * ∑ k, phi P ν' z k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hstep2 k
  have hpen : μ * (θ * ∑ k, phi P ν' z k) ≤ ε / 2 := by
    have h1 : μ * (θ * ∑ k, phi P ν' z k) * ν' ≤ θ * R := by nlinarith
    have h2 : θ * R ≤ ε * ν / 4 := by
      have := H.hθ2
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    have hε := H.hε
    nlinarith
  have := mul_le_mul_of_nonneg_left hsum2 hμ.le
  show dot (P.F z) (y - z) ≥ -ε
  nlinarith
end main
end CoupledMinMaxHardness.Red.QMEM
set_option autoImplicit false
namespace CoupledMinMaxHardness.Red.QMEM
open NetworkEquilibriumCLS.LinearNash
def trGate (j : ℕ) : Gate → List ArithmeticGate
  | .input i => [.constant 0, .input i]
  | .const q => [.constant 0, .constant q]
  | .add a b => [.constant 0, .add (2 * a + 1) (2 * b + 1)]
  | .mul a b => [.constant 0, .mul (2 * a + 1) (2 * b + 1)]
  | .max a b => [.constant 0, .maximum (2 * a + 1) (2 * b + 1)]
  | .scale q a => [.constant q, .mul (2 * j) (2 * a + 1)]
def trGates : ℕ → List Gate → List ArithmeticGate
  | _, [] => []
  | j, g :: gs => trGate j g ++ trGates (j + 1) gs
theorem trGates_append (j : ℕ) (l1 l2 : List Gate) :
    trGates j (l1 ++ l2) = trGates j l1 ++ trGates (j + l1.length) l2 := by
  induction l1 generalizing j with
  | nil => simp [trGates]
  | cons g l ih => simp [trGates, ih, Nat.add_assoc, Nat.add_comm 1]
theorem trGates_snoc (l : List Gate) (g : Gate) :
    trGates 0 (l ++ [g]) = trGates 0 l ++ trGate l.length g := by
  rw [trGates_append]; simp [trGates]
theorem trGate_length (j : ℕ) (g : Gate) : (trGate j g).length = 2 := by
  cases g <;> rfl
theorem trGates_length (j : ℕ) (l : List Gate) : (trGates j l).length = 2 * l.length := by
  induction l generalizing j with
  | nil => simp [trGates]
  | cons g l ih => simp [trGates, ih, trGate_length]; ring
def trCirc (C : ACircuit) (pad : ℕ) : NadlerCLS.Circ where
  gates := trGates 0 C.gates ++ List.replicate pad (.constant 0)
  outputs := C.outputs.map (fun o => 2 * o + 1)
theorem foldl_snoc_prefix {α β : Type} (f : List β → α → β) (init : List β) (l : List α) :
    ∃ r, l.foldl (fun v g => v ++ [f v g]) init = init ++ r ∧ r.length = l.length := by
  induction l generalizing init with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g l ih =>
    obtain ⟨r, h1, h2⟩ := ih (init ++ [f init g])
    exact ⟨[f init g] ++ r, by simp [h1], by simp [h2]⟩
noncomputable def nvals (x : List ℝ) (gs : List ArithmeticGate) : List ℝ :=
  gs.foldl (fun prior g => prior ++ [gateEval x prior g]) []
noncomputable def cvals (x : ℕ → ℝ) (gs : List Gate) : List ℝ :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) []
theorem nvals_append (x : List ℝ) (l1 l2 : List ArithmeticGate) :
    nvals x (l1 ++ l2) = (l2.foldl (fun prior g => prior ++ [gateEval x prior g]) (nvals x l1)) := by
  simp [nvals, List.foldl_append]
theorem cvals_snoc (x : ℕ → ℝ) (l : List Gate) (g : Gate) :
    cvals x (l ++ [g]) = cvals x l ++ [g.eval x (cvals x l)] := by
  simp [cvals, List.foldl_append]
theorem cvals_length (x : ℕ → ℝ) (l : List Gate) : (cvals x l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l g ih => simp [cvals_snoc, ih]
theorem getD_odd_append {V' : List ℝ} {V : List ℝ} (hlen : V'.length = 2 * V.length)
    (h : ∀ a, V'[2 * a + 1]?.getD 0 = V.getD a 0) (e : ℝ) (a : ℕ) :
    (V' ++ [e])[2 * a + 1]?.getD 0 = V.getD a 0 := by
  by_cases ha : a < V.length
  · rw [List.getElem?_append_left (by omega)]; exact h a
  · rw [List.getElem?_append_right (by omega)]
    have h1 : [e][2 * a + 1 - V'.length]? = none := List.getElem?_eq_none (by simp; omega)
    have h2 : V[a]? = none := List.getElem?_eq_none (by omega)
    rw [h1, List.getD_eq_getElem?_getD, h2]
theorem vals_tr (z : List ℝ) (x : ℕ → ℝ) (hx : ∀ i, z[i]?.getD 0 = x i) (l : List Gate) :
    (nvals z (trGates 0 l)).length = 2 * l.length ∧
    ∀ a, (nvals z (trGates 0 l))[2 * a + 1]?.getD 0 = (cvals x l).getD a 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [nvals, trGates, cvals]
  | append_singleton l g ih =>
    obtain ⟨hl, hv⟩ := ih
    have hcl := cvals_length x l
    rw [trGates_snoc, nvals_append, cvals_snoc]
    set V' := nvals z (trGates 0 l)
    set V := cvals x l
    have hodd := getD_odd_append (V := V) (V' := V') (by rw [hl, hcl]) hv
    have key : ∀ (c : ℚ) (op : ArithmeticGate),
        trGate l.length g = [.constant c, op] →
        gateEval z (V' ++ [(c : ℝ)]) op = g.eval x V →
        (List.foldl (fun prior g => prior ++ [gateEval z prior g]) V' (trGate l.length g)).length
          = 2 * (l ++ [g]).length ∧
        ∀ a, (List.foldl (fun prior g => prior ++ [gateEval z prior g]) V'
          (trGate l.length g))[2 * a + 1]?.getD 0 = (V ++ [g.eval x V]).getD a 0 := by
      intro c op htr hop
      rw [htr]
      simp only [List.foldl_cons, List.foldl_nil]
      have h0 : gateEval z V' (.constant c) = (c : ℝ) := rfl
      rw [h0]
      refine ⟨by simp [hl]; ring, fun a => ?_⟩
      rw [List.append_assoc, List.singleton_append, hop]
      by_cases ha : a < l.length
      · rw [List.getElem?_append_left (by omega), hv a, List.getD_append _ _ _ _ (by omega)]
      · by_cases ha' : a = l.length
        · subst ha'
          rw [List.getElem?_append_right (by omega)]
          have : 2 * l.length + 1 - V'.length = 1 := by omega
          rw [this]
          simp [hcl, V]
        · rw [List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    cases g with
    | input i => exact key 0 _ rfl (by simp [gateEval, Gate.eval, hx])
    | const q => exact key 0 _ rfl (by simp [gateEval, Gate.eval])
    | add a b => exact key 0 _ rfl (by simp only [gateEval, Gate.eval, hodd])
    | mul a b => exact key 0 _ rfl (by simp only [gateEval, Gate.eval, hodd])
    | max a b => exact key 0 _ rfl (by simp only [gateEval, Gate.eval, hodd])
    | scale q a =>
      refine key q _ rfl ?_
      simp only [gateEval, Gate.eval, hodd]
      rw [List.getElem?_append_right (by omega)]
      have : 2 * l.length - V'.length = 0 := by omega
      simp [this]
theorem nvals_replicate_zero (z : List ℝ) (init : List ℝ) (pad : ℕ) :
    (List.replicate pad (ArithmeticGate.constant 0)).foldl
      (fun prior g => prior ++ [gateEval z prior g]) init = init ++ List.replicate pad 0 := by
  induction pad generalizing init with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [gateEval, List.replicate_succ]
theorem trCirc_eval (C : ACircuit) (pad : ℕ) {ins outs : ℕ} (x : Fin ins → ℝ) (j : Fin outs)
    (hj : j.val < C.outputs.length) :
    (trCirc C pad).eval x j = C.eval (vecInput ins x) j.val := by
  have hx : ∀ i, (List.ofFn x)[i]?.getD 0 = vecInput ins x i := by
    intro i
    unfold vecInput
    by_cases h : i < ins
    · simp [h]
    · simp [h]
  obtain ⟨hl, hv⟩ := vals_tr (List.ofFn x) (vecInput ins x) hx C.gates
  unfold NadlerCLS.Circ.eval NadlerCLS.Circ.values ACircuit.eval ACircuit.values trCirc
  simp only
  rw [List.foldl_append]
  have e1 := nvals_replicate_zero (List.ofFn x)
    (List.foldl (fun prior g => prior ++ [gateEval (List.ofFn x) prior g]) [] (trGates 0 C.gates)) pad
  rw [e1]
  rw [List.getElem?_map, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some]
  have hoD : C.outputs.getD j.val 0 = C.outputs[j.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hoD]
  set o := C.outputs[j.val]
  change (nvals (List.ofFn x) (trGates 0 C.gates) ++ List.replicate pad 0)[2 * o + 1]?.getD 0 =
    (cvals (vecInput ins x) C.gates).getD o 0
  by_cases ho : 2 * o + 1 < (nvals (List.ofFn x) (trGates 0 C.gates)).length
  · rw [List.getElem?_append_left ho, hv o]
  · rw [List.getElem?_append_right (by omega)]
    have h1 : (cvals (vecInput ins x) C.gates).getD o 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [cvals_length]; omega)]; rfl
    rw [h1]
    rcases h : (List.replicate pad (0:ℝ))[2 * o + 1 - (nvals (List.ofFn x) (trGates 0 C.gates)).length]?
      with _ | v
    · rfl
    · simp [List.getElem?_replicate] at h; rw [← h.2]; rfl
theorem trGates_valid (ins : ℕ) (l : List Gate) (hwf : ∀ j (h : j < l.length), Gate.WF ins j l[j]) :
    ∀ idx (h : idx < (trGates 0 l).length), GateValid ins idx (trGates 0 l)[idx] := by
  induction l using List.reverseRecOn with
  | nil => intro idx h; simp [trGates] at h
  | append_singleton l g ih =>
    have ih' := ih (fun j hj => by
      have := hwf j (by simp; omega)
      rwa [List.getElem_append_left hj] at this)
    have hg : Gate.WF ins l.length g := by
      have := hwf l.length (by simp); simpa using this
    intro idx hidx
    simp only [trGates_snoc] at hidx ⊢
    have hl := trGates_length 0 l
    by_cases h1 : idx < (trGates 0 l).length
    · rw [List.getElem_append_left h1]; exact ih' idx h1
    · rw [List.getElem_append_right (by omega)]
      have h2 : idx - (trGates 0 l).length < 2 := by
        rw [List.length_append, trGate_length] at hidx; omega
      rcases (show idx - (trGates 0 l).length = 0 ∨ idx - (trGates 0 l).length = 1 by omega)
        with h3 | h3
      · simp only [h3]; cases g <;> exact trivial
      · simp only [h3]
        have hi : idx = 2 * l.length + 1 := by omega
        subst hi
        cases g with
        | input i => exact hg
        | const q => exact trivial
        | add a b => exact ⟨by have := hg.1; omega, by have := hg.2; omega⟩
        | mul a b => exact ⟨by have := hg.1; omega, by have := hg.2; omega⟩
        | max a b => exact ⟨by have := hg.1; omega, by have := hg.2; omega⟩
        | scale q a => exact ⟨by omega, by have : a < l.length := hg; omega⟩
def ncomp (gs : List ArithmeticGate) : List (Bool × ℕ) :=
  gs.foldl (fun prior g => prior ++ [gateComplexity prior g]) []
def cdepth (gs : List Gate) : List ℕ :=
  gs.foldl (fun prior g => prior ++ [g.mulDepth prior]) []
theorem cdepth_snoc (l : List Gate) (g : Gate) :
    cdepth (l ++ [g]) = cdepth l ++ [g.mulDepth (cdepth l)] := by
  simp [cdepth, List.foldl_append]
theorem cdepth_length (l : List Gate) : (cdepth l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l g ih => simp [cdepth_snoc, ih]
theorem comp_odd_append {V' : List (Bool × ℕ)} {V : List ℕ} (hlen : V'.length = 2 * V.length)
    (h : ∀ a, (V'[2 * a + 1]?.getD (false, 0)).2 ≤ V.getD a 0) (e : Bool × ℕ) (a : ℕ) :
    ((V' ++ [e])[2 * a + 1]?.getD (false, 0)).2 ≤ V.getD a 0 := by
  by_cases ha : a < V.length
  · rw [List.getElem?_append_left (by omega)]; exact h a
  · rw [List.getElem?_append_right (by omega)]
    have h1 : [e][2 * a + 1 - V'.length]? = none := List.getElem?_eq_none (by simp; omega)
    rw [h1]; exact Nat.zero_le _
theorem comp_tr (l : List Gate) :
    (ncomp (trGates 0 l)).length = 2 * l.length ∧
    ∀ a, ((ncomp (trGates 0 l))[2 * a + 1]?.getD (false, 0)).2 ≤ (cdepth l).getD a 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [ncomp, trGates, cdepth]
  | append_singleton l g ih =>
    obtain ⟨hl, hv⟩ := ih
    have hcl := cdepth_length l
    rw [trGates_snoc, ncomp, List.foldl_append, ← ncomp, cdepth_snoc]
    set V' := ncomp (trGates 0 l)
    set V := cdepth l
    have hodd := comp_odd_append (V := V) (V' := V') (by rw [hl, hcl]) hv
    have key : ∀ (c : ℚ) (op : ArithmeticGate),
        trGate l.length g = [.constant c, op] →
        (gateComplexity (V' ++ [(false, 0)]) op).2 ≤ g.mulDepth V →
        (List.foldl (fun prior g => prior ++ [gateComplexity prior g]) V'
          (trGate l.length g)).length = 2 * (l ++ [g]).length ∧
        ∀ a, ((List.foldl (fun prior g => prior ++ [gateComplexity prior g]) V'
          (trGate l.length g))[2 * a + 1]?.getD (false, 0)).2 ≤ (V ++ [g.mulDepth V]).getD a 0 := by
      intro c op htr hop
      rw [htr]
      simp only [List.foldl_cons, List.foldl_nil]
      have h0 : gateComplexity V' (.constant c) = (false, 0) := rfl
      rw [h0]
      refine ⟨by simp [hl]; ring, fun a => ?_⟩
      rw [List.append_assoc, List.singleton_append]
      by_cases ha : a < l.length
      · rw [List.getElem?_append_left (by omega), List.getD_append _ _ _ _ (by omega)]
        exact hv a
      · by_cases ha' : a = l.length
        · subst ha'
          rw [List.getElem?_append_right (by omega)]
          have : 2 * l.length + 1 - V'.length = 1 := by omega
          rw [this]
          simpa [hcl, V] using hop
        · rw [List.getElem?_append_right (by omega)]
          set w : List (Bool × ℕ) := [(false, 0), gateComplexity (V' ++ [(false, 0)]) op]
          have h1 : w[2 * a + 1 - V'.length]? = none := List.getElem?_eq_none (by simp [w]; omega)
          rw [h1]; exact Nat.zero_le _
    have hm : ∀ a b, (Nat.max (V.getD a 0) (V.getD b 0)) =
        max (V.getD a 0) (V.getD b 0) := fun _ _ => rfl
    cases g with
    | input i => exact key 0 _ rfl (by simp [gateComplexity, Gate.mulDepth])
    | const q => exact key 0 _ rfl (by simp [gateComplexity, Gate.mulDepth])
    | add a b =>
      refine key 0 _ rfl ?_
      simp only [gateComplexity, Gate.mulDepth, hm]
      exact max_le_max (hodd _ a) (hodd _ b)
    | mul a b =>
      refine key 0 _ rfl ?_
      simp only [gateComplexity, Gate.mulDepth, hm]
      have := max_le_max (hodd (false, 0) a) (hodd (false, 0) b)
      split <;> omega
    | max a b =>
      refine key 0 _ rfl ?_
      simp only [gateComplexity, Gate.mulDepth, hm]
      exact max_le_max (hodd _ a) (hodd _ b)
    | scale q a =>
      refine key q _ rfl ?_
      simp only [gateComplexity, Gate.mulDepth]
      rw [List.getElem?_append_right (by omega)]
      have e : 2 * l.length - V'.length = 0 := by omega
      simp only [e]
      have := hodd (false, 0) a
      simp only [List.getElem?_cons_zero, Option.getD_some, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, add_zero]
      omega
theorem ncomp_append (l1 l2 : List ArithmeticGate) :
    ∃ r, ncomp (l1 ++ l2) = ncomp l1 ++ r := by
  unfold ncomp; rw [List.foldl_append]
  obtain ⟨r, h, -⟩ := foldl_snoc_prefix (fun prior g => gateComplexity prior g)
    (List.foldl (fun prior g => prior ++ [gateComplexity prior g]) [] l1) l2
  exact ⟨r, h⟩
theorem encList_flatMap_ge {α : Type} (f : α → List Bool) (hf : ∀ a, f a ≠ [])
    (l : List α) : l.length ≤ (NetworkEquilibriumCLS.LinearNash.encList f l).length := by
  unfold NetworkEquilibriumCLS.LinearNash.encList
  simp only [List.length_append, List.length_flatMap]
  have : l.length ≤ (l.map fun a => (f a).length).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := List.length_pos_of_ne_nil (hf a); omega
  omega
theorem gateCode_ne (g : ArithmeticGate) : gateCode g ≠ [] := by
  cases g <;> simp [gateCode, NetworkEquilibriumCLS.LinearNash.encNat]
theorem trCirc_valid (C : ACircuit) (pad : ℕ) {ins outs : ℕ} (hC : C.Valid ins outs)
    (hpad : (encCircuit C).length ≤ pad) : (trCirc C pad).Valid ins outs := by
  obtain ⟨hwf, hout, hdep⟩ := hC
  have hgl := trGates_length 0 C.gates
  refine ⟨fun j => ?_, by simp [trCirc, hout], fun o' ho' => ?_⟩
  · have hj := j.isLt
    simp only [trCirc] at hj ⊢
    by_cases h : j.val < (trGates 0 C.gates).length
    · rw [List.getElem_append_left h]
      exact trGates_valid ins C.gates (fun k hk => hwf ⟨k, hk⟩) j.val h
    · rw [List.getElem_append_right (by omega)]
      simp [GateValid]
  · simp only [trCirc, List.mem_map] at ho'
    obtain ⟨o, ho, rfl⟩ := ho'
    obtain ⟨hol, hpow⟩ := hdep o ho
    refine ⟨by simp [trCirc]; omega, ?_⟩
    obtain ⟨hl, hv⟩ := comp_tr C.gates
    obtain ⟨r, hr⟩ := ncomp_append (trGates 0 C.gates) (List.replicate pad (.constant 0))
    have hc : (trCirc C pad).complexities = ncomp (trGates 0 C.gates) ++ r := by
      rw [← hr]; rfl
    rw [hc, List.getElem?_append_left (by omega)]
    have h1 := hv o
    have h2 : (cdepth C.gates).getD o 0 = C.mulDepths.getD o 0 := rfl
    have h3 : (encCircuit C).length ≤
        (NetworkEquilibriumCLS.LinearNash.encList gateCode (trCirc C pad).gates).length := by
      refine hpad.trans ((?_ : pad ≤ (trCirc C pad).gates.length).trans
        (encList_flatMap_ge gateCode gateCode_ne _))
      simp [trCirc]
    calc 2 ^ ((ncomp (trGates 0 C.gates))[2 * o + 1]?.getD (false, 0)).2
        ≤ 2 ^ C.mulDepths.getD o 0 := Nat.pow_le_pow_right (by norm_num) (h2 ▸ h1)
      _ ≤ (encCircuit C).length := hpow
      _ ≤ _ := h3
end CoupledMinMaxHardness.Red.QMEM
set_option autoImplicit false
namespace CoupledMinMaxHardness.Red.QMEM
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec (GateT gateE gateOf CircL circE circOf encCircuitL)
open NetworkEquilibriumCLS.LinearNash (gateCode ArithmeticGate)
abbrev lnN (n : ℕ) : List Bool := NetworkEquilibriumCLS.LinearNash.encNat n
abbrev lnQ (q : ℚ) : List Bool := NetworkEquilibriumCLS.LinearNash.encRat q
def gc0 : List Bool := gateCode (.constant 0)
def trCode (p : GateT × ℕ) : List Bool :=
  if p.1.1 = 0 then gc0 ++ (lnN 0 ++ lnN p.1.2.2.1)
  else if p.1.1 = 1 then gc0 ++ (lnN 1 ++ lnQ p.1.2.1)
  else if p.1.1 = 2 then gc0 ++ (lnN 2 ++ lnN (2 * p.1.2.2.1 + 1) ++ lnN (2 * p.1.2.2.2 + 1))
  else if p.1.1 = 3 then gc0 ++ (lnN 4 ++ lnN (2 * p.1.2.2.1 + 1) ++ lnN (2 * p.1.2.2.2 + 1))
  else if p.1.1 = 4 then gc0 ++ (lnN 6 ++ lnN (2 * p.1.2.2.1 + 1) ++ lnN (2 * p.1.2.2.2 + 1))
  else (lnN 1 ++ lnQ p.1.2.1) ++ (lnN 4 ++ lnN (2 * p.2) ++ lnN (2 * p.1.2.2.1 + 1))
theorem trCode_eq (t : GateT) (j : ℕ) :
    trCode (t, j) = (trGate j (gateOf t)).flatMap gateCode := by
  obtain ⟨k, q, a, b⟩ := t
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp [trCode, gateOf, trGate, gateCode, gc0, List.append_assoc]
theorem trGates_code (l : List GateT) (j : ℕ) :
    (trGates j (l.map gateOf)).flatMap gateCode = (l.zipIdx j).flatMap trCode := by
  induction l generalizing j with
  | nil => simp [trGates]
  | cons t l ih =>
    simp only [List.map_cons, trGates, List.flatMap_append, List.zipIdx_cons, List.flatMap_cons,
      ih, trCode_eq]
theorem flatMap_replicate_gc0 (pad : ℕ) :
    (List.replicate pad (ArithmeticGate.constant 0)).flatMap gateCode =
      (List.replicate pad gc0).flatten := by
  induction pad with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, ih, gc0]
def nadBits (c : CircL) (pad : ℕ) : List Bool :=
  lnN (2 * c.1.length + pad) ++ (c.1.zipIdx.flatMap trCode ++ (List.replicate pad gc0).flatten) ++
    (lnN c.2.length ++ c.2.flatMap (fun o => lnN (2 * o + 1)))
theorem nadBits_eq (c : CircL) (pad : ℕ) :
    nadBits c pad = NadlerCLS.encCirc (trCirc (circOf c) pad) := by
  simp only [nadBits, NadlerCLS.encCirc, trCirc, circOf, NetworkEquilibriumCLS.LinearNash.encList,
    List.length_append, trGates_length, List.length_map, List.length_replicate,
    List.flatMap_append, trGates_code, flatMap_replicate_gc0, List.flatMap_map]
def trBits (c : CircL) : List Bool := nadBits c (encCircuitL c).length
theorem trBits_eq (C : ACircuit) :
    trBits (CoupledMinMaxHardness.Codec.circL C) =
      NadlerCLS.encCirc (trCirc C (encCircuit C).length) := by
  rw [trBits, nadBits_eq, CoupledMinMaxHardness.Codec.circOf_circL,
    ← CoupledMinMaxHardness.Codec.encCircuit_eq]
theorem lnN_tidy : ComputableTidilyInPolyTime lnN Turing.MultiTapeTM.encNat encBits :=
  LinearChoresCLS.Codec.lnNat_poly
theorem lnQ_tidy : ComputableTidilyInPolyTime lnQ Encoding.encRat encBits :=
  LinearChoresCLS.Codec.lnRat_poly
theorem trCode_tidy :
    ComputableTidilyInPolyTime trCode (encPair gateE encUnary) encBits := by
  unfold trCode
  have ht : ComputableTidilyInPolyTime (fun p : GateT × ℕ => p.1) (encPair gateE encUnary) gateE :=
    ComputableTidilyInPolyTime.fst _ _
  have h1 : ComputableTidilyInPolyTime (fun p : GateT × ℕ => p.1.1) (encPair gateE encUnary)
      Turing.MultiTapeTM.encNat := (ComputableTidilyInPolyTime.fst _ _).comp ht
  have hq : ComputableTidilyInPolyTime (fun p : GateT × ℕ => p.1.2.1) (encPair gateE encUnary)
      Encoding.encRat :=
    ((ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.snd _ _)).comp ht
  have ha : ComputableTidilyInPolyTime (fun p : GateT × ℕ => p.1.2.2.1) (encPair gateE encUnary)
      Turing.MultiTapeTM.encNat :=
    ((ComputableTidilyInPolyTime.fst _ _).comp
      ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))).comp ht
  have hb : ComputableTidilyInPolyTime (fun p : GateT × ℕ => p.1.2.2.2) (encPair gateE encUnary)
      Turing.MultiTapeTM.encNat :=
    ((ComputableTidilyInPolyTime.snd _ _).comp
      ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))).comp ht
  have hj : ComputableTidilyInPolyTime (fun p : GateT × ℕ => p.2) (encPair gateE encUnary)
      Turing.MultiTapeTM.encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _)
  have odd : ∀ {f : GateT × ℕ → ℕ}, ComputableTidilyInPolyTime f (encPair gateE encUnary)
      Turing.MultiTapeTM.encNat →
      ComputableTidilyInPolyTime (fun p => lnN (2 * f p + 1)) (encPair gateE encUnary) encBits :=
    fun hf => lnN_tidy.comp (ComputableTidilyInPolyTime.binary_add'
      (ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.const 2) hf)
      (ComputableTidilyInPolyTime.const 1))
  have hc : ∀ k : ℕ, ComputableTidilyInPolyTime (fun p : GateT × ℕ => decide (p.1.1 = k))
      (encPair gateE encUnary) encBool :=
    fun k => ComputableTidilyInPolyTime.decide_eq' h1 (ComputableTidilyInPolyTime.const k)
  have hw : ∀ w : List Bool, ComputableTidilyInPolyTime (fun _ : GateT × ℕ => w)
      (encPair gateE encUnary) encBits := fun w => ComputableTidilyInPolyTime.const _
  have hA := lnN_tidy.comp ha
  have hQ := lnQ_tidy.comp hq
  have hJ := lnN_tidy.comp (ComputableTidilyInPolyTime.binary_mul'
    (ComputableTidilyInPolyTime.const 2) hj)
  have app := @ComputableTidilyInPolyTime.bitsAppend
  exact ComputableTidilyInPolyTime.ite_decide (hc 0)
    (app (hw _) (app (hw _) hA))
    (ComputableTidilyInPolyTime.ite_decide (hc 1)
      (app (hw _) (app (hw _) hQ))
      (ComputableTidilyInPolyTime.ite_decide (hc 2)
        (app (hw _) (app (app (hw _) (odd ha)) (odd hb)))
        (ComputableTidilyInPolyTime.ite_decide (hc 3)
          (app (hw _) (app (app (hw _) (odd ha)) (odd hb)))
          (ComputableTidilyInPolyTime.ite_decide (hc 4)
            (app (hw _) (app (app (hw _) (odd ha)) (odd hb)))
            (app (app (hw _) hQ) (app (app (hw _) hJ) (odd ha)))))))
theorem trBits_tidy : ComputableTidilyInPolyTime trBits circE encBits := by
  unfold trBits nadBits circE
  have hg : ComputableTidilyInPolyTime (fun c : CircL => c.1)
      (encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      (Turing.MultiTapeTM.encList gateE) := ComputableTidilyInPolyTime.fst _ _
  have ho : ComputableTidilyInPolyTime (fun c : CircL => c.2)
      (encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := ComputableTidilyInPolyTime.snd _ _
  have hpad : ComputableTidilyInPolyTime (fun c : CircL => (encCircuitL c).length)
      (encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      encUnary := ComputableTidilyInPolyTime.length_bits.comp CoupledMinMaxHardness.Codec.encCircuitL_tidy
  have hlen : ComputableTidilyInPolyTime (fun c : CircL => c.1.length)
      (encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      encUnary := (ComputableTidilyInPolyTime.length_list gateE).comp hg
  have hlen2 : ComputableTidilyInPolyTime (fun c : CircL => c.2.length)
      (encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      encUnary := (ComputableTidilyInPolyTime.length_list _).comp ho
  have hN : ComputableTidilyInPolyTime (fun c : CircL => 2 * c.1.length + (encCircuitL c).length)
      (encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat))
      encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp
      ((ComputableTidilyInPolyTime.unary_mul.comp ((ComputableTidilyInPolyTime.const 2).prod hlen)).prod
        hpad)
  have p1 := lnN_tidy.comp (ComputableTidilyInPolyTime.unary_to_binary.comp hN)
  have p2 := ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun (_ : CircL) p => trCode p)
    ((ComputableTidilyInPolyTime.zipIdx gateE).comp hg)
    (trCode_tidy.comp (ComputableTidilyInPolyTime.snd _ _))
  have p3 := ComputableTidilyInPolyTime.bitsFlatten
    (ComputableTidilyInPolyTime.replicate hpad (ComputableTidilyInPolyTime.const gc0))
  have p4 := lnN_tidy.comp (ComputableTidilyInPolyTime.unary_to_binary.comp hlen2)
  have p5 := ComputableTidilyInPolyTime.flatMapToBitsWithInput
    (f := fun (_ : CircL) (o : ℕ) => lnN (2 * o + 1)) ho
    (lnN_tidy.comp (ComputableTidilyInPolyTime.binary_add'
      (ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.const 2)
        (ComputableTidilyInPolyTime.snd _ _)) (ComputableTidilyInPolyTime.const 1)))
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend p1
    (ComputableTidilyInPolyTime.bitsAppend p2 p3)) (ComputableTidilyInPolyTime.bitsAppend p4 p5)
end CoupledMinMaxHardness.Red.QMEM
set_option autoImplicit false
namespace CoupledMinMaxHardness.Red.QMEM
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev Ctx := List ℚ × List ℚ × List ℚ × List ℚ × ℚ × ℚ × ℕ × ℕ
def ctxE : Ctx ↪ List Bool :=
  encPair (Turing.MultiTapeTM.encList Encoding.encRat) (encPair (Turing.MultiTapeTM.encList Encoding.encRat) (encPair (Turing.MultiTapeTM.encList Encoding.encRat)
    (encPair (Turing.MultiTapeTM.encList Encoding.encRat) (encPair Encoding.encRat (encPair Encoding.encRat (encPair encUnary encUnary))))))
def phisC (c : Ctx) : List ℚ :=
  (List.range c.2.2.2.2.2.2.2).map (fun k => max 0
    (((List.range c.2.2.2.2.2.2.1).map (fun j =>
      c.2.2.1.getD (k * c.2.2.2.2.2.2.1 + j) 0 * c.1.getD j 0)).sum
      - c.2.2.2.1.getD k 0 - c.2.2.2.2.2.1))
def gvC (c : Ctx) (i : ℕ) : ℚ :=
  c.2.1.getD i 0 + c.2.2.2.2.1 * ((List.range c.2.2.2.2.2.2.2).map (fun k =>
    (phisC c).getD k 0 * c.2.2.1.getD (k * c.2.2.2.2.2.2.1 + i) 0)).sum
def postC (c : Ctx) : List ℚ :=
  (List.range c.2.2.2.2.2.2.1).map (fun i => max 0 (min 1 (c.1.getD i 0 - gvC c i)))
section poly
theorem phisC_poly : ComputableInPolyTime phisC ctxE (Turing.MultiTapeTM.encList Encoding.encRat) := by
  unfold phisC ctxE
  fun_prop
theorem gvC_poly : ComputableInPolyTime (fun p : Ctx × ℕ => gvC p.1 p.2)
    (encPair ctxE encUnary) Encoding.encRat := by
  have h := phisC_poly
  unfold gvC
  unfold ctxE at h ⊢
  fun_prop
theorem postC_poly : ComputableInPolyTime postC ctxE (Turing.MultiTapeTM.encList Encoding.encRat) := by
  have h := gvC_poly
  unfold postC
  unfold ctxE at h ⊢
  fun_prop
end poly
end CoupledMinMaxHardness.Red.QMEM
set_option autoImplicit false
namespace CoupledMinMaxHardness.Red.QMEM
open Turing.MultiTapeTM
open Encoding (encRat)
open CoupledMinMaxHardness.Codec (GateT gateE gateOf CircL circE circOf encCircuitL qviP qviE)
abbrev lnV (z : List ℚ) : List Bool :=
  NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat z
variable (E : List Bool → List Bool)
def evalAt (c : CircL) (z : List ℚ) : List ℚ :=
  (LinearChoresCLS.Codec.ratsOf (E (trBits c ++ lnV z))).1
def qd (s : List Bool) : ℕ := (qviP s).1
def qn (s : List Bool) : ℕ := (qviP s).2.1
def qF (s : List Bool) : CircL := (qviP s).2.2.1
def qA (s : List Bool) : CircL := (qviP s).2.2.2.1
def qb (s : List Bool) : CircL := (qviP s).2.2.2.2.1
def qG (s : List Bool) : ℚ := (qviP s).2.2.2.2.2.1
def qL (s : List Bool) : ℚ := (qviP s).2.2.2.2.2.2.1
def qε (s : List Bool) : ℚ := (qviP s).2.2.2.2.2.2.2.1
def qν (s : List Bool) : ℚ := (qviP s).2.2.2.2.2.2.2.2
def dS (s : List Bool) : ℕ := min s.length (qd s)
def nS (s : List Bool) : ℕ := min s.length (qn s)
def M0 (s : List Bool) : ℚ :=
  ((evalAt E (qF s) (List.replicate (dS s) 0)).map (fun q => |q|)).sum +
  ((evalAt E (qA s) (List.replicate (dS s) 0)).map (fun q => |q|)).sum +
  ((evalAt E (qb s) (List.replicate (dS s) 0)).map (fun q => |q|)).sum
def kBF (d : ℕ) (G M0 : ℚ) : ℚ := M0 + G * d
def kBA (d : ℕ) (L M0 : ℚ) : ℚ := M0 + L * d
def kR (d : ℕ) (G M0 : ℚ) : ℚ := d * kBF d G M0 + 1
def kθ (d : ℕ) (G ε ν M0 : ℚ) : ℚ := min (ν / 2) (ε * ν / (4 * kR d G M0))
def kν' (d : ℕ) (G ε ν M0 : ℚ) : ℚ := ν - kθ d G ε ν M0
def kμ (d : ℕ) (G ε ν M0 : ℚ) : ℚ := 2 * kR d G M0 / (ν * kθ d G ε ν M0)
def kBφ (d : ℕ) (L M0 : ℚ) : ℚ := d * kBA d L M0 + kBA d L M0
def kBG (d n : ℕ) (G L ε ν M0 : ℚ) : ℚ :=
  kBF d G M0 + kμ d G ε ν M0 * n * kBφ d L M0 * kBA d L M0
def kLf (d n : ℕ) (G L ε ν M0 : ℚ) : ℚ :=
  1 + G * d + kμ d G ε ν M0 * n * (kBφ d L M0 * L * d + kBA d L M0 * (2 * L * d + d * kBA d L M0))
def kK (d n : ℕ) (G L ε ν M0 : ℚ) : ℚ :=
  ((d : ℚ) + 1) * ((d : ℚ) * (2 * ((d : ℚ) + 1) * (1 + kLf d n G L ε ν M0) + 2)) *
    ((d : ℚ) * (1 + kBG d n G L ε ν M0)) * (1 + 2 / ε)
def ctxOf (s : List Bool) (z : List ℚ) : Ctx :=
  (z, evalAt E (qF s) z, evalAt E (qA s) z, evalAt E (qb s) z,
    kμ (dS s) (qG s) (qε s) (qν s) (M0 E s), kν' (dS s) (qG s) (qε s) (qν s) (M0 E s), dS s, nS s)
def Tm (s : List Bool) (z : List ℚ) : List ℚ := postC (ctxOf E s z)
def LfS (s : List Bool) : ℚ := kLf (dS s) (nS s) (qG s) (qL s) (qε s) (qν s) (M0 E s)
def MF (s : List Bool) : ℕ := (⌊kK (dS s) (nS s) (qG s) (qL s) (qε s) (qν s) (M0 E s)⌋).natAbs + 1
def ansF (_s : List Bool) (z : List ℚ) : List Bool := CoupledMinMaxHardness.Codec.encVecL z
section poly
variable {E} (hE : ComputableInPolyTime E encBits encBits)
include hE
theorem evalAt_poly : ComputableInPolyTime (fun p : CircL × List ℚ => evalAt E p.1 p.2)
    (encPair circE (Turing.MultiTapeTM.encList Encoding.encRat)) (Turing.MultiTapeTM.encList Encoding.encRat) := by
  unfold evalAt
  have h1 : ComputableTidilyInPolyTime (fun p : CircL × List ℚ => trBits p.1 ++ lnV p.2)
      (encPair circE (Turing.MultiTapeTM.encList Encoding.encRat)) encBits :=
    ComputableTidilyInPolyTime.bitsAppend (trBits_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (LinearChoresCLS.Codec.lnRatList_poly.comp (ComputableTidilyInPolyTime.snd _ _))
  have h2 := LinearChoresCLS.Codec.ratsOf_poly.fst'.comp (hE.tidy.comp h1)
  exact .of_tidy h2
omit hE in
theorem qviP_fields :
    ComputableInPolyTime qd encBits Turing.MultiTapeTM.encNat ∧
    ComputableInPolyTime qn encBits Turing.MultiTapeTM.encNat ∧
    ComputableInPolyTime qF encBits circE ∧ ComputableInPolyTime qA encBits circE ∧
    ComputableInPolyTime qb encBits circE ∧ ComputableInPolyTime qG encBits Encoding.encRat ∧
    ComputableInPolyTime qL encBits Encoding.encRat ∧ ComputableInPolyTime qε encBits Encoding.encRat ∧
    ComputableInPolyTime qν encBits Encoding.encRat := by
  have h : ComputableInPolyTime qviP encBits
      (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair circE
        (encPair circE (encPair circE (encPair Encoding.encRat (encPair Encoding.encRat
          (encPair Encoding.encRat Encoding.encRat)))))))) := CoupledMinMaxHardness.Codec.qviP_poly
  exact ⟨h.fst', h.snd'.fst', h.snd'.snd'.fst', h.snd'.snd'.snd'.fst', h.snd'.snd'.snd'.snd'.fst',
    h.snd'.snd'.snd'.snd'.snd'.fst', h.snd'.snd'.snd'.snd'.snd'.snd'.fst',
    h.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst', h.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'⟩
attribute [local irreducible] qviP qd qn qF qA qb qG qL qε qν evalAt
omit hE in
theorem dS_poly : ComputableInPolyTime dS encBits encUnary := by
  have h := qviP_fields.1
  unfold dS
  exact ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.length_bits h
omit hE in
theorem nS_poly : ComputableInPolyTime nS encBits encUnary := by
  have h := qviP_fields.2.1
  unfold nS
  exact ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.length_bits h
theorem evalAt_s_poly {c : List Bool → CircL} (hc : ComputableInPolyTime c encBits circE)
    {z : List Bool → List ℚ} (hz : ComputableInPolyTime z encBits (Turing.MultiTapeTM.encList Encoding.encRat)) :
    ComputableInPolyTime (fun s => evalAt E (c s) (z s)) encBits (Turing.MultiTapeTM.encList Encoding.encRat) :=
  (evalAt_poly hE).comp (hc.prod hz)
theorem M0_poly : ComputableInPolyTime (M0 E) encBits Encoding.encRat := by
  obtain ⟨-, -, hF, hA, hb, -⟩ := qviP_fields
  have hz : ComputableInPolyTime (fun s => List.replicate (dS s) (0 : ℚ)) encBits
      (Turing.MultiTapeTM.encList Encoding.encRat) := by
    have := dS_poly; fun_prop
  have e1 := evalAt_s_poly hE hF hz
  have e2 := evalAt_s_poly hE hA hz
  have e3 := evalAt_s_poly hE hb hz
  unfold M0
  fun_prop
omit hE in
theorem dS_bin : ComputableInPolyTime dS encBits Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp dS_poly.tidy)
omit hE in
theorem nS_bin : ComputableInPolyTime nS encBits Turing.MultiTapeTM.encNat :=
  .of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp nS_poly.tidy)
attribute [local irreducible] dS nS M0
omit hE in
theorem kμ_tup : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ => kμ p.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Encoding.encRat
      (encPair Encoding.encRat (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat))))))
    Encoding.encRat := by
  simp only [kμ, kR, kθ, kBF]; fun_prop
omit hE in
theorem kν'_tup : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ => kν' p.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Encoding.encRat
      (encPair Encoding.encRat (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat))))))
    Encoding.encRat := by
  simp only [kν', kR, kθ, kBF]; fun_prop
omit hE in
theorem kK_tup : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ =>
      kK p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Encoding.encRat
      (encPair Encoding.encRat (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat))))))
    Encoding.encRat := by
  simp only [kK, kLf, kBG, kμ, kθ, kR, kBF, kBA, kBφ]; fun_prop
attribute [local irreducible] kμ kν' kK
theorem par_poly : ComputableInPolyTime
    (fun s => (dS s, nS s, qG s, qL s, qε s, qν s, M0 E s)) encBits
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair Encoding.encRat
      (encPair Encoding.encRat (encPair Encoding.encRat (encPair Encoding.encRat Encoding.encRat)))))) := by
  obtain ⟨-, -, -, -, -, hG, hL, hε, hν⟩ := qviP_fields
  exact dS_bin.prod (nS_bin.prod (hG.prod (hL.prod (hε.prod (hν.prod (M0_poly hE))))))
theorem consts_poly :
    ComputableInPolyTime (fun s => kμ (dS s) (qG s) (qε s) (qν s) (M0 E s)) encBits Encoding.encRat ∧
    ComputableInPolyTime (fun s => kν' (dS s) (qG s) (qε s) (qν s) (M0 E s)) encBits Encoding.encRat ∧
    ComputableInPolyTime (fun s => kK (dS s) (nS s) (qG s) (qL s) (qε s) (qν s) (M0 E s)) encBits
      Encoding.encRat := by
  have h1 := kμ_tup.comp (par_poly hE)
  have h2 := kν'_tup.comp (par_poly hE)
  have h3 := kK_tup.comp (par_poly hE)
  exact ⟨h1, h2, h3⟩
theorem MF_poly : ComputableInPolyTime (MF E) encBits Turing.MultiTapeTM.encNat := by
  have h := (consts_poly hE).2.2
  unfold MF
  have h2 := ComputableInPolyTime.rat_floor' h
  have h3 : ComputableInPolyTime
      (fun s => (⌊kK (dS s) (nS s) (qG s) (qL s) (qε s) (qν s) (M0 E s)⌋).natAbs) encBits
      Turing.MultiTapeTM.encNat := .of_tidy (ComputableTidilyInPolyTime.intBin_natAbs.comp h2.tidy)
  fun_prop
theorem Tm_poly : ComputableInPolyTime (fun p : List Bool × List ℚ => Tm E p.1 p.2)
    (encPair encBits (Turing.MultiTapeTM.encList Encoding.encRat))
    (Turing.MultiTapeTM.encList Encoding.encRat) := by
  obtain ⟨-, -, hF, hA, hb, -⟩ := qviP_fields
  obtain ⟨hμ, hν', -⟩ := consts_poly hE
  have hev := evalAt_poly hE
  have hd := dS_poly
  have hn := nS_poly
  have hs : ComputableInPolyTime (fun p : List Bool × List ℚ => p.1)
      (encPair encBits (Turing.MultiTapeTM.encList Encoding.encRat)) encBits :=
    ComputableInPolyTime.fst _ _
  have hz : ComputableInPolyTime (fun p : List Bool × List ℚ => p.2)
      (encPair encBits (Turing.MultiTapeTM.encList Encoding.encRat))
      (Turing.MultiTapeTM.encList Encoding.encRat) := ComputableInPolyTime.snd _ _
  have e : ∀ {c : List Bool → CircL}, ComputableInPolyTime c encBits circE →
      ComputableInPolyTime (fun p : List Bool × List ℚ => evalAt E (c p.1) p.2)
        (encPair encBits (Turing.MultiTapeTM.encList Encoding.encRat))
        (Turing.MultiTapeTM.encList Encoding.encRat) :=
    fun hc => hev.comp ((hc.comp hs).prod hz)
  have hc : ComputableInPolyTime (fun p : List Bool × List ℚ => ctxOf E p.1 p.2)
      (encPair encBits (Turing.MultiTapeTM.encList Encoding.encRat)) ctxE := by
    unfold ctxOf ctxE
    exact hz.prod ((e hF).prod ((e hA).prod ((e hb).prod ((hμ.comp hs).prod ((hν'.comp hs).prod
      ((hd.comp hs).prod (hn.comp hs)))))))
  exact postC_poly.comp hc
omit hE in
theorem ansF_poly : ComputableInPolyTime (fun p : List Bool × List ℚ => ansF p.1 p.2)
    (encPair encBits (Turing.MultiTapeTM.encList Encoding.encRat)) encBits := by
  unfold ansF
  exact CoupledMinMaxHardness.Codec.encVecL_poly.comp (ComputableInPolyTime.snd _ _)
end poly
end CoupledMinMaxHardness.Red.QMEM
set_option autoImplicit false
open scoped Matrix
namespace CoupledMinMaxHardness.Red.QMEM
open Turing.MultiTapeTM
open CoupledMinMaxHardness.Codec (circL qviP qviL)
section eval
variable {E : List Bool → List Bool}
  (hEs : ∀ (C : NadlerCLS.Circ) (ins outs : ℕ), C.Valid ins outs → ∀ x : Fin ins → ℚ,
    ∃ q : Fin outs → ℚ, E (NadlerCLS.encCirc C ++ NetworkEquilibriumCLS.LinearNash.encVector x) =
      NetworkEquilibriumCLS.LinearNash.encVector q ∧ ∀ j, (q j : ℝ) = C.eval (NadlerCLS.rpt x) j)
include hEs
theorem evalAt_spec (C : ACircuit) {ins outs : ℕ} (hC : C.Valid ins outs) (x : Fin ins → ℚ) :
    ∃ q : Fin outs → ℚ, evalAt E (circL C) (List.ofFn x) = List.ofFn q ∧
      ∀ j : Fin outs, (q j : ℝ) = C.eval (vecInput ins (ratPt x)) j.val := by
  obtain ⟨q, hq1, hq2⟩ := hEs _ ins outs (trCirc_valid C _ hC le_rfl) x
  refine ⟨q, ?_, fun j => ?_⟩
  · unfold evalAt
    rw [trBits_eq]
    have e1 : lnV (List.ofFn x) = NetworkEquilibriumCLS.LinearNash.encVector x := rfl
    rw [e1, hq1]
    have := LinearChoresCLS.Codec.ratsOf_spec (List.ofFn q) []
    simp only [List.append_nil] at this
    unfold NetworkEquilibriumCLS.LinearNash.encVector
    rw [this]
  · rw [hq2, trCirc_eval C _ (NadlerCLS.rpt x) j (by rw [hC.2.1]; exact j.isLt)]
    rfl
end eval
theorem sum_range_map (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ j : Fin m, f j := by
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem getD_ofFn {m : ℕ} (q : Fin m → ℚ) (j : ℕ) (hj : j < m) :
    (List.ofFn q).getD j 0 = q ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [hj]
theorem getD_range_map {β : Type} (m : ℕ) (f : ℕ → β) (b : β) (i : ℕ) (hi : i < m) :
    ((List.range m).map f).getD i b = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
theorem cm_encList_ge {α : Type} (f : α → List Bool) (hf : ∀ a, f a ≠ []) (l : List α) :
    l.length ≤ (CoupledMinMaxHardness.encList f l).length := by
  unfold CoupledMinMaxHardness.encList
  simp only [List.length_append, List.length_flatMap]
  have : l.length ≤ (l.map fun a => (f a).length).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := List.length_pos_of_ne_nil (hf a); omega
  omega
theorem cmEncNat_ne (k : ℕ) : CoupledMinMaxHardness.encNat k ≠ [] := by
  simp [CoupledMinMaxHardness.encNat]
theorem outs_le (C : ACircuit) : C.outputs.length ≤ (encCircuit C).length := by
  have := cm_encList_ge CoupledMinMaxHardness.encNat cmEncNat_ne C.outputs
  unfold encCircuit; simp only [List.length_append]; omega
theorem hyp_of (d n : ℕ) (G L ε ν M : ℚ) (hG : 0 < G) (hL : 0 < L) (hε : 0 < ε) (hν : 0 < ν)
    (hM : 0 ≤ M) :
    Hyp (d := d) (n := n) (G : ℝ) (L : ℝ) (ε : ℝ) (ν : ℝ) (M : ℝ) (kBF d G M : ℝ) (kBA d L M : ℝ)
      (kR d G M : ℝ) (kθ d G ε ν M : ℝ) (kν' d G ε ν M : ℝ) (kμ d G ε ν M : ℝ) (kBφ d L M : ℝ)
      (kBG d n G L ε ν M : ℝ) (kLf d n G L ε ν M : ℝ) := by
  have hR : (1 : ℚ) ≤ kR d G M := by
    unfold kR kBF; have : (0 : ℚ) ≤ d := by positivity
    have : 0 ≤ M + G * d := by positivity
    nlinarith
  refine ⟨by exact_mod_cast hG.le, by exact_mod_cast hL.le, by exact_mod_cast hε,
    by exact_mod_cast hν, by exact_mod_cast hM, by simp [kBF], by simp [kBA], by simp [kR],
    ?_, ?_, ?_, by simp [kν'], by simp [kμ], by simp [kBφ], by simp [kBG], by simp [kLf]⟩
  · unfold kθ; push_cast
    apply lt_min (by positivity)
    have : (1 : ℝ) ≤ kR d G M := by exact_mod_cast hR
    have : (0 : ℝ) < ε := by exact_mod_cast hε
    have : (0 : ℝ) < ν := by exact_mod_cast hν
    positivity
  · unfold kθ; push_cast; exact min_le_left _ _
  · unfold kθ; push_cast; exact min_le_right _ _
theorem tol_bound (X D ε t : ℚ) (MF : ℕ) (hX : 0 ≤ X) (hD : 0 ≤ D) (hε : 0 < ε)
    (hMF : X * D * (1 + 2 / ε) < MF) (ht : t = X / MF) : t * D ≤ 1 ∧ t * D ≤ ε / 2 := by
  have h2 : 0 < 1 + 2 / ε := by positivity
  have hMF0 : (0 : ℚ) < MF := lt_of_le_of_lt (by positivity) hMF
  have key : t * D * (1 + 2 / ε) ≤ 1 := by
    rw [ht, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hMF0]; linarith
  have hu : 0 ≤ t * D := by rw [ht]; positivity
  constructor
  · nlinarith [div_nonneg zero_le_two hε.le]
  · have : t * D * (2 / ε) ≤ 1 := by nlinarith [div_nonneg zero_le_two hε.le]
    rw [mul_div_assoc'] at this
    rw [div_le_one hε] at this
    linarith
theorem MF_gt (K : ℚ) (hK : 0 ≤ K) : K < ((⌊K⌋.natAbs + 1 : ℕ) : ℚ) := by
  have h1 : (0 : ℤ) ≤ ⌊K⌋ := Int.floor_nonneg.2 hK
  have h2 : ((⌊K⌋.natAbs : ℕ) : ℚ) = (⌊K⌋ : ℚ) := by
    rw [Nat.cast_natAbs]; push_cast; rw [abs_of_nonneg (by exact_mod_cast h1)]
  push_cast; rw [h2]; exact Int.lt_floor_add_one K
section inst
variable {E : List Bool → List Bool}
  (hEs : ∀ (C : NadlerCLS.Circ) (ins outs : ℕ), C.Valid ins outs → ∀ x : Fin ins → ℚ,
    ∃ q : Fin outs → ℚ, E (NadlerCLS.encCirc C ++ NetworkEquilibriumCLS.LinearNash.encVector x) =
      NetworkEquilibriumCLS.LinearNash.encVector q ∧ ∀ j, (q j : ℝ) = C.eval (NadlerCLS.rpt x) j)
  (I : QVIInst) (hI : I.Valid)
theorem qviP_enc : qviP I.enc = qviL I := by
  simpa using CoupledMinMaxHardness.Codec.qviP_spec I []
theorem fields_enc : qd I.enc = I.d ∧ qn I.enc = I.n ∧ qF I.enc = circL I.F ∧
    qA I.enc = circL I.A ∧ qb I.enc = circL I.b ∧ qG I.enc = I.G ∧ qL I.enc = I.L ∧
    qε I.enc = I.ε ∧ qν I.enc = I.ν := by
  simp [qd, qn, qF, qA, qb, qG, qL, qε, qν, qviP_enc, CoupledMinMaxHardness.Codec.qviL]
include hI
theorem d_le : I.d ≤ I.enc.length := by
  have h1 := hI.1.1.2.1
  have h2 := outs_le I.F
  have : (encCircuit I.F).length ≤ I.enc.length := by
    simp only [QVIInst.enc, List.length_append]; omega
  omega
theorem n_le (hd : 0 < I.d) : I.n ≤ I.enc.length := by
  have h1 := hI.1.2.1.2.1
  have h2 := outs_le I.A
  have : (encCircuit I.A).length ≤ I.enc.length := by
    simp only [QVIInst.enc, List.length_append]; omega
  have : I.n ≤ I.n * I.d := Nat.le_mul_of_pos_right _ hd
  omega
theorem dS_enc : dS I.enc = I.d := by
  unfold dS; rw [fields_enc I |>.1]; exact min_eq_right (d_le I hI)
theorem nS_enc (hd : 0 < I.d) : nS I.enc = I.n := by
  unfold nS; rw [fields_enc I |>.2.1]; exact min_eq_right (n_le I hI hd)
include hEs
theorem ev_F (x : Fin I.d → ℚ) : ∃ q : Fin I.d → ℚ,
    evalAt E (qF I.enc) (List.ofFn x) = List.ofFn q ∧ ∀ j, (q j : ℝ) = I.toFun.F (ratPt x) j := by
  rw [(fields_enc I).2.2.1]
  exact evalAt_spec hEs I.F hI.1.1 x
theorem ev_b (x : Fin I.d → ℚ) : ∃ q : Fin I.n → ℚ,
    evalAt E (qb I.enc) (List.ofFn x) = List.ofFn q ∧ ∀ k, (q k : ℝ) = I.toFun.b (ratPt x) k := by
  rw [(fields_enc I).2.2.2.2.1]
  exact evalAt_spec hEs I.b hI.1.2.2.1 x
theorem ev_A (x : Fin I.d → ℚ) : ∃ q : Fin (I.n * I.d) → ℚ,
    evalAt E (qA I.enc) (List.ofFn x) = List.ofFn q ∧ ∀ (k : Fin I.n) (j : Fin I.d),
      ((List.ofFn q).getD (k.val * I.d + j.val) 0 : ℝ) = I.toFun.A (ratPt x) k j := by
  rw [(fields_enc I).2.2.2.1]
  obtain ⟨q, h1, h2⟩ := evalAt_spec hEs I.A hI.1.2.1 x
  refine ⟨q, h1, fun k j => ?_⟩
  have hlt : k.val * I.d + j.val < I.n * I.d := by
    have := k.isLt; have := j.isLt; nlinarith
  rw [getD_ofFn q _ hlt, h2]
  rfl
omit hEs hI in
theorem abs_le_sumabs (l : List ℚ) (a : ℚ) (ha : a ∈ l) : |a| ≤ (l.map fun q => |q|).sum :=
  List.single_le_sum (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y) _ (List.mem_map_of_mem ha)
omit hEs hI in
theorem sumabs_nn (l : List ℚ) : 0 ≤ (l.map fun q => |q|).sum :=
  List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y)
theorem M0_bounds : 0 ≤ (M0 E I.enc : ℝ) ∧ (∀ i, |I.toFun.F 0 i| ≤ (M0 E I.enc : ℝ)) ∧
    (∀ k j, |I.toFun.A 0 k j| ≤ (M0 E I.enc : ℝ)) ∧ ∀ k, |I.toFun.b 0 k| ≤ (M0 E I.enc : ℝ) := by
  have h0 : List.replicate (dS I.enc) (0 : ℚ) = List.ofFn (fun _ : Fin I.d => (0 : ℚ)) := by
    rw [dS_enc I hI, List.ofFn_const]
  have hz : ratPt (fun _ : Fin I.d => (0 : ℚ)) = 0 := by funext i; simp [ratPt]
  obtain ⟨qF, hF1, hF2⟩ := ev_F hEs I hI (fun _ => 0)
  obtain ⟨qA, hA1, hA2⟩ := ev_A hEs I hI (fun _ => 0)
  obtain ⟨qb, hb1, hb2⟩ := ev_b hEs I hI (fun _ => 0)
  rw [hz] at hF2 hA2 hb2
  have hM : M0 E I.enc = ((List.ofFn qF).map fun q => |q|).sum +
      ((List.ofFn qA).map fun q => |q|).sum + ((List.ofFn qb).map fun q => |q|).sum := by
    unfold M0; rw [h0, hF1, hA1, hb1]
  have n1 := sumabs_nn (List.ofFn qF)
  have n2 := sumabs_nn (List.ofFn qA)
  have n3 := sumabs_nn (List.ofFn qb)
  refine ⟨by rw [hM]; exact_mod_cast (by linarith : (0:ℚ) ≤ _), fun i => ?_,
    fun k j => ?_, fun k => ?_⟩
  · rw [← hF2, hM]
    have := abs_le_sumabs (List.ofFn qF) (qF i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    exact_mod_cast (by linarith : |qF i| ≤ _)
  · rw [← hA2]
    have hlt : k.val * I.d + j.val < (List.ofFn qA).length := by
      have := k.isLt; have := j.isLt; simp; nlinarith
    have hmem : (List.ofFn qA).getD (k.val * I.d + j.val) 0 ∈ List.ofFn qA := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    have := abs_le_sumabs _ _ hmem
    rw [hM]
    exact_mod_cast (by linarith : |(List.ofFn qA).getD (k.val * I.d + j.val) 0| ≤ _)
  · rw [← hb2, hM]
    have := abs_le_sumabs (List.ofFn qb) (qb k) (List.mem_ofFn.2 ⟨k, rfl⟩)
    exact_mod_cast (by linarith : |qb k| ≤ _)
theorem Tm_cast (hd : 0 < I.d) (x : Fin I.d → ℚ) (i : Fin I.d) :
    (((Tm E I.enc (List.ofFn x)).getD i 0 : ℚ) : ℝ) =
      Tmap I.toFun (kμ (dS I.enc) (qG I.enc) (qε I.enc) (qν I.enc) (M0 E I.enc) : ℝ)
        (kν' (dS I.enc) (qG I.enc) (qε I.enc) (qν I.enc) (M0 E I.enc) : ℝ) (ratPt x) i := by
  obtain ⟨qF, hF1, hF2⟩ := ev_F hEs I hI x
  obtain ⟨qA, hA1, hA2⟩ := ev_A hEs I hI x
  obtain ⟨qb, hb1, hb2⟩ := ev_b hEs I hI x
  set μq := kμ (dS I.enc) (qG I.enc) (qε I.enc) (qν I.enc) (M0 E I.enc)
  set νq := kν' (dS I.enc) (qG I.enc) (qε I.enc) (qν I.enc) (M0 E I.enc)
  have hc : ctxOf E I.enc (List.ofFn x) =
      (List.ofFn x, List.ofFn qF, List.ofFn qA, List.ofFn qb, μq, νq, I.d, I.n) := by
    unfold ctxOf; rw [hF1, hA1, hb1]; simp only [μq, νq, dS_enc I hI, nS_enc I hI hd]
  have hphi : ∀ k : Fin I.n,
      (((phisC (List.ofFn x, List.ofFn qF, List.ofFn qA, List.ofFn qb, μq, νq, I.d, I.n)).getD k 0
        : ℚ) : ℝ) = phi I.toFun νq (ratPt x) k := by
    intro k
    unfold phisC phi
    simp only
    rw [getD_range_map _ _ _ _ k.isLt, sum_range_map]
    push_cast
    congr 2
    simp only [Matrix.mulVec, dotProduct]
    rw [getD_ofFn qb _ k.isLt, hb2]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA2, getD_ofFn x _ j.isLt]; rfl
  unfold Tm; rw [hc]
  unfold postC Tmap Gv
  simp only
  rw [getD_range_map _ _ _ _ i.isLt]
  unfold gvC
  simp only
  rw [sum_range_map]
  push_cast
  rw [getD_ofFn x _ i.isLt, getD_ofFn qF _ i.isLt, hF2]
  simp only [hphi, hA2]
  rfl
end inst
section spec
attribute [local irreducible] kLf kBG kμ kν' kθ kR kBF kBA kBφ
variable {E : List Bool → List Bool}
  (hEs : ∀ (C : NadlerCLS.Circ) (ins outs : ℕ), C.Valid ins outs → ∀ x : Fin ins → ℚ,
    ∃ q : Fin outs → ℚ, E (NadlerCLS.encCirc C ++ NetworkEquilibriumCLS.LinearNash.encVector x) =
      NetworkEquilibriumCLS.LinearNash.encVector q ∧ ∀ j, (q j : ℝ) = C.eval (NadlerCLS.rpt x) j)
theorem Tm_cube (s : List Bool) (z : List ℚ) (i : ℕ) (hi : i < dS s) :
    0 ≤ (Tm E s z).getD i 0 ∧ (Tm E s z).getD i 0 ≤ 1 := by
  unfold Tm postC
  have : (ctxOf E s z).2.2.2.2.2.2.1 = dS s := rfl
  rw [getD_range_map _ _ _ _ (by rw [this]; exact hi)]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem ofFn_getD (z : List ℚ) (d : ℕ) (hz : z.length = d) :
    List.ofFn (fun i : Fin d => z.getD i.val 0) = z := by
  subst hz
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
include hEs
theorem box_spec (s : List Bool) (hs : (quasiVI fun _ => True).valid s) :
    1 ≤ MF E s ∧ 0 ≤ LfS E s ∧
      (∀ z : List ℚ, z.length = dS s → (∀ i < dS s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        ∀ i < dS s, 0 ≤ (Tm E s z).getD i 0 ∧ (Tm E s z).getD i 0 ≤ 1) ∧
      (∀ z z' : List ℚ, z.length = dS s → z'.length = dS s →
        (∀ i < dS s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dS s, 0 ≤ z'.getD i 0 ∧ z'.getD i 0 ≤ 1) →
        ∀ δ : ℚ, 0 ≤ δ → (∀ i < dS s, |z.getD i 0 - z'.getD i 0| ≤ δ) →
          ∀ i < dS s, |(Tm E s z).getD i 0 - (Tm E s z').getD i 0| ≤ LfS E s * δ) ∧
      (∀ z : List ℚ, z.length = dS s → (∀ i < dS s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dS s, |(Tm E s z).getD i 0 - z.getD i 0| ≤
          ((dS s : ℚ) + 1) * ((dS s : ℚ) * (2 * ((dS s : ℚ) + 1) * (1 + LfS E s) + 2)) /
            (MF E s : ℚ)) →
        (quasiVI fun _ => True).answer s (ansF s z)) := by
  obtain ⟨I, rfl, hI, -⟩ := hs
  obtain ⟨hdS, hnS0, hFs, hAs, hbs, hGs, hLs, hεs, hνs⟩ := fields_enc I
  have hdS' := dS_enc I hI
  have hM := M0_bounds hEs I hI
  have hI' := hI
  obtain ⟨⟨-, -, -, hG, hL, hε, hP⟩, hν⟩ := hI'
  set M := M0 E I.enc with hMdef
  have hM0 : (0 : ℚ) ≤ M := by exact_mod_cast hM.1
  have hLfS : LfS E I.enc = kLf I.d (nS I.enc) I.G I.L I.ε I.ν M := by
    unfold LfS; rw [hdS', hGs, hLs, hεs, hνs]
  have hMFS : MF E I.enc = (⌊kK I.d (nS I.enc) I.G I.L I.ε I.ν M⌋).natAbs + 1 := by
    unfold MF; rw [hdS', hGs, hLs, hεs, hνs]
  have Hs := hyp_of I.d (nS I.enc) I.G I.L I.ε I.ν M hG hL hε hν hM0
  have hLf0 : (0 : ℚ) ≤ kLf I.d (nS I.enc) I.G I.L I.ε I.ν M := by
    have h : (0 : ℝ) ≤ (kLf I.d (nS I.enc) I.G I.L I.ε I.ν M : ℝ) := Hs.Lf_nn
    exact_mod_cast h
  have hBG0 : (0 : ℚ) ≤ kBG I.d (nS I.enc) I.G I.L I.ε I.ν M := by
    have h : (0 : ℝ) ≤ (kBG I.d (nS I.enc) I.G I.L I.ε I.ν M : ℝ) := Hs.BG_nn
    exact_mod_cast h
  have hcube : ∀ x : Fin I.d → ℚ, (∀ i < I.d, 0 ≤ (List.ofFn x).getD i 0 ∧
      (List.ofFn x).getD i 0 ≤ 1) → ratPt x ∈ cube I.d := by
    intro x hx
    refine mem_cube.2 fun j => ?_
    have := hx j.val j.isLt
    rw [getD_ofFn x _ j.isLt] at this
    exact ⟨by simp only [ratPt]; exact_mod_cast this.1, by simp only [ratPt]; exact_mod_cast this.2⟩
  have hTc : ∀ (hd : 0 < I.d) (x : Fin I.d → ℚ) (i : Fin I.d),
      (((Tm E I.enc (List.ofFn x)).getD i 0 : ℚ) : ℝ) =
        Tmap I.toFun (kμ I.d I.G I.ε I.ν M : ℝ) (kν' I.d I.G I.ε I.ν M : ℝ) (ratPt x) i := by
    intro hd x i
    have := Tm_cast hEs I hI hd x i
    rwa [hdS', hGs, hεs, hνs] at this
  refine ⟨?_, ?_, fun z _ _ i hi => Tm_cube _ z i hi, ?_, ?_⟩
  · rw [hMFS]; omega
  · rw [hLfS]; exact hLf0
  · intro z z' hz hz' hz01 hz'01 δ hδ hzz i hi
    rw [hdS'] at hz hz' hz01 hz'01 hzz hi
    have hd : 0 < I.d := by omega
    obtain ⟨x, rfl⟩ : ∃ x : Fin I.d → ℚ, List.ofFn x = z := ⟨_, ofFn_getD z _ hz⟩
    obtain ⟨x', rfl⟩ : ∃ x : Fin I.d → ℚ, List.ofFn x = z' := ⟨_, ofFn_getD z' _ hz'⟩
    have H := hyp_of I.d I.n I.G I.L I.ε I.ν M hG hL hε hν hM0
    have hzz' : ∀ j : Fin I.d, |ratPt x j - ratPt x' j| ≤ (δ : ℝ) := by
      intro j
      have := hzz j.val j.isLt
      rw [getD_ofFn x _ j.isLt, getD_ofFn x' _ j.isLt] at this
      simp only [ratPt]; exact_mod_cast this
    have key := T_lip H hP hM.2.1 hM.2.2.1 hM.2.2.2 (hcube x hz01) (hcube x' hz'01)
      (by exact_mod_cast hδ) hzz' ⟨i, hi⟩
    rw [← hTc hd x ⟨i, hi⟩, ← hTc hd x' ⟨i, hi⟩] at key
    rw [hLfS, nS_enc I hI hd]
    exact_mod_cast key
  · intro z hz hz01 htol
    rw [hdS'] at hz hz01 htol
    refine ⟨I, rfl, ⟨hI, trivial⟩, fun i : Fin I.d => z.getD i.val 0, ?_, ?_⟩
    · show CoupledMinMaxHardness.Codec.encVecL z = encVec _
      rw [CoupledMinMaxHardness.Codec.encVec_eq, ofFn_getD z _ hz]
    obtain ⟨x, rfl⟩ : ∃ x : Fin I.d → ℚ, List.ofFn x = z := ⟨_, ofFn_getD z _ hz⟩
    have hx : (fun i : Fin I.d => (List.ofFn x).getD i.val 0) = x := by
      funext i; exact getD_ofFn x _ i.isLt
    rw [hx]
    have H := hyp_of I.d I.n I.G I.L I.ε I.ν M hG hL hε hν hM0
    rcases Nat.eq_zero_or_pos I.d with hd | hd
    · refine approx_sol H hP hM.2.1 hM.2.2.1 hM.2.2.2 (hcube x hz01) (τ := 0)
        (fun i => absurd i.isLt (by omega)) ?_ ?_
      · rw [hd]; simp
      · rw [hd]; have : (0 : ℝ) < I.ε := by exact_mod_cast hε
        simp; linarith
    · rw [nS_enc I hI hd] at hLfS hMFS hBG0 hLf0
      rw [hLfS, hMFS] at htol
      set X : ℚ := ((I.d : ℚ) + 1) * ((I.d : ℚ) * (2 * ((I.d : ℚ) + 1) *
        (1 + kLf I.d I.n I.G I.L I.ε I.ν M) + 2)) with hX
      set D : ℚ := (I.d : ℚ) * (1 + kBG I.d I.n I.G I.L I.ε I.ν M) with hD
      set t : ℚ := X / ((⌊kK I.d I.n I.G I.L I.ε I.ν M⌋.natAbs + 1 : ℕ) : ℚ) with ht
      have hd0 : (0 : ℚ) ≤ I.d := Nat.cast_nonneg _
      have hX0 : 0 ≤ X := by
        rw [hX]; apply mul_nonneg (by linarith); apply mul_nonneg hd0
        exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)) zero_le_two
      have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg hd0 (by linarith [hBG0])
      have hK : kK I.d I.n I.G I.L I.ε I.ν M = X * D * (1 + 2 / I.ε) := rfl
      have hK0 : 0 ≤ kK I.d I.n I.G I.L I.ε I.ν M := by
        rw [hK]; exact mul_nonneg (mul_nonneg hX0 hD0) (by have : 0 < 2 / I.ε := div_pos two_pos hε
                                                           linarith)
      have hMFgt := MF_gt _ hK0
      rw [hK] at hMFgt
      obtain ⟨hb1, hb2⟩ := tol_bound X D I.ε t _ hX0 hD0 hε hMFgt ht
      refine approx_sol H hP hM.2.1 hM.2.2.1 hM.2.2.2 (hcube x hz01) (τ := (t : ℝ)) ?_ ?_ ?_
      · intro i
        have := htol i.val i.isLt
        rw [getD_ofFn x _ i.isLt] at this
        rw [← hTc hd x i]
        simp only [ratPt]
        exact_mod_cast this
      · have : ((t * D : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hb1
        rw [hD] at this; push_cast at this; exact this
      · have : ((t * D : ℚ) : ℝ) ≤ ((I.ε / 2 : ℚ) : ℝ) := by exact_mod_cast hb2
        rw [hD] at this; push_cast at this; exact this
end spec
theorem qvi_mem_main : InPPAD (quasiVI fun _ => True) := by
  obtain ⟨E, hE, hEs⟩ := NadlerCLS.circ_eval_polyTime
  have hred := CorrelatedAuctionComplexity.Main.box_fixpoint_eol (quasiVI fun _ => True) dS (MF E)
    (LfS E) (Tm E) ansF dS_poly (MF_poly hE) (Tm_poly hE) ansF_poly
    (fun s hs => box_spec hEs s hs)
  refine ⟨fun s hs => ?_, hred⟩
  obtain ⟨f, g, -, -, hfg⟩ := hred
  obtain ⟨hv, ha⟩ := hfg s hs
  obtain ⟨t, ht⟩ := ContiguousCake597.Approximate.eol_total _ hv
  exact ⟨_, ha t ht⟩
end CoupledMinMaxHardness.Red.QMEM
theorem solution : CoupledMinMaxHardness.InPPAD (CoupledMinMaxHardness.quasiVI fun _ => True) :=
  CoupledMinMaxHardness.Red.QMEM.qvi_mem_main
