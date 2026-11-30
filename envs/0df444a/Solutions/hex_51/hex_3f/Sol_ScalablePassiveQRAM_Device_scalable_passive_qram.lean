-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.scalable_passive_qram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:36.040139+00:00
-- url     : https://prove2.me/submissions/aa686308-37c3-466d-b31a-a02752091961

import Theorems.hex_87.hex_d3.Thm_ScalablePassiveQRAM_Device_passive_hamiltonian_qram
import Theorems.hex_38.hex_37.Thm_ScalablePassiveQRAM_Device_conservation_of_onsite_energy
import Theorems.hex_f6.hex_ae.Thm_ScalablePassiveQRAM_Device_parameter_bounds
import Theorems.hex_52.hex_b2.Thm_ScalablePassiveQRAM_Device_quantum_boundary_energy
import Theorems.hex_de.hex_f8.Thm_ScalablePassiveQRAM_Device_thermal_initialization
import Theorems.hex_c9.hex_90.Thm_ScalablePassiveQRAM_Device_static_imprecision
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device.MainGlue
open ScalablePassiveQRAM.Device

lemma foldl_max_le (l : List ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ v ∈ l, v ≤ B) :
    l.foldl max 0 ≤ B := by
  suffices ∀ (l : List ℝ) (a : ℝ), a ≤ B → (∀ v ∈ l, v ≤ B) → l.foldl max a ≤ B from
    this l 0 hB h
  intro l
  induction l with
  | nil => intro a ha _; simpa using ha
  | cons v t ih =>
    intro a ha hv
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hv v (by simp))) (fun u hu => hv u (by simp [hu]))

lemma le_foldl_max (l : List ℝ) : 0 ≤ l.foldl max 0 := by
  suffices ∀ (l : List ℝ) (a : ℝ), a ≤ l.foldl max a by exact this l 0
  intro l
  induction l with
  | nil => intro a; simp
  | cons v t ih => intro a; simp only [List.foldl_cons]; exact (le_max_left a v).trans (ih _)

/-- the ε-consequence of the thermal bound -/
lemma thermal_eps (F m ε x : ℝ) (hF : 0 < F) (hm : 0 < m) (hε : 0 < ε)
    (hx : x ≥ Real.log F + 2*Real.log (4*m/ε)) :
    min 2 (4*m*Real.sqrt (F * Real.exp (-x))) ≤ ε := by
  refine (min_le_right _ _).trans ?_
  set a := 4*m/ε with ha_def
  have ha : 0 < a := by positivity
  have hval : Real.exp (Real.log F + 2*Real.log a) = F * a^2 := by
    have h2 : (2:ℝ) * Real.log a = Real.log (a^2) := by rw [Real.log_pow]; norm_num
    rw [h2, ← Real.log_mul hF.ne' (by positivity), Real.exp_log (by positivity)]
  have hexp : Real.exp (-x) ≤ (F * a^2)⁻¹ := by
    rw [← hval, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1 : F * Real.exp (-x) ≤ (a⁻¹)^2 := by
    calc F * Real.exp (-x) ≤ F * (F * a^2)⁻¹ := by gcongr
      _ = (a⁻¹)^2 := by field_simp
  have h2 : Real.sqrt (F * Real.exp (-x)) ≤ a⁻¹ := by
    calc Real.sqrt (F * Real.exp (-x)) ≤ Real.sqrt ((a⁻¹)^2) := Real.sqrt_le_sqrt h1
      _ = a⁻¹ := Real.sqrt_sq (by positivity)
  calc 4*m*Real.sqrt (F * Real.exp (-x)) ≤ 4*m*a⁻¹ := by gcongr
    _ = ε := by rw [ha_def]; field_simp

lemma length_pos (n : ℕ) (hn : 1 ≤ n) (hL : length n = 2*n^2+4*n+3) : (0:ℝ) < length n := by
  rw [hL]; positivity

lemma length_le (n : ℕ) (hn : 1 ≤ n) (hL : length n = 2*n^2+4*n+3) :
    (length n : ℝ) ≤ 9*(n:ℝ)^2 := by
  have : length n ≤ 9*n^2 := by rw [hL]; nlinarith
  exact_mod_cast this

lemma rootOperations_length (n : ℕ) : (rootOperations n).length = 2*n+5 := by
  simp [rootOperations]; ring

lemma log_two_pow (n : ℕ) : Real.log ((2:ℝ)^n) = n * Real.log 2 := by
  rw [Real.log_pow]

/-- arithmetic for the static scaling clause -/
lemma static_arith (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (L : ℝ) (hL : L ≤ 9*(n:ℝ)^2) (hL0 : 0 ≤ L) :
    2*(m:ℝ)*(m+1)*(Real.pi*L)*((10*n^2+14*n+12 : ℕ) + 3*n + 3) ≤
      100000 * (m:ℝ)^2 * (Real.log ((2:ℝ)^n))^4 := by
  rw [log_two_pow]
  have hlog : (0.69:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  push_cast
  have hF : (10*(n:ℝ)^2+14*n+12) + 3*n + 3 ≤ 42*(n:ℝ)^2 := by nlinarith
  have hl4 : (0.69:ℝ)^4 * (n:ℝ)^4 ≤ ((n:ℝ) * Real.log 2)^4 := by
    rw [mul_pow, mul_comm]; gcongr
  have hmm : (m:ℝ)+1 ≤ 2*m := by linarith
  have step1 : 2*(m:ℝ)*(m+1)*(Real.pi*L)*((10*(n:ℝ)^2+14*n+12) + 3*n + 3) ≤
      2*(m:ℝ)*(2*m)*(4*(9*(n:ℝ)^2))*(42*(n:ℝ)^2) := by
    have h1 : Real.pi*L ≤ 4*(9*(n:ℝ)^2) := by
      calc Real.pi*L ≤ 4*L := by gcongr
        _ ≤ 4*(9*(n:ℝ)^2) := by gcongr
    have hF0 : 0 ≤ (10*(n:ℝ)^2+14*n+12) + 3*n + 3 := by positivity
    gcongr
  calc _ ≤ 2*(m:ℝ)*(2*m)*(4*(9*(n:ℝ)^2))*(42*(n:ℝ)^2) := step1
    _ = 6048 * (m:ℝ)^2 * (n:ℝ)^4 := by ring
    _ ≤ 100000 * (m:ℝ)^2 * ((0.69:ℝ)^4 * (n:ℝ)^4) := by
        have : (0:ℝ) ≤ (m:ℝ)^2 * (n:ℝ)^4 := by positivity
        nlinarith
    _ ≤ 100000 * (m:ℝ)^2 * ((n:ℝ) * Real.log 2)^4 := by gcongr

/-- log F_n + 2 log 16 + 2 log n ≤ ... for the uniform clauses -/
lemma log_footprint_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log (footprintSize n) ≤ Real.log 23 + 2 * Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (footprintSize n : ℝ) ≤ 23 * (n:ℝ)^2 := by
    simp only [footprintSize]; push_cast; nlinarith
  have hpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
  calc Real.log (footprintSize n) ≤ Real.log (23 * (n:ℝ)^2) := Real.log_le_log hpos h1
    _ = Real.log 23 + 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

/-- log log 2^n ≥ (log n)/3 for n ≥ 2 -/
lemma loglog_ge (n : ℕ) (hn : 2 ≤ n) :
    Real.log n / 3 ≤ Real.log (Real.log ((2:ℝ)^n)) := by
  rw [log_two_pow]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (0.69:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hpos : (0:ℝ) < n := by linarith
  have key : (n:ℝ) ≤ ((n:ℝ) * Real.log 2)^3 := by
    have h1 : (1:ℝ) ≤ (n:ℝ)^2 * (Real.log 2)^3 := by
      have : (0.69:ℝ)^3 ≤ (Real.log 2)^3 := by gcongr
      have : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
      nlinarith
    calc (n:ℝ) = n * 1 := by ring
      _ ≤ n * ((n:ℝ)^2 * (Real.log 2)^3) := by gcongr
      _ = ((n:ℝ) * Real.log 2)^3 := by ring
  have h3 : Real.log n ≤ 3 * Real.log ((n:ℝ) * Real.log 2) := by
    have e : Real.log (((n:ℝ) * Real.log 2)^3) = 3 * Real.log ((n:ℝ) * Real.log 2) := by
      rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log hpos key
  linarith

theorem thermal_old (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (hg : kappa n Ω < Δ) (D : Database n) (m w : ℕ) (hm : 1 ≤ m) (β : ℝ)
    (A : Algorithm n w m) :
    thermalError A Ω Δ β D ≤
      min 2 (4*m*Real.sqrt (footprintSize n * Real.exp (-β*(Δ-kappa n Ω)))) :=
  (thermal_initialization.1 n hn Ω Δ β hΩ (by linarith) D m w hm A).1

theorem static_old (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω)
    (E : StaticErrors n) (D : Database n) (m w : ℕ) (hm : 1 ≤ m) (A : Algorithm n w m) :
    staticError A E Ω Δ D ≤ min 2 (2*m*(m+1)*(Real.pi/Ω)*branchWeight E) :=
  (static_imprecision.1 n hn Ω Δ hΩ E).2.2 m w hm D A

theorem energy_old (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) (hΔ : 0 ≤ Δ)
    (D : Database n) (ρ : Op (EnergyBasis n)) (hρ : WildeQIT.IsDensityOperator ρ) :
    boundaryCost n Ω Δ D ρ ≤ touchBudget n Ω Δ D ∧
    touchBudget n Ω Δ D ≤ (4*n+13)*(4*Δ+8*jStar n Ω) ∧
    ∀ t : ℝ, expectedEnergy n Ω Δ D
      (extend (conjugate (evolve (sectorHamiltonian n Ω Δ D) t)) ρ) =
        expectedEnergy n Ω Δ D ρ := by
  obtain ⟨-, -, h2, -, h4, h5⟩ := quantum_boundary_energy.1 n hn Ω Δ hΩ hΔ D
  exact ⟨h4 ρ hρ, h2, fun t => h5 ρ t hρ⟩

end ScalablePassiveQRAM.Device.MainGlue

section
local instance solDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance solDecidableEq (a : Type) : DecidableEq a := Classical.decEq a
open ScalablePassiveQRAM.Device
theorem solution :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ (n : ℕ), 1 ≤ n →
      length n = 2*n^2+4*n+3 ∧
      Fintype.card (Qubit n) + 18*n+36 = 51*2^n ∧
      (∀ j, j < length n → ∀ t ∈ transitions n j, t.support.card ≤ 4 ∧
        supportedOn n (t.support.image Sum.inr)
          (fun i j => if i.1 = j.1 then fullMatrix n t.operator i.2 j.2 else 0)) ∧
      (∀ q : Qubit n, ((List.range (length n)).map fun j =>
        ((transitions n j).filter fun t => decide (q ∈ t.support)).length).sum ≤ 4) ∧
      ((List.range (length n)).map fun j => (transitions n j).length).sum ≤ C*2^n ∧
      (∀ x : Address n, (footprint n x).card = footprintSize n) ∧
      jStar n ((length n:ℝ)⁻¹) ≤ 1/2 ∧ 1 ≤ 3-kappa n ((length n:ℝ)⁻¹) ∧
      Real.pi*(length n) ≤ C*(n:ℝ)^2 ∧
      evolve (hamiltonian n ((length n:ℝ)⁻¹)) (Real.pi*length n) * endpointEmbedding n 0 =
        Complex.exp (Complex.I * (phase (length n) : ℂ)) •
          (endpointEmbedding n (length n) * queryUnitary n) ∧
      evolve (physicalHamiltonian n ((length n:ℝ)⁻¹) 3) (Real.pi*length n) * endpointEmbedding n 0 =
        Complex.exp (Complex.I * ((phase (length n) - (n+2)*3*(Real.pi*length n) : ℝ) : ℂ)) •
          (endpointEmbedding n (length n) * queryUnitary n) ∧
      (rootOperations n).length ≤ C*n ∧
      (∀ (D : Database n) (ρ : Op (EnergyBasis n)), WildeQIT.IsDensityOperator ρ →
        boundaryCost n ((length n:ℝ)⁻¹) 3 D ρ ≤ touchBudget n ((length n:ℝ)⁻¹) 3 D ∧
        touchBudget n ((length n:ℝ)⁻¹) 3 D ≤ (4*n+13)*(12+8*jStar n ((length n:ℝ)⁻¹)) ∧
        boundaryCost n ((length n:ℝ)⁻¹) 3 D ρ ≤ C*n ∧
        ∀ t : ℝ, expectedEnergy n ((length n:ℝ)⁻¹) 3 D
          (extend (conjugate (evolve (sectorHamiltonian n ((length n:ℝ)⁻¹) 3 D) t)) ρ) =
            expectedEnergy n ((length n:ℝ)⁻¹) 3 D ρ) ∧
      (∀ (D : Database n) (m w : ℕ), 1 ≤ m → ∀ (β : ℝ) (A : Algorithm n w m),
        thermalError A ((length n:ℝ)⁻¹) 3 β D ≤ min 2
          (4*m*Real.sqrt (footprintSize n * Real.exp (-β*(3-kappa n ((length n:ℝ)⁻¹))))) ∧
        (∀ ε : ℝ, 0 < ε → β*(3-kappa n ((length n:ℝ)⁻¹)) ≥
          Real.log (footprintSize n) + 2*Real.log (4*m/ε) →
            thermalError A ((length n:ℝ)⁻¹) 3 β D ≤ ε)) ∧
      (∀ (E : StaticErrors n), branchWeight E ≤ (footprintSize n+3*n+3)*errorIncidence E ∧
        ∀ (D : Database n) (m w : ℕ), 1 ≤ m → ∀ A : Algorithm n w m,
          staticError A E ((length n:ℝ)⁻¹) 3 D ≤
            min 2 (2*m*(m+1)*(Real.pi*length n)*branchWeight E) ∧
          staticError A E ((length n:ℝ)⁻¹) 3 D ≤ C*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4 ∧
          (∀ ε : ℝ, 0 < ε → errorIncidence E ≤ c*ε/(m^2*(Real.log ((2:ℝ)^n))^4) →
            staticError A E ((length n:ℝ)⁻¹) 3 D ≤ ε) ∧
          (∀ (d : ℕ) (δ ε : ℝ), 1 ≤ d → 0 < ε →
            (∀ q : ExtendedQubit n, (Finset.univ.filter fun α => q ∈ E.support α).card ≤ d) →
            (∀ α, E.bound α ≤ δ) → δ ≤ c*ε/(m^2*d*(Real.log ((2:ℝ)^n))^4) →
              staticError A E ((length n:ℝ)⁻¹) 3 D ≤ ε))) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (m w : ℕ), 1 ≤ m → ∀ (β ε : ℝ), 0 < ε → ε < 1 →
      β ≥ C*(Real.log (Real.log ((2:ℝ)^n))+Real.log (m/ε)) →
        ∀ (D : Database n) (A : Algorithm n w m),
          thermalError A ((length n:ℝ)⁻¹) 3 β D ≤ ε) ∧
    (∀ (A a b g₀ : ℝ), 0 ≤ A → 0 ≤ a → 0 ≤ b → 0 < g₀ →
      ∃ cT : ℝ, 0 < cT ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (m w : ℕ), 1 ≤ m →
        ∀ (ε T Ω Δ : ℝ), 0 < ε → ε < 1 → 0 < T → 0 < Ω →
          (m:ℝ) ≤ A*(n:ℝ)^a → ε⁻¹ ≤ A*(n:ℝ)^b → g₀ ≤ Δ-kappa n Ω →
          T ≤ cT/Real.log n → ∀ (D : Database n) (alg : Algorithm n w m),
            thermalError alg Ω Δ (T⁻¹) D ≤ ε) := by
  refine ⟨100000, 1/100000, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n hn
    have hL : length n = 2*n^2+4*n+3 := (passive_hamiltonian_qram n hn 1 one_pos).1
    have hLpos : (0:ℝ) < length n := MainGlue.length_pos n hn hL
    have hΩ : (0:ℝ) < (length n : ℝ)⁻¹ := inv_pos.mpr hLpos
    have hτ : Real.pi / (length n : ℝ)⁻¹ = Real.pi * length n := div_inv_eq_mul _ _
    obtain ⟨-, hcard, hloc, hdeg, hcount, hev, -⟩ :=
      passive_hamiltonian_qram n hn ((length n:ℝ)⁻¹) hΩ
    obtain ⟨-, -, -, hevK⟩ := conservation_of_onsite_energy n hn ((length n:ℝ)⁻¹) 3 hΩ
    obtain ⟨hfp, hκ, hJ, hbw⟩ := parameter_bounds n hn
    have hκ2 : kappa n ((length n:ℝ)⁻¹) ≤ 2 := by
      have := hκ _ hΩ.le; linarith
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hFpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
    refine ⟨hL, hcard, hloc, hdeg, ?_, hfp, hJ, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- term count
      have h2 : (0:ℝ) ≤ 2^n := by positivity
      have := hcount
      calc (((List.range (length n)).map fun j => (transitions n j).length).sum : ℝ)
          ≤ ((204*2^n : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ 100000 * 2^n := by push_cast; nlinarith
    · -- τ
      have := MainGlue.length_le n hn hL
      have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      have : 0 ≤ (length n : ℝ) := hLpos.le
      nlinarith [Real.pi_pos]
    · rw [← hτ]; exact hev
    · rw [← hτ]; exact hevK
    · rw [MainGlue.rootOperations_length]; push_cast; nlinarith
    · intro D ρ hρ
      obtain ⟨h1, h2, h3⟩ := MainGlue.energy_old n hn _ 3 hΩ (by norm_num) D ρ hρ
      have h2' : touchBudget n ((length n:ℝ)⁻¹) 3 D ≤
          (4*n+13)*(12+8*jStar n ((length n:ℝ)⁻¹)) := by
        convert h2 using 2; ring
      refine ⟨h1, h2', ?_, h3⟩
      calc boundaryCost n ((length n:ℝ)⁻¹) 3 D ρ ≤ (4*n+13)*(12+8*jStar n ((length n:ℝ)⁻¹)) :=
            h1.trans h2'
        _ ≤ (4*n+13)*(12+8*(1/2)) := by gcongr
        _ ≤ 100000 * n := by nlinarith
    · intro D m w hm β A
      have hth := MainGlue.thermal_old n hn _ 3 hΩ (by linarith) D m w hm β A
      refine ⟨hth, ?_⟩
      intro ε hε hβ
      refine hth.trans ?_
      have := MainGlue.thermal_eps (footprintSize n) m ε (β*(3-kappa n ((length n:ℝ)⁻¹)))
        hFpos (by exact_mod_cast hm) hε hβ
      simpa [neg_mul] using this
    · intro E
      have hlam : 0 ≤ errorIncidence E := by unfold errorIncidence; exact MainGlue.le_foldl_max _
      have hW := hbw E
      refine ⟨hW, ?_⟩
      intro D m w hm A
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hsi := MainGlue.static_old n hn _ 3 hΩ E D m w hm A
      rw [hτ] at hsi
      have hb : staticError A E ((length n:ℝ)⁻¹) 3 D ≤
          100000*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4 := by
        have ha := MainGlue.static_arith n m hn hm (length n) (MainGlue.length_le n hn hL) hLpos.le
        have hc0 : 0 ≤ 2*(m:ℝ)*(m+1)*(Real.pi*length n) := by positivity
        calc staticError A E ((length n:ℝ)⁻¹) 3 D
            ≤ 2*m*(m+1)*(Real.pi*length n)*branchWeight E := hsi.trans (min_le_right _ _)
          _ ≤ 2*m*(m+1)*(Real.pi*length n)*((footprintSize n + 3*n+3)*errorIncidence E) := by
              gcongr
          _ = (2*m*(m+1)*(Real.pi*length n)*((10*n^2+14*n+12 : ℕ) + 3*n + 3))*errorIncidence E := by
              simp only [footprintSize]; ring
          _ ≤ (100000 * (m:ℝ)^2 * (Real.log ((2:ℝ)^n))^4) * errorIncidence E := by gcongr
          _ = 100000*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4 := by ring
      have hL4 : 0 < (Real.log ((2:ℝ)^n))^4 := by
        rw [MainGlue.log_two_pow]; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
      have hc : ∀ ε : ℝ, 0 < ε → errorIncidence E ≤ 1/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4) →
          staticError A E ((length n:ℝ)⁻¹) 3 D ≤ ε := by
        intro ε hε hle
        refine hb.trans ?_
        have hm2 : (0:ℝ) < m^2 := by positivity
        calc 100000*m^2*errorIncidence E*(Real.log ((2:ℝ)^n))^4
            ≤ 100000*m^2*(1/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4))*(Real.log ((2:ℝ)^n))^4 := by
              gcongr
          _ = ε := by field_simp
      refine ⟨hsi, hb, hc, ?_⟩
      intro d δ ε hd hε hcardq hδ hδle
      apply hc ε hε
      have hpos : 0 < 1/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4) := by positivity
      apply MainGlue.foldl_max_le _ _ hpos.le
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨q, -, rfl⟩ := hv
      by_cases hδ0 : 0 ≤ δ
      · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
        calc _ ≤ ∑ α, if q ∈ E.support α then δ else 0 := by
              apply Finset.sum_le_sum; intro α _; split_ifs <;> simp [hδ]
          _ = ((Finset.univ.filter fun α => q ∈ E.support α).card : ℝ) * δ := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul]
          _ ≤ (d:ℝ) * δ := by gcongr; exact_mod_cast hcardq q
          _ ≤ (d:ℝ) * (1/100000*ε/(m^2*d*(Real.log ((2:ℝ)^n))^4)) := by gcongr
          _ = 1/100000*ε/(m^2*(Real.log ((2:ℝ)^n))^4) := by
              have : (0:ℝ) < d := by linarith
              field_simp
      · push Not at hδ0
        have hempty : ∀ α : Fin E.count, False := by
          intro α
          have h2 : 0 ≤ E.bound α := le_trans (norm_nonneg _) (E.norm_le α)
          linarith [hδ α]
        calc _ = (0:ℝ) := Finset.sum_eq_zero (fun (α : Fin E.count) _ => (hempty α).elim)
          _ ≤ _ := hpos.le
  · -- uniform temperature clause
    intro n hn m w hm β ε hε hε1 hβ D A
    have hn1 : 1 ≤ n := by omega
    have hL : length n = 2*n^2+4*n+3 := (passive_hamiltonian_qram n hn1 1 one_pos).1
    have hLpos : (0:ℝ) < length n := MainGlue.length_pos n hn1 hL
    have hΩ : (0:ℝ) < (length n : ℝ)⁻¹ := inv_pos.mpr hLpos
    obtain ⟨-, hκ, hJ, -⟩ := parameter_bounds n hn1
    have hκ2 : kappa n ((length n:ℝ)⁻¹) ≤ 2 := by have := hκ _ hΩ.le; linarith
    have hFpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
    have hth := MainGlue.thermal_old n hn1 _ 3 hΩ (by linarith) D m w hm β A
    refine hth.trans ?_
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hy : 0 ≤ Real.log (m/ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; nlinarith)
    have hll := MainGlue.loglog_ge n hn
    have hβ0 : 0 ≤ β := le_trans (by nlinarith) hβ
    have hF := MainGlue.log_footprint_le n hn
    have h23 : Real.log 23 ≤ 5 * Real.log 2 := by
      have e : Real.log ((2:ℝ)^5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log (4*m/ε) = 2 * Real.log 2 + Real.log (m/ε) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    have key : β*(3-kappa n ((length n:ℝ)⁻¹)) ≥ Real.log (footprintSize n) + 2*Real.log (4*m/ε) := by
      have hb1 : β ≤ β*(3-kappa n ((length n:ℝ)⁻¹)) := by nlinarith
      rw [h4]
      nlinarith
    have := MainGlue.thermal_eps (footprintSize n) m ε (β*(3-kappa n ((length n:ℝ)⁻¹)))
      hFpos (by linarith) hε key
    simpa [neg_mul] using this
  · -- uniform polynomial clause
    intro Acst a b g₀ hA ha hb hg₀
    set A' := max 0 (Real.log Acst) with hA'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set K := 11 + 2*a + 2*b + 4*A'/Real.log 2 with hK
    have hA'0 : 0 ≤ A' := le_max_left _ _
    have hKpos : 0 < K := by positivity
    refine ⟨g₀ / K, by positivity, ?_⟩
    intro n hn m w hm ε T Ω Δ hε hε1 hT hΩ hmA hεA hgap hTle D alg
    have hn1 : 1 ≤ n := by omega
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0:ℝ) < n := by linarith
    have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    have hlognpos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hFpos : (0:ℝ) < footprintSize n := by simp only [footprintSize]; positivity
    have hth := MainGlue.thermal_old n hn1 Ω Δ hΩ (by linarith) D m w hm (T⁻¹) alg
    refine hth.trans ?_
    -- bound the required exponent
    have hApos : 0 < Acst := by
      by_contra h; push Not at h
      have : Acst * (n:ℝ)^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    have hna : 0 < (n:ℝ)^a := by positivity
    have hnb : 0 < (n:ℝ)^b := by positivity
    have hmε : (m:ℝ)/ε ≤ Acst^2 * ((n:ℝ)^a * (n:ℝ)^b) := by
      rw [div_eq_mul_inv]
      calc (m:ℝ) * ε⁻¹ ≤ (Acst*(n:ℝ)^a) * (Acst*(n:ℝ)^b) := by
            apply mul_le_mul hmA hεA (by positivity) (by positivity)
        _ = Acst^2 * ((n:ℝ)^a * (n:ℝ)^b) := by ring
    have hlogmε : Real.log ((m:ℝ)/ε) ≤ 2*Real.log Acst + (a+b)*Real.log n := by
      calc Real.log ((m:ℝ)/ε) ≤ Real.log (Acst^2 * ((n:ℝ)^a * (n:ℝ)^b)) :=
            Real.log_le_log (by positivity) hmε
        _ = 2*Real.log Acst + (a+b)*Real.log n := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_rpow hnpos, Real.log_rpow hnpos]; push_cast; ring
    have hF : Real.log (footprintSize n) ≤ Real.log 23 + 2 * Real.log n := MainGlue.log_footprint_le n hn
    have h23 : Real.log 23 ≤ 5 * Real.log 2 := by
      have e : Real.log ((2:ℝ)^5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log (4*m/ε) = 2 * Real.log 2 + Real.log (m/ε) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    have hlA : Real.log Acst ≤ A' := le_max_right _ _
    have hA'n : A' ≤ A'/Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
    have hneed : Real.log (footprintSize n) + 2*Real.log (4*m/ε) ≤ K * Real.log n := by
      rw [h4]
      have e : K * Real.log n = 11 * Real.log n + 2*(a*Real.log n) + 2*(b*Real.log n)
          + 4*(A'/Real.log 2 * Real.log n) := by rw [hK]; ring
      have e2 : (a+b)*Real.log n = a*Real.log n + b*Real.log n := by ring
      rw [e]; rw [e2] at hlogmε
      linarith
    have key : T⁻¹*(Δ-kappa n Ω) ≥ Real.log (footprintSize n) + 2*Real.log (4*m/ε) := by
      have h1 : T * Real.log n ≤ g₀ / K := by rwa [le_div_iff₀ hlognpos] at hTle
      have h2 : T * Real.log n * K ≤ g₀ := by rwa [le_div_iff₀ hKpos] at h1
      have h3 : K * Real.log n ≤ T⁻¹ * g₀ := by
        rw [inv_mul_eq_div, le_div_iff₀ hT]
        calc K * Real.log n * T = T * Real.log n * K := by ring
          _ ≤ g₀ := h2
      have h4' : T⁻¹ * g₀ ≤ T⁻¹ * (Δ - kappa n Ω) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      linarith
    have := MainGlue.thermal_eps (footprintSize n) m ε (T⁻¹*(Δ-kappa n Ω)) hFpos (by linarith) hε key
    simpa [neg_mul] using this

end
