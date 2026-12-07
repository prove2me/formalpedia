-- Prove2me | solution 1 for UnbiasedTimeAvg.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:40:02.411797+00:00
-- url     : https://prove2.me/submissions/9a0c4493-fee4-48d2-af52-c76aa39b8c6e

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private def drivenChainFin {F F' : Type*} (g : F → F' → F) (x₀ : F) :
    (k : ℕ) → (Fin k → F') → F
  | 0, _ => x₀
  | k + 1, v => g (drivenChainFin g x₀ k (fun i => v i.castSucc)) (v (Fin.last k))

private lemma measurable_drivenChainFin {F F' : Type*} [MeasurableSpace F] [MeasurableSpace F']
    {g : F → F' → F} (hg : Measurable (Function.uncurry g)) (x₀ : F) :
    ∀ k : ℕ, Measurable (drivenChainFin g x₀ k)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_drivenChainFin hg x₀ k
      have h1 : Measurable (fun v : Fin (k + 1) → F' =>
          drivenChainFin g x₀ k (fun i => v i.castSucc)) :=
        ih.comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc)
      have h2 : Measurable (fun v : Fin (k + 1) → F' => v (Fin.last k)) :=
        measurable_pi_apply (Fin.last k)
      exact hg.comp (h1.prodMk h2)

private lemma drivenChain_eq_drivenChainFin {Ω F F' : Type*} (g : F → F' → F) (x₀ : F)
    (U : ℤ → Ω → F') (s : ℤ) :
    ∀ (k : ℕ) (ω : Ω),
      drivenChain g x₀ U s k ω = drivenChainFin g x₀ k (fun i : Fin k => U (s + (i : ℤ)) ω)
  | 0, _ => rfl
  | k + 1, ω => by
      simp only [drivenChain, drivenChainFin, Fin.val_castSucc, Fin.val_last]
      rw [drivenChain_eq_drivenChainFin g x₀ U s k ω]

private lemma identDistrib_shift_fin {Ω F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'}
    (hmeas : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hident : ∀ i j, IdentDistrib (U i) (U j) P P)
    (a b : ℤ) (N : ℕ) :
    IdentDistrib (fun ω (j : Fin N) => U (a + (j : ℤ)) ω)
      (fun ω (j : Fin N) => U (b + (j : ℤ)) ω) P P := by
  have ha_inj : Function.Injective (fun j : Fin N => a + ((j : ℕ) : ℤ)) := by
    intro j₁ j₂ h
    exact Fin.ext (Int.ofNat.inj (add_left_cancel h))
  have hb_inj : Function.Injective (fun j : Fin N => b + ((j : ℕ) : ℤ)) := by
    intro j₁ j₂ h
    exact Fin.ext (Int.ofNat.inj (add_left_cancel h))
  have ha_indep : iIndepFun (fun j : Fin N => U (a + ((j : ℕ) : ℤ))) P :=
    hindep.precomp ha_inj
  have hb_indep : iIndepFun (fun j : Fin N => U (b + ((j : ℕ) : ℤ))) P :=
    hindep.precomp hb_inj
  have ha_meas : Measurable (fun ω (j : Fin N) => U (a + ((j : ℕ) : ℤ)) ω) :=
    measurable_pi_lambda _ fun j => hmeas (a + ((j : ℕ) : ℤ))
  have hb_meas : Measurable (fun ω (j : Fin N) => U (b + ((j : ℕ) : ℤ)) ω) :=
    measurable_pi_lambda _ fun j => hmeas (b + ((j : ℕ) : ℤ))
  have hmap_a : P.map (fun ω (j : Fin N) => U (a + ((j : ℕ) : ℤ)) ω) =
      Measure.pi (fun j : Fin N => P.map (U (a + ((j : ℕ) : ℤ)))) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun (j : Fin N) => (hmeas (a + ((j : ℕ) : ℤ))).aemeasurable)).mp ha_indep
  have hmap_b : P.map (fun ω (j : Fin N) => U (b + ((j : ℕ) : ℤ)) ω) =
      Measure.pi (fun j : Fin N => P.map (U (b + ((j : ℕ) : ℤ)))) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun (j : Fin N) => (hmeas (b + ((j : ℕ) : ℤ))).aemeasurable)).mp hb_indep
  refine ⟨ha_meas.aemeasurable, hb_meas.aemeasurable, ?_⟩
  rw [hmap_a, hmap_b]
  congr 1
  funext j
  exact (hident (a + ((j : ℕ) : ℤ)) (b + ((j : ℕ) : ℤ))).map_eq

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) (n m m' : ℤ) (hm : -m ≤ n) (hm' : -m' ≤ n) :
    IdentDistrib (fun ω => (coupledChain g x₀ U n m ω, coupledChain g x₀ U n m' ω))
      (fun ω => (coupledChain g x₀ U (n + m) 0 ω, coupledChain g x₀ U (n + m) (m' - m) ω)) P P ∧
    ∫ ω, (f (coupledChain g x₀ U n m' ω) - f (coupledChain g x₀ U n m ω)) ^ 2 ∂P =
      ∫ ω, (f (coupledChain g x₀ U (n + m) (m' - m) ω) - f (coupledChain g x₀ U (n + m) 0 ω)) ^ 2 ∂P := by
  set a : ℤ := min (-m) (-m')
  set N : ℕ := (n - a).toNat
  set k₁ : ℕ := (n + m).toNat
  set k₂ : ℕ := (n + m').toNat
  set o₁ : ℕ := (-m - a).toNat
  set o₂ : ℕ := (-m' - a).toNat
  have ha_le_m : a ≤ -m := min_le_left _ _
  have ha_le_m' : a ≤ -m' := min_le_right _ _
  have ho₁_add : o₁ + k₁ ≤ N := by omega
  have ho₂_add : o₂ + k₂ ≤ N := by omega
  let Φ : (Fin N → F') → F × F := fun v =>
    (drivenChainFin g x₀ k₁ (fun i : Fin k₁ => v ⟨o₁ + i.1, by omega⟩),
     drivenChainFin g x₀ k₂ (fun i : Fin k₂ => v ⟨o₂ + i.1, by omega⟩))
  have hΦ_meas : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_drivenChainFin hM.measurable_g x₀ k₁).comp
        (measurable_pi_lambda _ fun i => measurable_pi_apply (⟨o₁ + i.1, by omega⟩ : Fin N))
    · exact (measurable_drivenChainFin hM.measurable_g x₀ k₂).comp
        (measurable_pi_lambda _ fun i => measurable_pi_apply (⟨o₂ + i.1, by omega⟩ : Fin N))
  have hshift := identDistrib_shift_fin hM.measurable_U hM.iIndep_U hM.identDistrib_U a (a + m) N
  have hpair : IdentDistrib (fun ω => (coupledChain g x₀ U n m ω, coupledChain g x₀ U n m' ω))
      (fun ω => (coupledChain g x₀ U (n + m) 0 ω, coupledChain g x₀ U (n + m) (m' - m) ω)) P P := by
    have hcomp := hshift.comp hΦ_meas
    convert hcomp using 1
    · funext ω
      simp only [Function.comp_apply, Φ, coupledChain, Prod.mk.injEq]
      constructor
      · rw [drivenChain_eq_drivenChainFin]
        congr 1
        funext i
        congr 1
        omega
      · rw [drivenChain_eq_drivenChainFin]
        congr 1
        funext i
        congr 1
        omega
    · funext ω
      have hk₁_eq : (n + m + 0).toNat = k₁ := by omega
      have hk₂_eq : (n + m + (m' - m)).toNat = k₂ := by omega
      simp only [Function.comp_apply, Φ, coupledChain, hk₁_eq, hk₂_eq, Prod.mk.injEq]
      constructor
      · rw [drivenChain_eq_drivenChainFin]
        congr 1
        funext i
        congr 1
        omega
      · rw [drivenChain_eq_drivenChainFin]
        congr 1
        funext i
        congr 1
        omega
  refine ⟨hpair, ?_⟩
  have hψ_meas : Measurable (fun p : F × F => (f p.2 - f p.1) ^ 2) :=
    ((hM.measurable_f.comp measurable_snd).sub (hM.measurable_f.comp measurable_fst)).pow_const 2
  exact (hpair.comp hψ_meas).integral_eq
