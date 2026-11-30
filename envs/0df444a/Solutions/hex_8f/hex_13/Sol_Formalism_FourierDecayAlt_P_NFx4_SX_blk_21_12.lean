-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.blk_21_12
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:34:17.079432+00:00
-- url     : https://prove2.me/submissions/4722269d-6d69-41ed-a6d4-aebaca05b125

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF

namespace Aux
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {d : Q.NFData P A}

theorem pj_eq (ρ : M.Ty P) : Pj d.κ ρ = d.κ (fun σ => if σ = ρ then 1 else 0) := rfl

theorem kpj (g : M.Ty P → ℂ) (ρ : M.Ty P) : d.κ g * Pj d.κ ρ = g ρ • Pj d.κ ρ := by
  rw [pj_eq, ← map_mul, ← map_smul]
  congr 1
  funext σ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

theorem pjk (g : M.Ty P → ℂ) (ρ : M.Ty P) : Pj d.κ ρ * d.κ g = g ρ • Pj d.κ ρ := by
  rw [← kpj, pj_eq, ← map_mul, ← map_mul, mul_comm]

theorem pjpj (ρ σ : M.Ty P) : Pj d.κ ρ * Pj d.κ σ = if ρ = σ then Pj d.κ σ else 0 := by
  rw [pj_eq ρ, kpj]
  by_cases h : ρ = σ
  · rw [if_pos h, if_pos h.symm, one_smul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_smul]

theorem sum_pj : ∑ ρ : M.Ty P, Pj d.κ ρ = 1 := by
  simp only [pj_eq]
  rw [← map_sum, ← map_one d.κ]
  congr 1
  funext σ
  rw [Finset.sum_apply]
  simp

theorem pj_star (hd : Hyp d) (ρ : M.Ty P) : star (Pj d.κ ρ) = Pj d.κ ρ := by
  rw [pj_eq, hd.kstar]
  congr 1
  funext σ
  split_ifs <;> simp

theorem up_right {l : ℕ} {a b c : M.Ty P} (h : M.Up P l a b) (h' : M.Up P l a c) : b = c := by
  funext i
  apply Fin.ext
  rw [h i, h' i]

theorem up_left {l : ℕ} {a b c : M.Ty P} (h : M.Up P l a c) (h' : M.Up P l b c) : a = b := by
  funext i
  apply Fin.ext
  have e1 := h i
  have e2 := h' i
  omega

theorem pS (hd : Hyp d) {m : ℕ} {τ ρ : M.Ty P} (h : M.Up P m τ ρ) : Pj d.κ ρ * d.SS m = d.SS m * Pj d.κ τ := by
  rw [pj_eq, pj_eq]
  refine hd.rai m _ _ (fun a b hab => ?_)
  by_cases e : a = τ
  · subst e
    rw [if_pos rfl, if_pos (up_right hab h)]
  · rw [if_neg e, if_neg]
    intro eb
    subst eb
    exact e (up_left hab h)

theorem pS0 (hd : Hyp d) {m : ℕ} {ρ : M.Ty P} (h : ¬ ∃ τ, M.Up P m τ ρ) : Pj d.κ ρ * d.SS m = 0 := by
  have : d.κ (fun σ => if σ = ρ then (1:ℂ) else 0) * d.SS m = d.SS m * d.κ 0 := by
    refine hd.rai m _ _ (fun a b hab => ?_)
    rw [if_neg]
    · rfl
    intro eb
    subst eb
    exact h ⟨a, hab⟩
  rw [pj_eq, this, map_zero, mul_zero]

theorem Sp (hd : Hyp d) {m : ℕ} {τ ρ : M.Ty P} (h : M.Up P m τ ρ) : star (d.SS m) * Pj d.κ ρ = Pj d.κ τ * star (d.SS m) := by
  have := congrArg star (pS hd h)
  rwa [star_mul, star_mul, pj_star hd, pj_star hd] at this

theorem Sp0 (hd : Hyp d) {m : ℕ} {ρ : M.Ty P} (h : ¬ ∃ τ, M.Up P m τ ρ) : star (d.SS m) * Pj d.κ ρ = 0 := by
  have := congrArg star (pS0 hd h)
  rwa [star_mul, pj_star hd, star_zero] at this

theorem pSp_zero (hd : Hyp d) {m : ℕ} {τ ρ : M.Ty P} (h : ¬ M.Up P m τ ρ) : Pj d.κ ρ * d.SS m * Pj d.κ τ = 0 := by
  by_cases he : ∃ t, M.Up P m t ρ
  · obtain ⟨t, ht⟩ := he
    have ne : t ≠ τ := fun e => h (e ▸ ht)
    rw [pS hd ht, mul_assoc, pjpj, if_neg ne, mul_zero]
  · rw [pS0 hd he, zero_mul]

theorem off_up {l : ℕ} {ρ σ : M.Ty P} : Off (-ee l) ρ σ ↔ M.Up P l σ ρ := by
  unfold Off M.Up
  refine forall_congr' (fun i => ?_)
  unfold ee
  simp only [Pi.neg_apply]
  split_ifs <;> omega

theorem suppSS (hd : Hyp d) (l : ℕ) : Supp d.κ (-ee l) (star (d.SS l)) := by
  intro ρ σ h
  rw [off_up] at h
  have := congrArg star (pSp_zero hd h)
  rwa [star_mul, star_mul, pj_star hd, pj_star hd, star_zero, ← mul_assoc] at this

theorem suppkSS (hd : Hyp d) (m : ℕ) (g : M.Ty P → ℂ) : Supp d.κ (-ee m + 0) (d.κ g * star (d.SS m)) := by
  rw [add_zero]
  intro ρ σ h
  rw [← mul_assoc (Pj d.κ σ), pjk, smul_mul_assoc, smul_mul_assoc, suppSS hd m ρ σ h, smul_zero]

theorem termdn (hd : Hyp d) {i m : ℕ} {τ ρ : M.Ty P} (hτ : M.Up P m τ ρ) (σ : M.Ty P) (g h : M.Ty P → ℂ) :
    Pj d.κ σ * (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ =
      (g τ * h τ) • (Pj d.κ σ * (d.SS i * star (d.SS m)) * Pj d.κ ρ) := by
  have e1 : (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ
      = (g τ * h τ) • ((d.SS i * star (d.SS m)) * Pj d.κ ρ) := by
    calc (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ
        = d.SS i * (d.κ g * d.κ h) * (star (d.SS m) * Pj d.κ ρ) := by simp only [mul_assoc]
      _ = d.SS i * (d.κ (g * h) * Pj d.κ τ) * star (d.SS m) := by rw [Sp hd hτ, ← map_mul]; simp only [mul_assoc]
      _ = (g τ * h τ) • (d.SS i * (Pj d.κ τ * star (d.SS m))) := by
          rw [kpj, mul_smul_comm, smul_mul_assoc, mul_assoc]; rfl
      _ = _ := by rw [← Sp hd hτ, mul_assoc]
  rw [mul_assoc, e1, mul_smul_comm, ← mul_assoc]

theorem t1221 (hd : Hyp d) (ρ : M.Ty P) (m i : ℕ) (hm : m ∈ Icc 1 (P.k - 1)) (g h : M.Ty P → ℂ) :
    Pj d.κ ρ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ
      = if m = i then (g ρ * h ρ) • (star (d.SS m) * d.SS m * Pj d.κ ρ) else 0 := by
  have e1 : Pj d.κ ρ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ
      = (g ρ * h ρ) • (Pj d.κ ρ * (star (d.SS m) * d.SS i) * Pj d.κ ρ) := by
    calc Pj d.κ ρ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ
        = (Pj d.κ ρ * d.κ g) * (star (d.SS m) * d.SS i) * (d.κ h * Pj d.κ ρ) := by simp only [mul_assoc]
      _ = _ := by rw [pjk, kpj, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [e1]
  split_ifs with hmi
  · subst hmi
    rw [hd.nrm m hm, mul_assoc, kpj, mul_smul_comm, pjpj, if_pos rfl]
  · have z : Pj d.κ ρ * (star (d.SS m) * d.SS i) * Pj d.κ ρ = 0 := by
      have : Pj d.κ ρ * (star (d.SS m) * d.SS i) * Pj d.κ ρ
          = ∑ σ : M.Ty P, (Pj d.κ ρ * star (d.SS m) * Pj d.κ σ) * (Pj d.κ σ * d.SS i * Pj d.κ ρ) := by
        have : ∀ σ : M.Ty P, (Pj d.κ ρ * star (d.SS m) * Pj d.κ σ) * (Pj d.κ σ * d.SS i * Pj d.κ ρ)
            = Pj d.κ ρ * star (d.SS m) * Pj d.κ σ * (d.SS i * Pj d.κ ρ) := by
          intro σ
          have pp : Pj d.κ σ * Pj d.κ σ = Pj d.κ σ := by rw [pjpj, if_pos rfl]
          calc (Pj d.κ ρ * star (d.SS m) * Pj d.κ σ) * (Pj d.κ σ * d.SS i * Pj d.κ ρ)
              = Pj d.κ ρ * star (d.SS m) * (Pj d.κ σ * Pj d.κ σ) * (d.SS i * Pj d.κ ρ) := by simp only [mul_assoc]
            _ = _ := by rw [pp]
        rw [Finset.sum_congr rfl (fun σ _ => this σ), ← Finset.sum_mul, ← Finset.mul_sum, sum_pj, mul_one]
        simp only [mul_assoc]
      rw [this]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      by_cases hu : M.Up P i ρ σ
      · have hz : Pj d.κ ρ * star (d.SS m) * Pj d.κ σ = 0 := by
          refine suppSS hd m σ ρ (fun ho => ?_)
          rw [off_up] at ho
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
          have hlt : m - 1 < P.k - 1 := by omega
          have a := ho ⟨m - 1, hlt⟩
          have b := hu ⟨m - 1, hlt⟩
          simp only at a b
          rw [if_pos (by omega)] at a
          rw [if_neg (by omega)] at b
          omega
        rw [hz, zero_mul]
      · rw [pSp_zero hd hu, mul_zero]
    rw [z, smul_zero]

theorem t2112 (hd : Hyp d) (ρ : M.Ty P) (i m : ℕ) (hm : m ∈ Icc 1 (P.k - 1)) (g : M.Ty P → ℂ) (h : M.Ty P → ℂ) :
    Pj d.κ ρ * (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ
      = if i = m then (if e : ∃ τ, M.Up P m τ ρ then g e.choose * h e.choose else 0)
          • (d.SS m * star (d.SS m) * Pj d.κ ρ) else 0 := by
  by_cases e : ∃ τ, M.Up P m τ ρ
  · rw [dif_pos e]
    have hτ := e.choose_spec
    rw [termdn hd hτ]
    split_ifs with him
    · subst him
      congr 1
      have c : d.SS i * star (d.SS i) * Pj d.κ ρ = Pj d.κ ρ * (d.SS i * star (d.SS i)) := by
        rw [mul_assoc, Sp hd hτ, ← mul_assoc, ← pS hd hτ, mul_assoc]
      rw [mul_assoc, c, ← mul_assoc, pjpj, if_pos rfl]
    · have z : Pj d.κ ρ * (d.SS i * star (d.SS m)) * Pj d.κ ρ = 0 := by
        have hu : ¬ M.Up P i e.choose ρ := by
          intro hu
          obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
          have hlt : m - 1 < P.k - 1 := by omega
          have a := hτ ⟨m - 1, hlt⟩
          have b := hu ⟨m - 1, hlt⟩
          simp only at a b
          rw [if_pos (by omega)] at a
          rw [if_neg (by omega)] at b
          omega
        calc Pj d.κ ρ * (d.SS i * star (d.SS m)) * Pj d.κ ρ
            = Pj d.κ ρ * d.SS i * (star (d.SS m) * Pj d.κ ρ) := by simp only [mul_assoc]
          _ = (Pj d.κ ρ * d.SS i * Pj d.κ e.choose) * star (d.SS m) := by rw [Sp hd hτ]; simp only [mul_assoc]
          _ = 0 := by rw [pSp_zero hd hu, zero_mul]
      rw [z, smul_zero]
  · have z : (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ = 0 := by
      simp only [mul_assoc]
      rw [Sp0 hd e]
      simp only [mul_zero]
    rw [mul_assoc, z, mul_zero]
    split_ifs <;> simp
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
theorem _root_.solution (Y Y' : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.weightedSumBis Y * d.S12 Y') * Pj d.κ ρ = ∑ m ∈ Icc 1 (P.k - 1),
      (if h : ∃ τ, M.Up P m τ ρ then M.xEx P {m} h.choose Y * M.xEx P {m} h.choose Y' else 0) •
        (d.SS m * star (d.SS m) * Pj d.κ ρ)  := by
  unfold Formalism.FourierDecayAlt.Q.NFData.S12 Formalism.FourierDecayAlt.Q.NFData.weightedSumBis
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i hi => by rw [Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl (fun m hm => Aux.t2112 hd ρ i m hm _ _), Finset.sum_ite_eq, if_pos hi])]

