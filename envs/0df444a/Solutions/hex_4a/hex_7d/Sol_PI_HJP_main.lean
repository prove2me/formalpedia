-- Prove2me | solution 1 for PI.HJP.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:29:30.609017+00:00
-- url     : https://prove2.me/submissions/ec081ff1-61b8-45c0-b632-62b5c9bdf7b0

import Definitions.hex_c8.hex_f8.Def_Formalism_PeriodIntegrals_HasseJidPow
import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_cd.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseJacobsonPowers_SfrMulMemJHfr
import Theorems.hex_94.hex_51.Thm_PI_HJP_H_add
import Theorems.hex_bc.hex_99.Thm_PI_HJP_H_zero_right
import Theorems.hex_4b.hex_a3.Thm_PI_HJP_H_zero
import Theorems.hex_49.hex_3a.Thm_PI_HJP_H_mul
import Theorems.hex_5f.hex_9a.Thm_PI_HJP_JHfr_anti
import Theorems.hex_46.hex_f0.Thm_PI_HJP_mem_JHfr_zero
import Theorems.hex_94.hex_b4.Thm_PI_HJP_mul_mem_JHfr
import Theorems.hex_1d.hex_21.Thm_PI_HJP_sfr_mul_mem_JHfr
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7f.hex_d3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Jid_pow_smul_HK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.HJP
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.HJP
theorem _root_.solution (hP : PI.HassePresH) (u : WeightFamilies.Wt D j) (a : ℕ) :
    ∀ (β : Idx D j N →₀ ℕ) (x : Lw X la w), x ∈ JHfr X la w u a →
      H X la w β x ∈ JHfr X la w u (a - Finsupp.degree β) := by
  induction a with
  | zero =>
    intro β x hx
    rw [Nat.zero_sub, mem_JHfr_zero]
    exact hP X la w u β x ((mem_JHfr_zero X la w u).1 hx)
  | succ a ih =>
    intro β x hx
    have hx' : x ∈ JHs X la w u (a + 1) := hx
    rw [← Jid_pow_smul_HK, pow_succ', Submodule.mul_smul, Jid_pow_smul_HK] at hx'
    have gen : ∀ (i : Fin (WeightFamilies.dimY D j)) (m : Lw X la w), m ∈ JHfr X la w u a → ∀ β : Idx D j N →₀ ℕ,
        H X la w β ((sfr X la w i.succ : Lw X la w) * m) ∈ JHfr X la w u (a + 1 - Finsupp.degree β) := by
      intro i m hm β
      rw [H_mul]
      refine Submodule.sum_mem _ fun q hq => ?_
      have hq' : q.1 + q.2 = β := mem_antidiagonal.1 hq
      have hd : Finsupp.degree β = Finsupp.degree q.1 + Finsupp.degree q.2 := by
        rw [← hq', map_add]
      by_cases h1 : q.1 = 0
      · have h0 : Finsupp.degree q.1 = 0 := by rw [h1, map_zero]
        rw [h1, H_zero]
        refine JHfr_anti X la w u ?_ (sfr_mul_mem_JHfr X la w i (ih q.2 m hm))
        omega
      · have h0 : Finsupp.degree q.1 ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
        have hs : (sfr X la w i.succ : Lw X la w) ∈ Hfr X la w (wt0 D j) :=
          (mem_Frac0 X la w).1 (sfr X la w i.succ).2
        refine JHfr_anti X la w u ?_ (mul_mem_JHfr X la w (hP X la w (wt0 D j) q.1 _ hs) (ih q.2 m hm))
        omega
    have key : ∀ r ∈ Jid X la w, ∀ m ∈ JHs X la w u a, ∀ β : Idx D j N →₀ ℕ,
        H X la w β (r • m) ∈ JHfr X la w u (a + 1 - Finsupp.degree β) := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨i, rfl⟩ := hr
        intro m hm β
        exact gen i m hm β
      | zero =>
        intro m _ β
        rw [zero_smul, H_zero_right]
        exact Submodule.zero_mem _
      | add r r' _ _ h h' =>
        intro m hm β
        rw [add_smul, H_add]
        exact Submodule.add_mem _ (h m hm β) (h' m hm β)
      | smul c r _ h =>
        intro m hm β
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact h _ ((JHs X la w u a).smul_mem c hm) β
    revert β
    refine Submodule.smul_induction_on (p := fun x => ∀ β : Idx D j N →₀ ℕ,
      H X la w β x ∈ JHfr X la w u (a + 1 - Finsupp.degree β)) hx' key ?_
    intro y z hy hz β
    rw [H_add]
    exact Submodule.add_mem _ (hy β) (hz β)
end PI.HJP
