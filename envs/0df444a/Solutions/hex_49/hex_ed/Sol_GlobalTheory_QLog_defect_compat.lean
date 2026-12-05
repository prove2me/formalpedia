-- Prove2me | solution 1 for GlobalTheory.QLog.defect_compat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:27.587359+00:00
-- url     : https://prove2.me/submissions/9a902f64-90bc-4748-b18e-bee8119c7521

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoboundaryRepresentativeCocycleRulesStatement
import Definitions.hex_72.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealOfPowerSeriesIffImageStatement
import Definitions.hex_a9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvSubstNatMultiplePrimePowConstantStatement
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefectCompat
import Theorems.hex_d0.hex_47.Thm_GlobalTheory_QLog_isLift_id_of_isLaw
import Theorems.hex_13.hex_e3.Thm_GlobalTheory_QLogDefect_main
import Theorems.hex_fa.hex_b1.Thm_GlobalTheory_T_coeffsInIdealOfPowerSeries_iff_image
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_QLog_map_inj_of_inj
import Theorems.hex_6c.hex_72.Thm_GlobalTheory_T_map_coboundary_swap_pullback_commute
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_QLog_ChartMul_ev_subst_nmul
import Theorems.hex_2f.hex_5b.Thm_GlobalTheory_T_ev_res_counit_compat
import Theorems.hex_fc.hex_12.Thm_GlobalTheory_T_formalGroupLaw_points_commMonoid_subst_hom
import Theorems.hex_e4.hex_11.Thm_GlobalTheory_NMul_nmul_const


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog

namespace QLogCompatibility

variable {R : Type} [CommRing R] {d : ℕ}

private theorem nmul_zero' (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) :
    nmul μ 0 = fun _ => 0 := rfl

private theorem nmul_succ' (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (n : ℕ) :
    nmul μ (n + 1) = op μ (nmul μ n) (fun i => X i) := by
  unfold nmul
  rw [Function.iterate_succ_apply']


private theorem nmul_add (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : IsLaw μ) (m n : ℕ) :
    nmul μ (m + n) = op μ (nmul μ m) (nmul μ n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, nmul_zero']
    exact ((GlobalTheory.T.formalGroupLaw_points_commMonoid_subst_hom R d μ hμ (Fin d) (nmul μ m) (fun _ => 0) (fun _ => 0)
      (GlobalTheory.NMul.nmul_const μ hμ m) (fun _ => map_zero _) (fun _ => map_zero _)).2.2.2.1).symm
  | succ n ih =>
    rw [← Nat.add_assoc, nmul_succ', ih, nmul_succ']
    exact (GlobalTheory.T.formalGroupLaw_points_commMonoid_subst_hom R d μ hμ (Fin d) (nmul μ m) (nmul μ n) (fun i => X i)
      (GlobalTheory.NMul.nmul_const μ hμ m) (GlobalTheory.NMul.nmul_const μ hμ n) (fun i => constantCoeff_X i)).2.1


private theorem nmul_mul (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : IsLaw μ) (m n : ℕ) :
    ∀ i, nmul μ (m * n) i = subst (nmul μ n) (nmul μ m i) := by
  have ha : HasSubst (nmul μ n) := hasSubst_of_constantCoeff_zero (GlobalTheory.NMul.nmul_const μ hμ n)
  induction m with
  | zero =>
    intro i
    rw [Nat.zero_mul, nmul_zero']
    exact (map_zero (substAlgHom (R := R) ha)).symm.trans (by rw [coe_substAlgHom])
  | succ m ih =>
    intro i
    rw [Nat.succ_mul, nmul_add μ hμ, nmul_succ']
    rw [(GlobalTheory.T.formalGroupLaw_points_commMonoid_subst_hom R d μ hμ (Fin d) (nmul μ m) (fun i => X i) (fun _ => 0)
      (GlobalTheory.NMul.nmul_const μ hμ m) (fun i => constantCoeff_X i) (fun _ => map_zero _)).2.2.2.2
      (Fin d) (nmul μ n) (GlobalTheory.NMul.nmul_const μ hμ n) i]
    have e1 : (fun j => subst (nmul μ n) (nmul μ m j)) = nmul μ (m * n) := funext fun j => (ih j).symm
    have e2 : (fun j => subst (nmul μ n) ((X j : MvPowerSeries (Fin d) R))) = nmul μ n :=
      funext fun j => subst_X ha j
    rw [e1, e2]


end QLogCompatibility

open QLogCompatibility

theorem solution : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (f : MvPowerSeries (Fin d) E), QL c.μ ⊤ f → (∀ n, ∃ s : MvPowerSeries (Fin d) O, map (algebraMap O E) s = defect c.μ n f ∧ constantCoeff s = 0) ∧ ∀ (n : ℕ) (s s' : MvPowerSeries (Fin d) O), map (algebraMap O E) s = defect c.μ (p ^ n) f → map (algebraMap O E) s' = defect c.μ (p ^ (n + 1)) f → ∃ z, c.ev (n + 1) s' = G.mulP n (c.ev n s) + (p : O) ^ n • z := by
  intro p _ O E _ _ _ hF G d c f hf
  have hD := QLogDefect.main p O O E (RingHom.id O) hF d c.μ (isLift_id_of_isLaw c.isLaw) ⊤ f hf
  have hex : ∀ n, ∃ s : MvPowerSeries (Fin d) O,
      map (algebraMap O E) s = defect c.μ n f ∧ constantCoeff s = 0 := fun n => by
    obtain ⟨s, -, hs⟩ := (T.coeffsInIdealOfPowerSeries_iff_image O E (Fin d) ⊤ _).1.1 (hD n).1
    refine ⟨s, hs, hF.inj ?_⟩
    have h0 : ∀ i, constantCoeff (up E (nmul c.μ n) i) = 0 := fun i => by
      simp [up, (hD n).2 i]
    rw [← constantCoeff_map, hs, map_zero, defect, map_sub,
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0 hf.1]
    simp [hf.1]
  refine ⟨hex, fun n s s' hs hs' => ?_⟩
  obtain ⟨s₁, hs₁, -⟩ := hex p
  let ι := algebraMap O E
  have hmap (k : ℕ) (g : MvPowerSeries (Fin d) O) :
      map ι (subst (nmul c.μ k) g) = subst (up E (nmul c.μ k)) (map ι g) :=
    ((T.map_coboundary_swap_pullback_commute O d c.μ c.isLaw.const E ι).2.2.2.2
      (nmul c.μ k) (hD k).2).2 g
  have hsub (k : ℕ) : HasSubst (up E (nmul c.μ k)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp [up, (hD k).2 i]
  let m := p ^ n
  have hcomp : subst (up E (nmul c.μ p)) (subst (up E (nmul c.μ m)) f) =
      subst (up E (nmul c.μ (m * p))) f := by
    rw [subst_comp_subst_apply (hsub m) (hsub p)]
    congr 1
    funext i
    change subst (up E (nmul c.μ p)) (map ι (nmul c.μ m i)) = map ι (nmul c.μ (m * p) i)
    rw [nmul_mul c.μ c.isLaw m p i, hmap]
  have hd : defect c.μ (m * p) f = (m : E) • defect c.μ p f +
      subst (up E (nmul c.μ p)) (defect c.μ m f) := by
    unfold defect
    rw [subst_sub (hsub p), subst_smul (hsub p), hcomp, smul_sub, Nat.cast_mul, mul_smul]
    abel
  have hsmul : map ι ((m : O) • s₁) = (m : E) • map ι s₁ := by
    ext α
    simp [coeff_map, map_natCast]
  have h : s' = (m : O) • s₁ + subst (nmul c.μ p) s := by
    apply map_inj_of_inj (σ := Fin d) ι hF.inj
    have hu : map ι s' = defect c.μ (m * p) f := by simpa only [m, pow_succ] using hs'
    rw [hu, hd, map_add, hsmul, hmap, hs₁, hs]
  haveI := hF.complete
  have hev : c.ev (n + 1) (subst (nmul c.μ p) s) = G.mulP n (c.ev n s) := by
    rw [ChartMul.ev_subst_nmul, ← ((T.ev_res_counit_compat p O G d c n).1 s).1, mulP_res]
  refine ⟨c.ev (n + 1) s₁, ?_⟩
  rw [h, map_add, map_smul, hev]
  simpa only [m, Nat.cast_pow] using add_comm ((m : O) • c.ev (n + 1) s₁) (G.mulP n (c.ev n s))
