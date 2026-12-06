-- Prove2me | solution 1 for UpperTheory.WildA.cmbJet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:16:20.05329+00:00
-- url     : https://prove2.me/submissions/9aa1c3be-c8d2-449f-8d21-96a2d34f22d9

import Mathlib
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_4b.hex_3d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbJet
import Theorems.hex_38.hex_55.Thm_GlobalTheory_NormSum_KernelAt_Cmb_out
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_NormSum_Term_Bd_coe
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_NormSum_Term_Bd_sum
import Theorems.hex_01.hex_0b.Thm_GlobalTheory_NormSum_Term_bd_applyAt0
import Theorems.hex_10.hex_30.Thm_GlobalTheory_NormSum_Term_bd_coord
import Theorems.hex_ec.hex_05.Thm_GlobalTheory_NormSum_Term_contDiff_U_pullB
import Theorems.hex_66.hex_da.Thm_GlobalTheory_NormSum_Term_differentiable_evenTheta
import Theorems.hex_fd.hex_42.Thm_GlobalTheory_NormSum_Term_iteratedFDeriv_comb
import Theorems.hex_c6.hex_07.Thm_GlobalTheory_NormSum_Term_norm_natCast_inv
import Theorems.hex_73.hex_05.Thm_GlobalTheory_NormSum_Term_rpow_collect
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_T_jets_torsion_translates_cm_theta_product
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory.NormSum.Term
theorem solution :
    ∀ (D : D7), Inp D → ∀ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl → ∀ (cc : Ideal (𝓞 D.host.K)), cc = ⊤ → ∀ (δ t0 : ℂ), Crv D cc δ →
      GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a b r : ℕ) (l : ℕ) [Fact l.Prime] (lam : Qbar →+* ℂ_[l])
      (β : Fin r → Matrix (Fin b) (Fin a) D.host.E), OnB D β → LocBasis D l (YYl D (stdL D a) (stdL D b)) β →
      ∀ (n : ℕ), 0 < n → (l ∣ n → SplitIn D l) → ∀ (C : ℝ), 0 ≤ C → ∀ G : VC D a b → ℂ,
      KernelAt.Cmb D (tor0 D cc δ) lam (LaB D (tor0 D cc δ) β) (pullB D (tor0 D cc δ) β (GL3Theta.th0 (lamOf D cc δ) t0)) n C G →
      ∀ mon : GL3Theta.Idx D a b →₀ ℕ,
        Term.Bd lam (C * (l : ℝ) ^ ((mon.degree : ℝ) * (dl l + (if l = D.host.d then 1 / 4 else 0) + (padicValNat l n : ℝ))))
          (GL3Theta.applyAt0 D (MvPolynomial.monomial mon 1) G) := by
  intro D hI S dl hL cc hcc δ t0 hC ht a b r l _ lam β hb hloc n hn hsp C hC0 G hG mon
  subst hcc
  obtain ⟨k, c, s, hs, hr, hF⟩ := hG.out
  have hp : l.Prime := Fact.out
  have hp0 : (0 : ℝ) < l := by exact_mod_cast hp.pos
  have hN := norm_natCast_inv l hn.ne'
  have he0 : 0 ≤ (if l = D.host.d then (l : ℝ) ^ (((mon.degree : ℕ) : ℝ) / 4) else 1) := by
    split_ifs <;> positivity
  have hmon : (MvPolynomial.monomial mon 1 : MvPolynomial (GL3Theta.Idx D a b) ℂ) =
      MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.monomial mon 1) := by
    rw [MvPolynomial.map_monomial, map_one (Int.castRingHom ℂ)]
  have hcol := rpow_collect hp0 (l = D.host.d) mon.degree 0 (dl l) (padicValNat l n : ℝ)
  rw [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at hcol
  rw [← hcol, mul_left_comm, hmon, hF]
  refine bd_applyAt0 (lam := lam) D (by positivity) _ _
    (MvPolynomial.isHomogeneous_monomial _ rfl) fun f => ?_
  refine bd_coord D (by positivity) (by positivity) (tor0 D ⊤ δ) (fun _ _ => rfl)
    (YYl D (stdL D a) (stdL D b)) (hL.2.2.2.2 l lam a b) _ (fun y hy => ?_) f
  rw [iteratedFDeriv_comb _ (fun i => (c i : ℂ))
    (fun i => U D (tor0 D ⊤ δ) (s i) (pullB D (tor0 D ⊤ δ) β (GL3Theta.th0 (lamOf D ⊤ δ) t0))) fun i =>
    contDiff_U_pullB D _ β _ (differentiable_evenTheta D ⊤ δ t0 hC) (s i) _]
  refine Bd.sum (by positivity) _ _ fun i _ => ?_
  refine (Bd.coe (hr i)).mul ?_
  have := GlobalTheory.T.jets_torsion_translates_cm_theta_product D hI l lam ⊤ δ hC (by simp) t0 ht a b _ β hb hloc (s i) n
    hn (hs i) hsp _ y hy
  rw [hN] at this
  exact this
