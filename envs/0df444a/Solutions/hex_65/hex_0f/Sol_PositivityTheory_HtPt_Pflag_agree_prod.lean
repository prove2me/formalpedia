-- Prove2me | solution 1 for PositivityTheory.HtPt.Pflag.agree_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:07:56.712698+00:00
-- url     : https://prove2.me/submissions/6a2a6ce1-bce0-4610-bb3b-2867d199fac1

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_98.hex_8d.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_TrivFlagKills
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_b0.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHsymmShift
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NumericalSegreClosed
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
import Definitions.hex_b4.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagInd
import Theorems.hex_79.hex_c0.Thm_PositivityTheory_HtPt_Pflag_agree_mul
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_1c.hex_01.Thm_PositivityTheory_HtPt_Pflag_isHomogeneous_hsymm_real
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.HtPt.Pflag
section
variable (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
  [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F))
private theorem genNum_eq_sum_of_support_subset {N : ℕ} (b : Fin N → K → ℤ) (P : MvPolynomial (Fin N) ℝ)
    (Q : List (K → ℤ)) (s : Finset (Fin N →₀ ℕ)) (hs : P.support ⊆ s) :
    genNum F V b P Q = ∑ μ ∈ s, P.coeff μ * (intNumL F V (classList b μ ++ Q) : ℝ) := by
  unfold genNum
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]
private theorem genNum_monomial {N : ℕ} (b : Fin N → K → ℤ) (m : Fin N →₀ ℕ) (c : ℝ)
    (Q : List (K → ℤ)) : genNum F V b (monomial m c) Q = c * intNumL F V (classList b m ++ Q) := by
  classical
  rw [genNum_eq_sum_of_support_subset F K ι V b (monomial m c) Q {m} support_monomial_subset]
  simp
end
end PositivityTheory.HtPt.Pflag
end

set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pflag
variable (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
  [∀ k, Fintype (ι k)] (V : Ideal (MRing ι F))
namespace PositivityTheory.HtPt.Pflag
theorem _root_.solution {N : ℕ} (e : ℕ) (b u : Fin N → K → ℤ)
    (ah : ∀ (a : ℕ) (Q : List (K → ℤ)), a + Q.length = e →
      genNum F V b (hsymm (Fin N) ℝ a) Q = genNum F V u (hsymm (Fin N) ℝ a) Q)
    (t : Multiset ℕ) :
    ((t.map (hsymm (Fin N) ℝ)).prod).IsHomogeneous t.sum ∧
      ∀ Q : List (K → ℤ), t.sum + Q.length = e →
        genNum F V b (t.map (hsymm (Fin N) ℝ)).prod Q =
          genNum F V u (t.map (hsymm (Fin N) ℝ)).prod Q := by
  classical
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨by simpa using isHomogeneous_one (Fin N) ℝ, fun Q _ => ?_⟩
    have h1 : (1 : MvPolynomial (Fin N) ℝ) = monomial 0 1 := by
      rw [← C_1, C_apply]
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [h1, genNum_monomial, genNum_monomial]
    simp [classList]
  | cons a t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨(isHomogeneous_hsymm_real N a).mul ih1, fun Q hQ => ?_⟩
    exact agree_mul F K ι V e b u _ _ a t.sum (isHomogeneous_hsymm_real N a) ih1
      (fun Q hQ => ah a Q hQ) ih2 Q hQ
end PositivityTheory.HtPt.Pflag
