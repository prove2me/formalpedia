-- Prove2me | solution 1 for PositivityTheory.HtPt.Pflag.agree_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:52:13.258183+00:00
-- url     : https://prove2.me/submissions/d5ae5ff1-eb21-4448-975b-fec077926e4e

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
import Theorems.hex_c6.hex_eb.Thm_PositivityTheory_HtPt_Pflag_swap_num
import Theorems.hex_27.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Num_intNumL_perm_of_perm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_74.hex_8b.Thm_PositivityTheory_HtPt_Pflag_length_classList_of_hom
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
private theorem genNum_add {N : ℕ} (b : Fin N → K → ℤ) (P P' : MvPolynomial (Fin N) ℝ)
    (Q : List (K → ℤ)) : genNum F V b (P + P') Q = genNum F V b P Q + genNum F V b P' Q := by
  classical
  rw [genNum_eq_sum_of_support_subset F K ι V b (P + P') Q (P.support ∪ P'.support) support_add,
    genNum_eq_sum_of_support_subset F K ι V b P Q (P.support ∪ P'.support) Finset.subset_union_left,
    genNum_eq_sum_of_support_subset F K ι V b P' Q (P.support ∪ P'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_add, add_mul]
private theorem genNum_monomial {N : ℕ} (b : Fin N → K → ℤ) (m : Fin N →₀ ℕ) (c : ℝ)
    (Q : List (K → ℤ)) : genNum F V b (monomial m c) Q = c * intNumL F V (classList b m ++ Q) := by
  classical
  rw [genNum_eq_sum_of_support_subset F K ι V b (monomial m c) Q {m} support_monomial_subset]
  simp
private theorem genNum_mul {N : ℕ} (b : Fin N → K → ℤ) (G H : MvPolynomial (Fin N) ℝ)
    (Q : List (K → ℤ)) :
    genNum F V b (G * H) Q = ∑ μ ∈ G.support, G.coeff μ * genNum F V b H (classList b μ ++ Q) := by
  classical
  let L : MvPolynomial (Fin N) ℝ →+ ℝ :=
    { toFun := fun P => genNum F V b P Q
      map_zero' := by simp [genNum]
      map_add' := fun P P' => genNum_add F K ι V b P P' Q }
  have hL : ∀ P, genNum F V b P Q = L P := fun _ => rfl
  have hG : G * H = ∑ μ ∈ G.support, ∑ ν ∈ H.support,
      monomial μ (G.coeff μ) * monomial ν (H.coeff ν) := by
    conv_lhs => rw [G.as_sum, H.as_sum]
    rw [Finset.sum_mul_sum]
  rw [hG, hL, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_sum]
  unfold genNum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hp : (classList b (μ + ν)).Perm (classList b ν ++ classList b μ) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
    simp [classList, Finsupp.toMultiset_add, add_comm]
  have e1 : L (monomial μ (G.coeff μ) * monomial ν (H.coeff ν)) =
      G.coeff μ * H.coeff ν * intNumL F V (classList b (μ + ν) ++ Q) := by
    rw [← hL, monomial_mul, genNum_monomial]
  rw [e1, intNumL_perm_of_perm F K ι V _ (classList b ν ++ (classList b μ ++ Q))
    ((hp.append_right Q).trans (List.Perm.of_eq (List.append_assoc _ _ _)))]
  ring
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
theorem _root_.solution {N : ℕ} (e : ℕ) (b u : Fin N → K → ℤ) (G H : MvPolynomial (Fin N) ℝ) (m n : ℕ)
    (hG : G.IsHomogeneous m) (hH : H.IsHomogeneous n)
    (aG : ∀ Q : List (K → ℤ), m + Q.length = e → genNum F V b G Q = genNum F V u G Q)
    (aH : ∀ Q : List (K → ℤ), n + Q.length = e → genNum F V b H Q = genNum F V u H Q)
    (Q : List (K → ℤ)) (hQ : m + n + Q.length = e) :
    genNum F V b (G * H) Q = genNum F V u (G * H) Q := by
  classical
  calc genNum F V b (G * H) Q
      = ∑ μ ∈ G.support, G.coeff μ * genNum F V b H (classList b μ ++ Q) :=
        genNum_mul F K ι V b G H Q
    _ = ∑ μ ∈ G.support, G.coeff μ * genNum F V u H (classList b μ ++ Q) := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [aH]
        rw [List.length_append, length_classList_of_hom b hG hμ]
        omega
    _ = ∑ ν ∈ H.support, H.coeff ν * genNum F V b G (classList u ν ++ Q) :=
        swap_num F K ι V b u G H Q
    _ = ∑ ν ∈ H.support, H.coeff ν * genNum F V u G (classList u ν ++ Q) := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        rw [aG]
        rw [List.length_append, length_classList_of_hom u hH hν]
        omega
    _ = genNum F V u (G * H) Q := by
        rw [mul_comm G H, genNum_mul]
end PositivityTheory.HtPt.Pflag
