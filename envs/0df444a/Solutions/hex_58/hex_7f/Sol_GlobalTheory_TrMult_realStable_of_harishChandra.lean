-- Prove2me | solution 1 for GlobalTheory.TrMult.realStable_of_harishChandra
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:15.378303+00:00
-- url     : https://prove2.me/submissions/7b5f56c9-fc90-4038-93d6-ee9e84658f74

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_f9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularSemisimpleTorusEllipticElementRealPlaceStatement
import Definitions.hex_0c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerTorusEllipticElementRealPlaceStatement
import Definitions.hex_a9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoefficientRegularCharacterStatement
import Definitions.hex_9b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRealPlaceTorusClassesSignVectorsStatement
import Definitions.hex_0f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDiscreteSeriesCharacterEqWeylCharacterStatement
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharacters
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_cxRoots_spec
import Theorems.hex_bb.hex_b8.Thm_GlobalTheory_Orb_HasOrbInt_orbInt_eq
import Theorems.hex_84.hex_ad.Thm_GlobalTheory_T_centralizer_torusEllipticElement_realPlace
import Theorems.hex_0d.hex_1b.Thm_GlobalTheory_T_compactRealPlace_torusClasses_signVectors
import Theorems.hex_00.hex_66.Thm_GlobalTheory_T_finsum_discreteSeriesCharacter_eq_weylCharacter
import Theorems.hex_99.hex_bc.Thm_GlobalTheory_T_isRegularSemisimple_torusEllipticElement_realPlace
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_T_pseudo_coefficient_regular_character
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
open GlobalTheory GlobalTheory.TrMult
set_option maxHeartbeats 1000000
theorem solution (hHC : HarishChandraCharacters) : RealStable := by
  intro D V lam S M μa fa hodd hlam hM hμa hfa P ρ dt hdt
  have hf := hfa ρ
  have := (M.ds ρ).1
  have := hμa (placeOf D ρ)
  have hl : Formalism.QuantumDeterminants.IsHCParam (M.lam ρ) := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨fun a b hab => ?_, fun a => ⟨lam ρ a - k, ?_⟩⟩
    · rw [hM, hM]; exact_mod_cast hlam ρ hab
    · rw [hM, hk]; push_cast; ring
  rw [Phi, PhiReal]
  split_ifs with hc
  · obtain ⟨hfin, y, θ, hbij, hexp, hconj⟩ := GlobalTheory.T.compactRealPlace_torusClasses_signVectors V M ρ P hc
    have hval : ∀ q : XSet P (placeOf D ρ).Completion V.gram, orbCls (J := V.gram) (μa (placeOf D ρ)) dt (fa (placeOf D ρ)) q =
        conj (dsChar (M.ε ρ) (M.lam ρ) (θ q)) / (dt.real univ : ℂ) := by
      intro q
      obtain ⟨hH, hR, hvol, hcpt⟩ := GlobalTheory.T.centralizer_torusEllipticElement_realPlace V P ρ dt q.2.choose_spec.choose_spec.2
      obtain ⟨g, hg⟩ := hconj q
      have := GlobalTheory.T.pseudo_coefficient_regular_character hHC.2.1 M ρ (μa (placeOf D ρ)) (fa (placeOf D ρ)) hl hf _
        (GlobalTheory.T.isRegularSemisimple_torusEllipticElement_realPlace V P ρ q.2.choose_spec.choose_spec.2) (hcpt.2 hc) g (θ q) hg (centMeas _ dt)
      rw [orbCls, this.orbInt_eq, hvol]
    have : Finite (XSet P (placeOf D ρ).Completion V.gram) := hfin.to_subtype
    have hlam' : M.lam ρ = fun a => ((lam ρ a : ℤ) : ℝ) := funext (hM ρ)
    have hinj : Function.Injective (cxRoots (embOverOf D ρ).1 P) := by
      have := P.2.2.1.separable.map (f := (embOverOf D ρ).1)
      rw [cxRoots_spec] at this
      exact Polynomial.separable_prod_X_sub_C_iff.1 this
    have h2 := GlobalTheory.T.finsum_discreteSeriesCharacter_eq_weylCharacter V.rank (M.ε ρ) (lam ρ) (cxRoots (embOverOf D ρ).1 P) _ y θ hodd hinj hbij hexp
    rw [finsum_congr hval, hlam', ← h2]
    have := Fintype.ofFinite (XSet P (placeOf D ρ).Completion V.gram)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div]
  · refine (finsum_congr fun q => ?_).trans finsum_zero
    obtain ⟨hH, hR, hvol, hcpt⟩ := GlobalTheory.T.centralizer_torusEllipticElement_realPlace V P ρ dt q.2.choose_spec.choose_spec.2
    exact (hf.orb_noncompact _ (GlobalTheory.T.isRegularSemisimple_torusEllipticElement_realPlace V P ρ q.2.choose_spec.choose_spec.2) (mt hcpt.1 hc) _).orbInt_eq
