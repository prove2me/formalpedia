-- Prove2me | solution 1 for GlobalTheory.HubLoc.mu_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:05.763377+00:00
-- url     : https://prove2.me/submissions/ea52aa68-e7c4-4e44-9375-55368ecb154a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_f9.hex_9c.Thm_GlobalTheory_HubLoc_mu_mul
import Theorems.hex_a2.hex_f1.Thm_GlobalTheory_HubLoc_mu_add
import Theorems.hex_a3.hex_6c.Thm_GlobalTheory_HubLoc_mu_alg
import Theorems.hex_80.hex_58.Thm_GlobalTheory_HubLoc_mu_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Polynomial
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
local notation "μ" => mulVdR (Qp := Qp) (K := K) (BdR := BdR) (V := V) (LL := LL)
namespace GlobalTheory.HubLoc
theorem _root_.solution (c : K) (p : Qp[X]) (x : V ⊗[Qp] BdR) :
    aeval (μ c) (p.map (algebraMap Qp LL)) x = μ (aeval c p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq, map_add, mu_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, mu_mul, mu_alg, mu_pow, Module.End.mul_apply,
      Module.algebraMap_end_apply]
end GlobalTheory.HubLoc
