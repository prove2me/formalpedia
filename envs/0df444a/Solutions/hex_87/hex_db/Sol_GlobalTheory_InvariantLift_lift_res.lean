-- Prove2me | solution 1 for GlobalTheory.InvariantLift.lift_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:37:13.337588+00:00
-- url     : https://prove2.me/submissions/958a79e6-af30-40f3-8924-f36c03c6db2a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
variable {R F LL O G H : Type} [CommRing R] [Field F] [Field LL] [CommRing O] [Algebra R F]
  [Algebra F LL] [Algebra O LL] [TopologicalSpace LL] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [TopologicalSpace F] [IsTopologicalRing LL]
  [IsModuleTopology F LL] [FiniteDimensional F LL]
  {K₀ K K₀' K' : Type} [Field K₀] [Field K] [Field K₀'] [Field K']
  [Algebra F K₀] [Algebra F K] [Algebra K₀ K] [IsScalarTower F K₀ K]
  [Algebra F K₀'] [Algebra F K'] [Algebra K₀' K'] [IsScalarTower F K₀' K']
  {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra F B] [Algebra F BdR]
  [Algebra K₀ B] [IsScalarTower F K₀ B] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower F K BdR]
  [IsScalarTower K₀ K BdR] [IsScalarTower F K₀ BdR]
  [Algebra K₀' B] [IsScalarTower F K₀' B] [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower F K' BdR]
  [IsScalarTower K₀' K' BdR] [IsScalarTower F K₀' BdR]
namespace GlobalTheory.InvariantLift
theorem _root_.solution (PD' : PeriodData H F K₀' K' B BdR)
    (f : H →* G) (hf : Continuous f) (T : LocLat G F LL O)
    (hO : GoodO (Qp := F) F R) (ht : TateFilteredInvariants PD') (hdR : IsDR PD' (resRep R f hf T).ρ) (a e : ℤ) :
    ∀ y ∈ LinearMap.range (LinearMap.lTensor T.V ((PD'.Fil a).restrictScalars F).subtype),
      (∀ g : H, TensorProduct.map ((T.ρ (f g)).restrictScalars F)
          ((PD'.actdR g).toLinearMap.restrictScalars F) y - y ∈
        LinearMap.range (LinearMap.lTensor T.V ((PD'.Fil e).restrictScalars F).subtype)) →
      ∃ w, (∀ g : H, TensorProduct.map ((T.ρ (f g)).restrictScalars F)
          ((PD'.actdR g).toLinearMap.restrictScalars F) w = w) ∧
        w ∈ LinearMap.range (LinearMap.lTensor T.V ((PD'.Fil a).restrictScalars F).subtype) ∧
        y - w ∈ LinearMap.range (LinearMap.lTensor T.V ((PD'.Fil e).restrictScalars F).subtype) := by
  intro y hy hG
  obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := ht F R hO (resRep R f hf T) hdR a e y hy hG
  refine ⟨w, fun g => ?_, hw2, hw3⟩
  have h1 := (Submodule.mem_iInf _).mp hw1 g
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h1
  exact h1
end GlobalTheory.InvariantLift
