-- Prove2me | solution 1 for GlobalTheory.TopSteps.StdAdm.admissible_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:31:34.901491+00:00
-- url     : https://prove2.me/submissions/11d0f64a-d984-4ecf-81b9-27b75cea2ec8

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Theorems.hex_11.hex_f3.Thm_GlobalTheory_AdmLoc_Full_sumFull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O}
namespace GlobalTheory.TopSteps.StdAdm
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [CharZero LL] {t : ℕ}
    {Ut : ZMod n → Multiset ℤ} {T : LocLat G Qp LL O} (hT : Full PD emb Γ t Ut T) {M : Type}
    [AddCommGroup M] [Module O M] [Finite M] (π : Representation O G M) (p : ↥T.L.T →ₗ[O] M)
    (hp : Function.Surjective p) (hg : ∀ g x, p (latRep T.L g x) = π g (p x)) : Admissible PD emb Γ t Ut π := by
  refine ⟨‹_›, 1, T, hT.sumFull, kerLattice T π p hg, p, ?_, hp, hg, fun x => ⟨fun h => ⟨x, h, rfl⟩, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro ⟨y, hy, hxy⟩
    obtain rfl : y = x := Subtype.ext hxy
    exact hy
end GlobalTheory.TopSteps.StdAdm
