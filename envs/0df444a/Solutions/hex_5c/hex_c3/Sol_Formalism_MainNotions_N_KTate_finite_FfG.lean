-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.finite_FfG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:49:31.500747+00:00
-- url     : https://prove2.me/submissions/66f5e0b8-8a6b-4108-9e07-3b82483d5d06

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_12.hex_8a.Thm_Formalism_MainNotions_N_KTate_finite_compHom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [Algebra OL LL] {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  [FiniteDimensional (FractionRing O) V]
  (σ : O ≃+* OL) (hσ : ∀ c : O, algebraMap OL LL (σ c) = e (algebraMap O (FractionRing O) c))
  {n : Type} [Fintype n] (bV : Basis n (FractionRing O) V)
  {L : Type} [AddCommGroup L] [Module O L] (bL : Basis n O L) (iL : L →ₗ[O] V) (hb : ∀ j, iL (bL j) = bV j)
  (ρ : Representation O Γ V) (ι : G →* Γ) (hc : ∀ v : TrV e V, Continuous fun g => repL e ρ ι g v)
  (ρL : Representation O Γ L) (hiL : ∀ γ m, iL (ρL γ m) = ρ γ (iL m))
include hσ hb hiL
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (hι : Function.Surjective ι) (hinj : Function.Injective iL)
    (hfin : Module.Finite OL (LatticeCohomology (latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL))) :
    Module.Finite O ↥(KFin.FfG ρL iL (finZ e PD ρ ι)) := by
  set LA := latV e σ hσ bV bL iL hb (Qp := Qp) ρ ι hc ρL hiL with hLA
  letI : Module O (LatticeCohomology LA) := Module.compHom (LatticeCohomology LA) σ.toRingHom
  haveI : Module.Finite O (LatticeCohomology LA) := finite_compHom σ
  haveI : IsNoetherian O (LatticeCohomology LA) := isNoetherian_of_isNoetherianRing_of_finite O _
  set P := (KFin.finPreG iL (finZ e PD ρ ι)).comap (coZ1s ρL).subtype with hP
  set Φ := transportToH1Lattice e PD σ hσ bV bL iL hb ρ ι hc ρL hiL (Qp := Qp) with hΦ
  have hker : LinearMap.ker Φ ≤ LinearMap.ker ((Submodule.mkQ ((coB1 ρL).comap (coZ1s ρL).subtype)).comp P.subtype) := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have hp' := (Submodule.Quotient.mk_eq_zero _).mp hp
    obtain ⟨x, hxT, hx⟩ := hp'
    obtain ⟨m, rfl⟩ := exists_of_mem_latT e σ hσ bV bL iL hb x hxT
    show Submodule.Quotient.mk (p : coZ1s ρL) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨m, funext fun γ => ?_⟩
    obtain ⟨g, rfl⟩ := hι γ
    have h := congrFun hx g
    apply hinj
    show iL (ρL (ι g) m - m) = iL (((p : coZ1s ρL) : Γ → L) (ι g))
    rw [map_sub, hiL]
    exact h
  haveI : Module.Finite O (↥P ⧸ LinearMap.ker Φ) := Module.Finite.equiv (Φ.quotKerEquivRange).symm
  have hF : KFin.FfG ρL iL (finZ e PD ρ ι) =
      LinearMap.range ((LinearMap.ker Φ).liftQ ((Submodule.mkQ ((coB1 ρL).comap (coZ1s ρL).subtype)).comp P.subtype) hker) := by
    rw [Submodule.range_liftQ, LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [hF]
  infer_instance
end Formalism.MainNotions.N.KTate
