-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.thet_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:48:42.144231+00:00
-- url     : https://prove2.me/submissions/342779ed-c631-4d23-be91-4d8326e47655

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_48.hex_1c.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyApp_F_eq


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
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {OL : Type} [CommRing OL] [IsDomain OL] [Algebra OL LL] {Qp : Type} [Field Qp]
  [Algebra Qp LL]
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
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (p : ↥(PF e PD iL ρ ι ρL)) :
    thet e PD iL ρ ι ρL hiL ⟨hF e PD iL ρ ι ρL p, (F_eq e PD iL ρ ι ρL).symm ▸ LinearMap.mem_range_self _ p⟩ =
      thet0 e PD iL ρ ι ρL p := by
  have h1 : LinearEquiv.ofEq _ _ (F_eq e PD iL ρ ι ρL)
      ⟨hF e PD iL ρ ι ρL p, (F_eq e PD iL ρ ι ρL).symm ▸ LinearMap.mem_range_self _ p⟩ =
      ⟨hF e PD iL ρ ι ρL p, LinearMap.mem_range_self _ p⟩ := Subtype.ext rfl
  show ((LinearMap.ker (hF e PD iL ρ ι ρL)).liftQ (thet0 e PD iL ρ ι ρL) (ker_le e PD iL ρ ι ρL hiL))
      ((hF e PD iL ρ ι ρL).quotKerEquivRange.symm (LinearEquiv.ofEq _ _ (F_eq e PD iL ρ ι ρL)
        ⟨hF e PD iL ρ ι ρL p, (F_eq e PD iL ρ ι ρL).symm ▸ LinearMap.mem_range_self _ p⟩)) = _
  rw [h1, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl
end Formalism.MainNotions.N.KTate
