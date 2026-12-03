-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.mem_integral_span_iff_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:50:20.019337+00:00
-- url     : https://prove2.me/submissions/ce0b2941-bfbc-4a04-9204-0397fd096d84

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_4c.hex_1e.Thm_Formalism_MainNotions_N_KTate_bA_coord
import Theorems.hex_fb.hex_24.Thm_Formalism_MainNotions_N_KTate_coord_iL
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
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
include hσ hb
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (x : TrV e V) :
    x ∈ T0 (grepV e OL (Qp := Qp) ρ ι hc) (bA e (OL := OL) (Qp := Qp) bV ρ ι hc) ↔ ∃ m : L, tr e (iL m) = x := by
  constructor
  · intro hx
    choose o ho using hx
    refine ⟨∑ j, σ.symm (o j) • bL j, ?_⟩
    show iL (∑ j, σ.symm (o j) • bL j) = (x : V)
    conv_rhs => rw [← bV.sum_equivFun (x : V)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hb, ← algebraMap_smul (FractionRing O) (σ.symm (o j)) (bV j)]
    congr 1
    apply e.injective
    have h1 : algebraMap OL LL (o j) = e (bV.equivFun (show V from x) j) :=
      (ho j).trans (bA_coord e (OL := OL) (Qp := Qp) bV ρ ι hc x j)
    rw [← hσ, RingEquiv.apply_symm_apply, h1]
  · rintro ⟨m, rfl⟩ j
    refine ⟨σ (bL.equivFun m j), ?_⟩
    rw [hσ, ← coord_iL e σ hσ bV bL iL hb]
    exact (bA_coord e (OL := OL) (Qp := Qp) bV ρ ι hc _ j).symm
end Formalism.MainNotions.N.KTate
