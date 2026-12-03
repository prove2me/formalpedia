-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.thet_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:53:39.920659+00:00
-- url     : https://prove2.me/submissions/200a2d81-8bb0-4ae2-881c-5c3f329b666c

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_70.hex_21.Thm_Formalism_MainNotions_N_KTate_thet_mk
import Theorems.hex_f4.hex_81.Thm_Formalism_MainNotions_N_KTate_div_L
import Theorems.hex_02.hex_a9.Thm_Formalism_MainNotions_N_KTate_bound_fin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_21.hex_5f.Thm_Formalism_MainNotions_N_KBKa_mk_smul
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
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
  [IsTopologicalRing LL] [IsFractionRing OL LL] [CompactSpace G]
include hσ hb hc
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (hι : Function.Bijective ι) (hO : IsOpen (Set.range (algebraMap OL LL)))
    (hinj : Function.Injective iL) :
    IsLocalizedModule (nonZeroDivisors O) (thet e PD iL ρ ι ρL hiL) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs : algebraMap O (FractionRing O) (s : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    constructor
    · intro q1 q2 h
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        ← algebraMap_smul (FractionRing O) (s : O) q1, ← algebraMap_smul (FractionRing O) (s : O) q2] at h
      exact smul_right_injective _ hs h
    · intro q
      refine ⟨(algebraMap O (FractionRing O) (s : O))⁻¹ • q, ?_⟩
      rw [Module.algebraMap_end_apply, ← algebraMap_smul (FractionRing O) (s : O), smul_smul,
        mul_inv_cancel₀ hs, one_smul]
  surj q := by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs, p, hp⟩ := bound_fin e PD σ hσ bV bL iL hb ρ ι hc ρL hiL (Qp := Qp) hι.2 hO c
    have hcoc : ∀ γ δ, (c : Γ → V) (γ * δ) = (c : Γ → V) γ + ρ γ ((c : Γ → V) δ) := by
      intro γ δ
      obtain ⟨g, rfl⟩ := hι.2 γ
      obtain ⟨h, rfl⟩ := hι.2 δ
      have h1 := c.2.1.2 g h
      rw [← map_mul]
      exact h1
    have hpz : p ∈ coZ1s ρL := fun γ δ => hinj (by rw [map_add, hiL, hp, hp, hp, hcoc, smul_add, map_smul])
    have hpf : p ∈ KFin.finPreG iL (finZ e PD ρ ι) := by
      show (fun γ => iL (p γ)) ∈ finZ e PD ρ ι
      have h1 : (fun γ => iL (p γ)) = s • (c : Γ → V) := funext hp
      rw [h1]
      exact ((finZ e PD ρ ι).restrictScalars O).smul_mem s c.2
    let z : ↥(PF e PD iL ρ ι ρL) := ⟨⟨p, hpz⟩, hpf⟩
    refine ⟨(⟨hF e PD iL ρ ι ρL z, (F_eq e PD iL ρ ι ρL).symm ▸ LinearMap.mem_range_self _ z⟩,
      ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩), ?_⟩
    show (s : O) • (Submodule.Quotient.mk c : QF e PD ρ ι) = _
    rw [thet_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (funext fun γ => (hp γ).symm)
  exists_of_eq {z1 z2} h := by
    have hz : ((z1 - z2 : ↥(KFin.FfG ρL iL (finZ e PD ρ ι))) : H1z ρL) ∈ LinearMap.range (hF e PD iL ρ ι ρL) := by
      rw [← F_eq e PD iL ρ ι ρL]
      exact (z1 - z2).2
    obtain ⟨p, hp⟩ := hz
    have h1 : thet e PD iL ρ ι ρL hiL (z1 - z2) = thet0 e PD iL ρ ι ρL p := by
      have h2 : z1 - z2 = ⟨hF e PD iL ρ ι ρL p, (F_eq e PD iL ρ ι ρL).symm ▸ LinearMap.mem_range_self _ p⟩ :=
        Subtype.ext hp.symm
      rw [h2, thet_mk]
    have h0 : thet0 e PD iL ρ ι ρL p = 0 := by rw [← h1, map_sub, h, sub_self]
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨s, hs, m, hm⟩ := div_L bV bL iL hb v
    refine ⟨⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩, ?_⟩
    rw [← sub_eq_zero, ← smul_sub]
    show (s : O) • (z1 - z2) = 0
    apply Subtype.ext
    show (s : O) • ((z1 - z2 : ↥(KFin.FfG ρL iL (finZ e PD ρ ι))) : H1z ρL) = 0
    rw [← hp]
    show (s : O) • (Submodule.Quotient.mk (p : coZ1s ρL) : H1z ρL) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨m, funext fun γ => hinj ?_⟩
    show iL (ρL γ m - m) = iL ((s : O) • ((p : coZ1s ρL) : Γ → L) γ)
    rw [map_sub, hiL, hm, map_smul, map_smul, ← smul_sub]
    congr 1
    exact congrFun hv γ
end Formalism.MainNotions.N.KTate
