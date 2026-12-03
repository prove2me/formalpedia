-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.bka_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:49:12.646544+00:00
-- url     : https://prove2.me/submissions/74afb153-1dd9-4cff-a248-32613dc8a190

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Theorems.hex_b3.hex_40.Thm_Formalism_MainNotions_N_KBKa_cont_iff
import Theorems.hex_2c.hex_cf.Thm_Formalism_MainNotions_N_KBKa_fd_of_finK
import Theorems.hex_05.hex_09.Thm_Formalism_MainNotions_N_KBKa_finK_of_lat
import Theorems.hex_a5.hex_6d.Thm_Formalism_MainNotions_N_KBKa_mem_span_iff
import Theorems.hex_d6.hex_ff.Thm_P2M_Formalism_MainNotions_N_KBKa_finK__cf93aa32bded
import Theorems.hex_ec.hex_7a.Thm_Formalism_MainNotions_N_KBKa_isDual1
import Theorems.hex_9e.hex_10.Thm_Formalism_MainNotions_N_KBKa_coboundary_mem_finite_classes
import Theorems.hex_1f.hex_c0.Thm_Formalism_MainNotions_N_KBKa_continuous_cocycle_transport
import Theorems.hex_b1.hex_85.Thm_Formalism_MainNotions_N_KBKa_exists_cocycle_of_continuous
import Theorems.hex_05.hex_81.Thm_Formalism_MainNotions_N_KBKa_cup_iff
import Theorems.hex_b9.hex_89.Thm_Formalism_MainNotions_N_KHf_mem_finZ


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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
  [ContinuousSMul O (FractionRing O)]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {VT VT' : Type}
  [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT] [ContinuousSMul O VT]
  [Module (FractionRing O) VT] [IsScalarTower O (FractionRing O) VT]
  [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT'] [ContinuousSMul O VT']
  [Module (FractionRing O) VT'] [IsScalarTower O (FractionRing O) VT']
  (Dat : LatData O Γ VT VT')
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
  {Qp : Type} [Field Qp] [Algebra Qp LL]
  {OL : Type} [CommRing OL] [Algebra OL LL]
  {G : Type} [Group G] [TopologicalSpace G] (ι : G →* Γ)
  {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution [Module (FractionRing O) (H1 Dat.ρT)] [IsScalarTower O (FractionRing O) (H1 Dat.ρT)]
    [Module (FractionRing O) (H1 Dat.ρT')] [IsScalarTower O (FractionRing O) (H1 Dat.ρT')]
    (hbk : Formalism.MainNotions.LargeLevelLemmas.bkAAt PD LL OL) (hreal : Formalism.RepresentationBoundsCohomology.FIN.RealLat Dat) (hι : IotaHomeo ι)
    (hK : HomeoK e) (ht : TopMatch e VT) (ht' : TopMatch e VT') (hcyc : CycMatch Dat e ι PD)
    (hdr : IsDR PD (repL e Dat.ρT ι))
    (Z : Submodule (FractionRing O) (Γ → VT)) (Z' : Submodule (FractionRing O) (Γ → VT'))
    (hZ : Z = finZ e PD Dat.ρT ι) (hZ' : Z' = finZ e PD Dat.ρT' ι) (a : H1 Dat.ρT) :
    a ∈ Submodule.span (FractionRing O) (clsSet Dat.ρT Z : Set (H1 Dat.ρT)) ↔
      ∀ b ∈ Submodule.span (FractionRing O) (clsSet Dat.ρT' Z' : Set (H1 Dat.ρT')),
        ReciprocityTheory.ChartRestriction.T2.cupFG Dat a b = 0 := by
  subst hZ hZ'
  obtain ⟨h, hh⟩ := hι
  have hιc : Continuous ι := by
    rw [show (ι : G → Γ) = h from funext fun g => (hh g).symm]
    exact h.continuous
  haveI : Module.Finite (FractionRing O) VT := finK_of_lat hreal.lat
  haveI : Module.Finite (FractionRing O) VT' := finK' Dat hreal.perf
  haveI : ContinuousConstSMul (FractionRing O) VT := hreal.cs
  haveI : ContinuousConstSMul (FractionRing O) VT' := hreal.cs'
  have fdV := fd_of_finK e (V := VT)
  have fdV' := fd_of_finK e (V := VT')
  have hcA : ∀ x, Continuous fun g => repL e Dat.ρT ι g x := fun x =>
    (cont_iff e ht _).2 (hreal.contT.comp (hιc.prodMk continuous_const))
  have hcA' : ∀ x, Continuous fun g => repL e Dat.ρT' ι g x := fun x =>
    (cont_iff e ht' _).2 (Dat.contT'.comp (hιc.prodMk continuous_const))
  let A := repA (Qp := Qp) (OL := OL) Dat e ι fdV hcA
  let A' := repA' (Qp := Qp) (OL := OL) Dat e ι fdV' hcA'
  have hB : ∀ x, d0 Dat.ρT x ∈ finZ e PD Dat.ρT ι := coboundary_mem_finite_classes e ι PD Dat.ρT ht hιc hreal.contT
  have hB' : ∀ x, d0 Dat.ρT' x ∈ finZ e PD Dat.ρT' ι := coboundary_mem_finite_classes e ι PD Dat.ρT' ht' hιc Dat.contT'
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ a
  rw [mem_span_iff Dat.ρT _ hB c, mem_finZ]
  have hcZ := continuous_cocycle_transport e ι Dat.ρT ht hιc c
  have hdual := isDual1 Dat e ι PD hreal hcyc
  refine ((hbk A A' (pairLL Dat e) hdr hdual).1 _ hcZ).trans ?_
  constructor
  · intro H b hb
    obtain ⟨d, rfl⟩ := Submodule.mkQ_surjective _ b
    have hd := (mem_span_iff Dat.ρT' _ hB' d).1 hb
    exact (cup_iff Dat e ι PD hιc hK hcyc h hh c d).2 (H _ hd)
  · intro H b hb
    obtain ⟨d, hd⟩ := exists_cocycle_of_continuous e ι Dat.ρT' ht' h hh b hb.1
    have hbd : b = fun g => ofV e (d.1 (ι g)) := funext fun g => (hd g).symm
    subst hbd
    have hdZ : d.1 ∈ finZ e PD Dat.ρT' ι := hb
    exact (cup_iff Dat e ι PD hιc hK hcyc h hh c d).1 (H _ ((mem_span_iff Dat.ρT' _ hB' d).2 hdZ))
end Formalism.MainNotions.N.KBKa
