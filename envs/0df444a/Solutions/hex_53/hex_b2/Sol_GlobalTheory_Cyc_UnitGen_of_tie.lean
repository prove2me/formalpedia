-- Prove2me | solution 1 for GlobalTheory.Cyc.UnitGen.of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:22.227307+00:00
-- url     : https://prove2.me/submissions/202502a3-7506-46e9-bf38-86d2497c481f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlWcbInjective
import Theorems.hex_a8.hex_ad.Thm_GlobalTheory_Cyc_UnitGen_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation TensorProduct
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.UnitGen
variable {l : ℕ} [Fact l.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace GlobalTheory.Cyc.UnitGen
theorem _root_.solution {W : LocWach PD LL O v n} {RA R : Type} [CommRing RA] [CommRing R] [Algebra O RA]
    [Algebra O R] {inclR : RA →ₐ[O] R} {φR : R →ₐ[O] R} {gR : G → (R →ₐ[O] R)} {πA : RA}
    (E : EtTie W RA R inclR φR gR πA) (hO : Function.Injective (algebraMap O LL))
    (hinj : Function.Injective (algebraMap O R))
    (hf : ∀ b, φR b = b → ∃ x : O, b = algebraMap O R x)
    (hT : ∀ b, TWmap φR W.one b = b → ∃ t : ↥W.one.L.T, b = (1 : R) ⊗ₜ[O] t)
    (e : W.DD W.one) (t : ↥W.one.L.T) (hN : W.N W.one = Submodule.span (LetA O n) {e})
    (hφ : W.φD W.one e = e) (ht : Submodule.span O {(t : W.one.V)} = W.one.L.T) :
    ∃ u : Oˣ, E.jD W.one e = algebraMap O R u ⊗ₜ[O] t := by
  obtain ⟨e', e₀, h0, hj, hN'⟩ := E.one_e
  obtain ⟨t', ht'⟩ := hT (E.jD W.one e) (by rw [← E.jD_φ, hφ])
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (show e' ∈ Submodule.span (LetA O n) {e} by
      rw [← hN, hN']; exact Submodule.mem_span_singleton_self _)
  have hne : (e₀ : W.one.V) ≠ 0 := by
    obtain ⟨x, hx, hxT⟩ := W.one_line
    intro h
    have hxm : x ∈ W.one.L.T := by rw [hxT]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h0 ▸ Submodule.mem_top : (⟨x, hxm⟩ : ↥W.one.L.T) ∈ Submodule.span O {e₀})
    have := congrArg Subtype.val hc
    rw [Submodule.coe_smul, h, smul_zero] at this
    exact hx this.symm
  rw [ht']
  refine gen φR hinj hf e₀ t t' h0 (fun c hc => ?_) ?_ (E.ioE (algebraMap _ W.EE a)) ?_
  · have := congrArg Subtype.val hc
    rw [Submodule.coe_smul, ← algebraMap_smul LL] at this
    exact hO (((smul_eq_zero.1 this).resolve_right hne).trans (map_zero _).symm)
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (show x ∈ Submodule.span O {(t : W.one.V)} from ht.ge hx)
    exact Submodule.mem_span_singleton.2 ⟨c, Subtype.ext hc⟩
  · rw [← ht', ← E.jD_smul, algebraMap_smul, ha, hj]
end GlobalTheory.Cyc.UnitGen
