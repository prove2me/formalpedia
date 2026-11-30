-- Prove2me | solution 1 for GlobalTheory.FontaineFullyFaithful.exists_latHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:04:44.441905+00:00
-- url     : https://prove2.me/submissions/983c9b19-7b65-4a9d-87b0-f7764e8057e3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.FontaineFullyFaithful
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsFractionRing O LL]
    (T T' : LocLat G Qp LL O) (F0 : ↥T.L.T →ₗ[O] ↥T'.L.T)
    (hF0 : ∀ g t, F0 (T.actT g t) = T'.actT g (F0 t)) :
    ∃ F : LatHom T.L T'.L, ∀ t : ↥T.L.T, F.f (t : T.V) = ((F0 t : ↥T'.L.T) : T'.V) := by
  haveI := T.L.free
  let bT := Module.Free.chooseBasis O ↥T.L.T
  let v : Module.Free.ChooseBasisIndex O ↥T.L.T → T.V := fun i => (bT i : T.V)
  have hliO : LinearIndependent O v :=
    bT.linearIndependent.map' T.L.T.subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent LL v := (LinearIndependent.iff_fractionRing (R := O) (K := LL)).mp hliO
  have hO : Submodule.span O (Set.range v) = T.L.T := by
    rw [show Set.range v = T.L.T.subtype '' Set.range bT from Set.range_comp _ _, Submodule.span_image,
      bT.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hsp : ⊤ ≤ Submodule.span LL (Set.range v) := by
    rw [← T.L.span, Submodule.span_le]
    intro x hx
    have hx1 : x ∈ Submodule.span O (Set.range v) := by rw [hO]; exact hx
    exact Submodule.span_le_restrictScalars O LL (Set.range v) hx1
  obtain ⟨Ff, hFv⟩ : ∃ Ff : T.V →ₗ[LL] T'.V, ∀ i, Ff (v i) = ((F0 (bT i) : ↥T'.L.T) : T'.V) := by
    refine ⟨(Basis.mk hli hsp).constr LL (fun i => ((F0 (bT i) : ↥T'.L.T) : T'.V)), fun i => ?_⟩
    rw [show v i = Basis.mk hli hsp i from (Basis.mk_apply hli hsp i).symm]
    exact (Basis.mk hli hsp).constr_basis LL _ i
  have hFT : ∀ t : ↥T.L.T, Ff (t : T.V) = ((F0 t : ↥T'.L.T) : T'.V) := by
    have : (Ff.restrictScalars O).comp T.L.T.subtype = T'.L.T.subtype.comp F0 :=
      bT.ext (fun i => hFv i)
    intro t
    exact LinearMap.congr_fun this t
  have hequiv : ∀ g x, Ff (T.ρ g x) = T'.ρ g (Ff x) := by
    intro g
    have : Ff.comp (T.ρ g) = (T'.ρ g).comp Ff := LinearMap.ext_on T.L.span (fun x hx => by
      have h1 := hFT (T.actT g ⟨x, hx⟩)
      rw [hF0] at h1
      have h2 : Ff x = _ := hFT ⟨x, hx⟩
      show Ff (T.ρ g x) = T'.ρ g (Ff x)
      rw [h2]
      exact h1)
    intro x
    exact LinearMap.congr_fun this x
  haveI : ContinuousSMul LL T'.V := IsModuleTopology.toContinuousSMul LL T'.V
  refine ⟨LatHom.mk Ff hequiv (IsModuleTopology.continuous_of_linearMap Ff) (fun x hx => ?_), hFT⟩
  have h2 : Ff x = _ := hFT ⟨x, hx⟩
  rw [h2]
  exact (F0 ⟨x, hx⟩).2
end GlobalTheory.FontaineFullyFaithful
