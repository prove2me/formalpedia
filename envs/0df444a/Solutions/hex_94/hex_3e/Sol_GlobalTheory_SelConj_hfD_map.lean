-- Prove2me | solution 1 for GlobalTheory.SelConj.hfD_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:32.02856+00:00
-- url     : https://prove2.me/submissions/e49a3b60-df4d-4eb0-88a6-77d765ea66e0

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj
import Theorems.hex_10.hex_5c.Thm_GlobalTheory_SelConj_blochKatoCocycle_map_equivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V]
    {ρ ρ' : Representation LL G V} [TopologicalSpace G]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
namespace GlobalTheory.SelConj
theorem _root_.solution (L : Lattice (O := O) ρ) (L' : Lattice (O := O) ρ') (f : V →ₗ[LL] V)
    (hf : Continuous f) (he : ∀ g x, f (ρ g x) = ρ' g (f x))
    (q : (V ⧸ L.T) → (V ⧸ L'.T)) (hadd : ∀ a b, q (a + b) = q a + q b)
    (hq : ∀ x, q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x))
    (c : G → V ⧸ L.T) (hc : c ∈ HfD PD L) : (fun g => q (c g)) ∈ HfD PD L' := by
  obtain ⟨a, ⟨z, hz, rfl⟩, b, ⟨m, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine Submodule.mem_sup.2 ⟨_, ⟨fun g => f (z g), blochKatoCocycle_map_equivariant PD f hf he z hz, rfl⟩, _,
    ⟨Submodule.Quotient.mk (f m), rfl⟩, ?_⟩
  funext g
  show Submodule.Quotient.mk (f (z g)) + Submodule.Quotient.mk (ρ' g (f m) - f m) =
    q (Submodule.Quotient.mk (z g) + Submodule.Quotient.mk (ρ g m - m))
  rw [hadd, hq, hq, map_sub, he]
end GlobalTheory.SelConj
