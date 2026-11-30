-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.card_H0_twisted_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:48:44.661435+00:00
-- url     : https://prove2.me/submissions/565931df-bded-441a-953c-bf72267ea3fb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_ad.hex_20.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_CardH0TwistedDual
import Theorems.hex_36.hex_2f.Thm_GlobalTheory_CocycleCount_card_linear_le
import Theorems.hex_98.hex_00.Thm_GlobalTheory_natCard_addMonoidHom_zmod_le
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution (N : ℕ) [NeZero N] (G G' : Type) [Group G] [TopologicalSpace G] [Group G']
    (φ : G' ≃* G)
    (M : Type) [AddCommGroup M] [Module (ZMod N) M] [Finite M] (χ : G →* (ZMod N)ˣ)
    (rho : Representation (ZMod N) G M) (a : G' → M →+ M) (ha : ∀ g m, rho g m = a (φ.symm g) m)
    (W' : Type) [AddCommGroup W'] [Finite W'] (a' : G' → W' →+ W') (P : M →+ W' →+ ZMod N)
    (hl : ∀ x, (∀ y, P x y = 0) → x = 0) (hr : ∀ y, (∀ x, P x y = 0) → y = 0)
    (he : ∀ g x y, P (a g x) (a' g y) = (χ (φ g) : ZMod N) * P x y) :
    Nat.card (ReciprocityTheory.Gal.H0 ((ReciprocityTheory.Gal.twDual χ rho).comp (MonoidHom.id G))) =
      Nat.card {y : W' // ∀ g, a' g y = y} := by
  let F : W' → ReciprocityTheory.Gal.TDual (ZMod N) M := fun y =>
    ReciprocityTheory.Gal.TDual.mk (AddMonoidHom.toZModLinearMap N (P.flip y))
  have hF : ∀ y x, F y x = P x y := fun _ _ => rfl
  have hinj : Function.Injective F := fun y y' h => by
    refine sub_eq_zero.1 (hr _ fun x => ?_)
    rw [map_sub, ← hF, ← hF, h, sub_self]
  have hT := GlobalTheory.CocycleCount.card_linear_le N M
  have hTf : Finite (ReciprocityTheory.Gal.TDual (ZMod N) M) := hT.1
  have hTc : Nat.card (ReciprocityTheory.Gal.TDual (ZMod N) M) ≤ Nat.card M := hT.2
  have hfin : Finite (W' →+ ZMod N) := DFunLike.finite _
  have hM : Nat.card M ≤ Nat.card (W' →+ ZMod N) :=
    Nat.card_le_card_of_injective P ((injective_iff_map_eq_zero P).2 fun x hx =>
      hl x fun y => by rw [hx, AddMonoidHom.zero_apply])
  have hbij : Function.Bijective F :=
    hinj.bijective_of_nat_card_le (hTc.trans (hM.trans (GlobalTheory.natCard_addMonoidHom_zmod_le N W')))
  have hact : ∀ g y, ReciprocityTheory.Gal.twDual χ rho (φ g) (F y) = F (a' g y) := fun g y => by
    refine DFunLike.ext _ _ fun x => ?_
    have h1 : a g (rho (φ g)⁻¹ x) = x := by
      have := ha (φ g) (rho (φ g)⁻¹ x)
      rw [φ.symm_apply_apply] at this
      rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [ReciprocityTheory.Gal.twDual_apply, hF, hF, ← he, h1]
  symm
  refine Nat.card_congr ((Equiv.ofBijective F hbij).subtypeEquiv fun y => ?_)
  rw [ReciprocityTheory.Gal.mem_riemannRochSpace_iff_regularAt_everywhere]
  constructor
  · intro h g
    obtain ⟨g, rfl⟩ := φ.surjective g
    exact (hact g y).trans (congrArg F (h g))
  · intro h g
    exact hinj ((hact g y).symm.trans (h (φ g)))
end PositivityTheory.LocalTateOrthogonality.Bk
