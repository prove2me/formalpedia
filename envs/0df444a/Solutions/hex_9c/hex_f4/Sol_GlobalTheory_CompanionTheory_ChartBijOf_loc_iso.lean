-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.loc_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:23:55.19965+00:00
-- url     : https://prove2.me/submissions/be944b66-5e72-4d93-aff2-a233870f9b19

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_CompanionTheory_ChartBijOf_relEquiv_coe
import Theorems.hex_ca.hex_99.Thm_GlobalTheory_CompanionTheory_ChartBijOf_rel_iso
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (hA : AffOm) (hR : AffRel) (K : Type) [Field K] [CharZero K] (W Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K))
    (i : W ⟶ Z) [IsClosedImmersion i] (hQ : Cosieve (On q i)) (V : Z.Opens) (d d' : ℕ) (c : Nonempty (Coord q V d))
    (c' : Nonempty (Coord (i ≫ q) (i ⁻¹ᵁ V) d')) (a : ℕ) {B : Type} [CommRing B] [Algebra K B] (I : Ideal B)
    (β : B ≃ₐ[K] Sec q V) (hI : I.map β = (show Ideal (Sec q V) from RingHom.ker (i.app V).hom))
    {M : Type} [AddCommGroup M] [Module K M] (eP : M ≃ₗ[K] relOm K I a) :
    ∃ e : Om K (Sec q V) a →ₗ[K] HV q V a a, IsOm q V a e ∧ (∀ j, j ≠ a → Subsingleton ((RC (G q a) (inU q V) hQ).H j)) ∧
      Function.Injective ((incl (G q a) (inU q V) hQ).mapH a) ∧
      ∃ E : M ≃ₗ[K] (RC (G q a) (inU q V) hQ).H a,
        ∀ y, (incl (G q a) (inU q V) hQ).mapH a (E y) = e (omMap (β : B →ₐ[K] Sec q V) a (eP y : Om K B a)) := by
  obtain ⟨-, e, he, hb⟩ := hA K Z q V d c a
  obtain ⟨hsub, hinj, E0, hE0⟩ := rel_iso hR K W Z q i hQ V d d' c c' a e he hb
  refine ⟨e, he, hsub, hinj, eP.trans ((relEquiv β hI a).trans E0), fun y => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hE0, relEquiv_coe]
end GlobalTheory.CompanionTheory.ChartBijOf
