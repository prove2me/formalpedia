-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GSFin.finite_cohomology_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:03:49.066828+00:00
-- url     : https://prove2.me/submissions/5346d48c-2157-4908-854d-3e8b66085a05

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_03.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermiteFinitelyManyUnramifiedExtensionsStatement
import Definitions.hex_85.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FinitelyManyOpenSubgroupsBoundedIndexStatement
import Definitions.hex_6e.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteContinuousCrossedHomomorphismsStatement
import Definitions.hex_73.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHomsStatement
import Definitions.hex_2a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1UnramifiedOutside
import Theorems.hex_8a.hex_00.Thm_GlobalTheory_T_finite_H1_of_finite_crossed_homs
import Theorems.hex_2c.hex_46.Thm_GlobalTheory_T_finite_continuous_crossed_homomorphisms
import Theorems.hex_08.hex_48.Thm_GlobalTheory_T_finitely_many_open_subgroups_bounded_index
import Theorems.hex_b9.hex_b0.Thm_GlobalTheory_T_hermite_finitely_many_unramified_extensions
import Theorems.hex_f5.hex_ec.Thm_P2M_UpperTheory_Reformulated_B_DYdc5_main__7c2f5d5b8d5c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GSFin
namespace GlobalTheory.CompanionTheory.GSFin
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), ContainsAbove S l → ∀ (A : Rep.{0} (ULift.{0} ℤ) (galUnramifiedOutside F Ω (S : Set (HeightOneSpectrum (𝓞 F))))) [IsDiscreteRep A], Finite A.V → (∀ a : A.V, (l ^ r) • a = 0) → Finite (cohomology A 1) := by
  intro F Ω _ _ _ _ _ l _ r S _ A _ hA _
  exact GlobalTheory.T.finite_H1_of_finite_crossed_homs _ _ A (GlobalTheory.T.finite_continuous_crossed_homomorphisms _ _ A hA (GlobalTheory.T.finitely_many_open_subgroups_bounded_index F Ω _ (GlobalTheory.T.hermite_finitely_many_unramified_extensions F Ω S)))
end GlobalTheory.CompanionTheory.GSFin
