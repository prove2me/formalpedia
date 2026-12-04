-- Prove2me | solution 1 for UpperTheory.V.FieldIso.mem_iff_mapEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:38:29.200639+00:00
-- url     : https://prove2.me/submissions/0b325f57-7c9e-4ca7-be3d-7f7aae9ffaac

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
open GlobalTheory.LFun GlobalTheory.LFun.ConjPlace Formalism.UG GlobalTheory.PRep
variable {K K' : Type} [Field K] [Field K'] (c : K ≃+* K') {O : Subring K} {O' : Subring K'}
  (hO : ∀ x, c x ∈ O' ↔ x ∈ O)
include hO
namespace UpperTheory.V.FieldIso
theorem _root_.solution (g : GL (Fin a) K) :
    g ∈ GLint (Fin a) O ↔ Units.mapEquiv c.mapMatrix.toMulEquiv g ∈ GLint (Fin a) O' := by
  rw [GlobalTheory.AdelicU.mem_GLint_iff, GlobalTheory.AdelicU.mem_GLint_iff]
  exact (and_congr (forall₂_congr fun _ _ => hO _) (forall₂_congr fun _ _ => hO _)).symm
end UpperTheory.V.FieldIso
