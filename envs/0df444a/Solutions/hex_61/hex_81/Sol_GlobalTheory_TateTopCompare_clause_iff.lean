-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.clause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:47:29.072343+00:00
-- url     : https://prove2.me/submissions/fa061c26-4901-4411-b8ca-d6cdb19acc5d

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_66.hex_00.Thm_GlobalTheory_TateTopCompare_nonempty_iff_of_ringEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TateLocalDualityDegreeTwo_fracModIntTwist_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)
namespace GlobalTheory.TateTopCompare
theorem _root_.solution {LL O : Type} [Field LL] [Algebra ℚ_[l] LL] [CommRing O] [Algebra O LL]
    (hinj : Function.Injective (algebraMap O LL)) (L' : FinExt l) (φ : LL ≃ₐ[ℚ_[l]] ↥L'.1)
    (hφ : ∀ x, x ∈ Set.range (algebraMap O LL) ↔ φ x ∈ OL L')
    (L1 : Lattice (O := O) (charRep (cycLL (P.PD K) LL)))
    (hL : L1.T = LinearMap.range (Algebra.linearMap O LL)) :
    Nonempty (ReciprocityTheory.Def.H2 (repD L1) ⊤ ≃ₗ[O] (LL ⧸ L1.T)) ↔ TateLocalDualityDegreeTwoAt P K L' := by
  refine nonempty_iff_of_ringEquiv (O' := ↥(OL L')) hinj Subtype.val_injective φ.toRingEquiv
    (fun x => (hφ x).trans ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨y, hy⟩; exact hy ▸ y.2⟩) L1.T hL
    (FracModInt.mk L').toAddMonoidHom (Submodule.Quotient.mk_surjective (intSub L'))
    (fun y => Submodule.Quotient.mk_eq_zero (intSub L'))
    (fun a y => (FracModInt.mk L').map_smul a y) (repD L1) (fracModIntTwist P K L')
    (fun g => ((cycLL (P.PD K) LL g : LLˣ) : LL)) (fun g x => rfl) fun g y => ?_
  refine (fracModIntTwist_mk P K L' g y).trans ?_
  exact congrArg (fun t => FracModInt.mk L' (t * y)) (φ.commutes _).symm
end GlobalTheory.TateTopCompare
