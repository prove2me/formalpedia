-- Prove2me | solution 1 for GlobalTheory.SelConj.phi_qMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:44.303376+00:00
-- url     : https://prove2.me/submissions/34d3aab6-7c71-4e15-ba00-2b1cea332b96

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj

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
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) [IsDomain O]
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.SelConj
theorem _root_.solution {k : ℕ} (U : Matrix (Fin k) (Fin k) O) (x : KOG O k) :
    Br.phi Bw k (qMat (FractionRing O) U x) =
      qMat (Br.LLw Bw) (U.map Bw.eO.toRingHom) (Br.phi Bw k x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  show Submodule.Quotient.mk (Br.vecS Bw k ((U.map (algebraMap O (FractionRing O))).mulVec x)) =
    Submodule.Quotient.mk (((U.map Bw.eO.toRingHom).map
      (algebraMap (Br.Ow Bw) (Br.LLw Bw))).mulVec (Br.vecS Bw k x))
  congr 1
  funext j
  show Br.toLLK Bw (((U.map (algebraMap O (FractionRing O))).mulVec x) j) = _
  rw [RingHom.map_mulVec]
  congr 1
  exact Matrix.ext fun a b => Br.toLLK_alg Bw (U a b)
end GlobalTheory.SelConj
