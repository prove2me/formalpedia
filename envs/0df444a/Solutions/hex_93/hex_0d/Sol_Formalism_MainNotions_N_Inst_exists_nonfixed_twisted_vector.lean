-- Prove2me | solution 1 for Formalism.MainNotions.N.Inst.exists_nonfixed_twisted_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:43:45.112623+00:00
-- url     : https://prove2.me/submissions/90a06aae-a213-426e-8388-dc21cc3a3636

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc} {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}
namespace Formalism.MainNotions.N.Inst
theorem _root_.solution
    (hG6 : ∀ x : N.X i, (∃ u : Fin R.nV → KK N i, u ≠ 0 ∧ ∀ g,
      (mapM (toK N i) (rO N i r x) g).mulVec u =
        toK N i ((chiU N i 1 g : (N.O i)ˣ) : N.O i) • u) → x ∈ N.Z i)
    (x : N.X i) (hx : x ∉ N.Z i) (η : Fin R.nV → KK N i) (hη : η ≠ 0) :
    ∃ g : GE N, toK N i (((chiU N i 1 g)⁻¹ : (N.O i)ˣ) : N.O i) •
      (mapM (toK N i) (rO N i r x) g).mulVec η ≠ η := by
  by_contra hcon
  push_neg at hcon
  apply hx
  apply hG6 x
  refine ⟨η, hη, fun g => ?_⟩
  have h1 := hcon g
  calc (mapM (toK N i) (rO N i r x) g).mulVec η
      = (toK N i ((chiU N i 1 g : (N.O i)ˣ) : N.O i) *
          toK N i (((chiU N i 1 g)⁻¹ : (N.O i)ˣ) : N.O i)) •
          (mapM (toK N i) (rO N i r x) g).mulVec η := by
        rw [← map_mul, Units.mul_inv, map_one, one_smul]
    _ = toK N i ((chiU N i 1 g : (N.O i)ˣ) : N.O i) • η := by
        rw [mul_smul, h1]
end Formalism.MainNotions.N.Inst
