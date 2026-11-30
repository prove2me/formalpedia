-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.fib_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:33:31.217443+00:00
-- url     : https://prove2.me/submissions/bdfab852-5f8c-4b16-bcbf-cdf218bb0dec

import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Definitions.hex_15.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ContinuousCp
import Definitions.hex_18.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Psplit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution (hSp : PositivityTheory.RgUd.TP.Loc.Split k) {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (χ : k[X]) {m : ℕ}
    (F : Fin m → Set (Matrix (Fin n) (Fin n) k)) (hF : IsPieces Z χ F) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (hS : Supp ξ ((Bz Z ∩ {x | x.charpoly = χ}) ×ˢ univ)) (hI : Inv Z ξ) :
    ∃ η : Fin m → (Sp k n → ℂ) →ₗ[ℂ] ℂ, (∀ i, Supp (η i) (F i ×ˢ univ) ∧ Inv Z (η i)) ∧
      ∀ f ∈ supportedIn (univ : Set (Sp k n)), ξ f = ∑ i, η i f := by
  refine hSp n Z F (fun i => ⟨(hF.1 i).1, (hF.1 i).2.2⟩) hF.2.1 ξ ?_ hI
  intro f hf h0
  refine hS f hf fun p hp => ?_
  obtain ⟨i, hi⟩ := hF.2.2 p.1 hp.1.1 hp.1.2
  exact h0 p ⟨mem_iUnion.2 ⟨i, hi⟩, mem_univ _⟩
end PositivityTheory.RgUd.TP.Loc.Psplit
