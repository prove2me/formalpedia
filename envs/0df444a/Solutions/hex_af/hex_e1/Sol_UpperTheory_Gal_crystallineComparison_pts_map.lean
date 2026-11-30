-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.pts_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:19:12.332833+00:00
-- url     : https://prove2.me/submissions/2110f0eb-43ea-4cbb-966c-aebe2eb6d3d1

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison
namespace UpperTheory.Gal.crystallineComparison
theorem _root_.solution {J P Q : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)] (a : J → ℕ) (v : ∀ j, I j → P) (g : P → Q) :
    (pts a v).map g = pts a fun j i => g (v j i) := by
  unfold pts
  have h := map_sum (Multiset.mapAddMonoidHom g) (fun j => a j • Multiset.map (v j) Finset.univ.val) Finset.univ
  simp only [Multiset.mapAddMonoidHom_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.map_nsmul, Multiset.map_map]
  rfl
end UpperTheory.Gal.crystallineComparison
