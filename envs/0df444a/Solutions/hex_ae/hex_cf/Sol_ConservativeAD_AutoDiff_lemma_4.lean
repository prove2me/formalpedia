-- Prove2me | solution 1 for ConservativeAD.AutoDiff.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:56.014665+00:00
-- url     : https://prove2.me/submissions/48af29f4-2ee2-4677-a7a1-3e7b442db3cc

import Mathlib
import Definitions.hex_14.hex_70.Def_ConservativeAD_AutoDiff_ConservativeMap

open ConservativeAD.AutoDiff

theorem solution {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hF : LocallyLipschitz F)
    (J : EuclideanSpace ℝ (Fin n) → Set (Matrix (Fin m) (Fin n) ℝ))
    (hJ : IsConservativeMap F J) (i : Fin m) :
    HasChainRule (fun x => {v | ∃ V ∈ J x, v = WithLp.toLp 2 (V i)}) (fun x => F x i) := by
  intro γ hγ
  filter_upwards [hJ γ hγ] with t ht
  rintro v ⟨V, hV, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (ht V hV)
