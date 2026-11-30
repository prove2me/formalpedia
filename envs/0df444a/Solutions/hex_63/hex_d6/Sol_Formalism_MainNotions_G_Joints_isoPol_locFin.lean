-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoPol_locFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:28:55.356185+00:00
-- url     : https://prove2.me/submissions/58ebadac-6c8e-4948-a699-1191572e331d

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_Joints_monomial_mem_Pol
import Theorems.hex_13.hex_d3.Thm_Formalism_MainNotions_G_Joints_glAct_mem_Pol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (LL : Letters ι) (S : Set ι) (x : MvPolynomial (ι × Fin r) K) :
    ∃ W : Submodule K (MvPolynomial (ι × Fin r) K), FiniteDimensional K W ∧ x ∈ W ∧
      ∀ a b, ∀ y ∈ W, glOps K r LL S a b y ∈ W := by
  refine ⟨x.support.sup fun m => Pol K r (multideg m), Submodule.finiteDimensional_finset_sup _ _, ?_, ?_⟩
  · have h : ∑ m ∈ x.support, monomial m (x.coeff m) ∈ x.support.sup fun m => Pol K r (multideg m) := by
      refine Submodule.sum_mem _ fun m hm => ?_
      have hle : Pol K r (multideg m) ≤ x.support.sup fun m => Pol K r (multideg m) :=
        Finset.le_sup (f := fun m => Pol K r (multideg m)) hm
      exact hle (monomial_mem_Pol _ m _ fun _ => rfl)
    rwa [support_sum_monomial_coeff] at h
  · intro a b
    have hle : (x.support.sup fun m => Pol K r (multideg m)) ≤
        (x.support.sup fun m => Pol K r (multideg m)).comap (glAct K LL S a b) := by
      refine Finset.sup_le fun m hm y hy => ?_
      have hle : Pol K r (multideg m) ≤ x.support.sup fun m => Pol K r (multideg m) :=
        Finset.le_sup (f := fun m => Pol K r (multideg m)) hm
      exact hle (glAct_mem_Pol _ LL S a b y hy)
    exact fun y hy => hle hy
end Formalism.MainNotions.G.Joints
