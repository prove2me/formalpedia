-- Prove2me | solution 1 for GlobalTheory.FockProj.isCompl_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:25:04.606199+00:00
-- url     : https://prove2.me/submissions/415b6f89-f961-4cb4-800f-5f6f29297a3f

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
import Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
import Definitions.hex_b2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjection
import Theorems.hex_92.hex_37.Thm_GlobalTheory_FockProj_inner_homog_eq
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.FockProj
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
namespace GlobalTheory.FockProj
theorem _root_.solution [Finite σ] (hι : IsFockIP ι) (hinj : Function.Injective ι)
    (W : Submodule ℂ (MvPolynomial σ ℂ)) (hW : ∀ f ∈ W, ∀ n, homogeneousComponent n f ∈ W) :
    IsCompl W ((W.map ι)ᗮ.comap ι) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hxC
    have h0 : inner ℂ (ι x) (ι x) = 0 :=
      (Submodule.mem_orthogonal _ _).1 (Submodule.mem_comap.1 hxC) (ι x) (Submodule.mem_map_of_mem hx)
    rw [inner_self_eq_zero] at h0
    exact hinj (by rw [h0, map_zero])
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro f
    rw [← sum_homogeneousComponent f]
    refine Submodule.sum_mem _ fun n _ => ?_
    set h := homogeneousComponent n f
    have hh : h.IsHomogeneous n := homogeneousComponent_isHomogeneous n f
    let Wn : Submodule ℂ (MvPolynomial σ ℂ) := W ⊓ homogeneousSubmodule σ ℂ n
    haveI : FiniteDimensional ℂ (homogeneousSubmodule σ ℂ n) :=
      Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ ℂ n)
    haveI : FiniteDimensional ℂ Wn := Submodule.finiteDimensional_of_le inf_le_right
    let K : Submodule ℂ H := Wn.map ι
    haveI : FiniteDimensional ℂ K := inferInstance
    obtain ⟨w, hwWn, hwk⟩ := Submodule.mem_map.1 (K.starProjection_apply_mem (ι h))
    have hwn : w.IsHomogeneous n := (mem_homogeneousSubmodule n w).1 hwWn.2
    refine Submodule.mem_sup.2 ⟨w, hwWn.1, h - w, ?_, add_sub_cancel _ _⟩
    rw [Submodule.mem_comap, Submodule.mem_orthogonal]
    rintro v ⟨w', hw', rfl⟩
    rw [inner_eq_zero_symm, inner_homog_eq hι (hh.sub hwn), map_sub, hwk]
    refine Submodule.starProjection_inner_eq_zero (K := K) _ _ ?_
    exact Submodule.mem_map_of_mem ⟨hW w' hw' n, homogeneousComponent_mem n w'⟩
end GlobalTheory.FockProj
