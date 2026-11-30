-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.isClosed_chamberGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:33:04.408388+00:00
-- url     : https://prove2.me/submissions/87d67729-9ad5-49e3-835b-655947c5681e

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {m : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (t : ℝ) : IsClosed (chamberGL (𝕜 := 𝕜) (m := m) t) := by
  set C : Set (GL (Fin (m + 1)) 𝕜) :=
    {g | ∀ i j, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i j =
        if i = j then ((RCLike.re ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i) : ℝ) : 𝕜) else 0} ∩
      {g | ∀ i, 0 ≤ RCLike.re ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i)} ∩
      {g | ∀ l : Fin m, t * RCLike.re ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ) ≤
        RCLike.re ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc)} with hC
  have hent : ∀ i j, Continuous fun g : GL (Fin (m + 1)) 𝕜 =>
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i j := fun i j =>
    (continuous_apply_apply i j).comp (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜))
  have hCc : IsClosed C := by
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · simp only [setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hent i j) ?_
      split_ifs
      · exact RCLike.continuous_ofReal.comp (RCLike.continuous_re.comp (hent i i))
      · exact continuous_const
    · simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (RCLike.continuous_re.comp (hent i i))
    · simp only [setOf_forall]
      exact isClosed_iInter fun l => isClosed_le (continuous_const.mul
        (RCLike.continuous_re.comp (hent _ _))) (RCLike.continuous_re.comp (hent _ _))
  convert hCc using 1
  ext g
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun l => ?_⟩
    · rw [coe_diagPosOf, diagonal_apply]
      split_ifs with h
      · subst h; simp
      · rfl
    · simpa using (r.2 i).le
    · simpa using hr l
  · rintro ⟨⟨h1, h2⟩, h3⟩
    set d : Fin (m + 1) → ℝ := fun i => RCLike.re ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i)
    have hg : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) = diagonal fun i => (d i : 𝕜) := by
      ext i j
      rw [h1 i j, diagonal_apply]
    have hdet : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [hg, det_diagonal] at hdet
    have hd : ∀ i, 0 < d i := fun i => lt_of_le_of_ne (h2 i) (fun h => by
      apply Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)
      rw [← h]; simp)
    refine ⟨⟨d, hd⟩, fun l => h3 l, Units.ext ?_⟩
    rw [coe_diagPosOf, hg]
end GroundTheory.Automorphic.Reduction
