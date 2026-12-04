-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3.N_Fsp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:05:06.862317+00:00
-- url     : https://prove2.me/submissions/f72d1f51-bc8d-4726-8560-a42d7d7ac999

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Theorems.hex_41.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_fv_mem
import Theorems.hex_a8.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_X_le
import Theorems.hex_e4.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_N_wb_X
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
namespace S3
variable {k r : ℕ}
private lemma mem_xsp_of_apply_eq_zero_of_le {w : Fin (2 * r + k + 1) → ℂ} (h : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → w i = 0) :
    w ∈ Xsp k r := by
  have hw : w = ∑ a : Fin r, w (eI k r a) • bvec (eI k r a) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bvec, Pi.single_apply]
    by_cases hi : i.val < r
    · have hsum : ∀ a : Fin r, w (eI k r a) * (if i = eI k r a then 1 else 0) =
          if a = ⟨i.val, hi⟩ then w i else 0 := by
        intro a
        by_cases ha : a = ⟨i.val, hi⟩
        · subst ha
          have : i = eI k r ⟨i.val, hi⟩ := Fin.ext rfl
          rw [if_pos this, if_pos rfl, mul_one, ← this]
        · have hne : i ≠ eI k r a := by
            intro h'
            apply ha
            ext
            have := congrArg Fin.val h'
            simp only [eI] at this
            simp only [Fin.val_mk]
            omega
          rw [if_neg hne, if_neg ha, mul_zero]
      rw [Finset.sum_congr rfl (fun a _ => hsum a), Finset.sum_ite_eq']
      simp
    · rw [h i (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hne : i ≠ eI k r a := by
        intro h'
        have := congrArg Fin.val h'
        simp only [eI] at this
        omega
      rw [if_neg hne, mul_zero]
  rw [hw]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end S3
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
end

set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {n : B.Mat k r} (hn : n ∈ Nset k r)
    {x : Fin (2 * r + k + 1) → ℂ} (hx : x ∈ Fsp k r z) : n *ᵥ x ∈ Fsp k r z := by
  have hcol : ∀ b, n *ᵥ fvec k r z b ∈ Fsp k r z := by
    intro b
    have hsplit : n *ᵥ fvec k r z b = fvec k r z b + (n *ᵥ fvec k r z b - fvec k r z b) := by abel
    rw [hsplit]
    refine Submodule.add_mem _ (fv_mem z b) (X_le z ?_)
    unfold fvec
    split_ifs with hb
    · apply mem_xsp_of_apply_eq_zero_of_le
      intro i hi
      rw [Pi.sub_apply, bvec, Matrix.mulVec_single_one]
      show n i (eI k r ⟨b.val, hb⟩) - (Pi.single (eI k r ⟨b.val, hb⟩) (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) i = 0
      rw [hn.2.1 ⟨b.val, hb⟩ i (by simp only; omega), Pi.single_apply, sub_self]
    · exact N_wb_X hn hz.1
  refine Submodule.span_induction (p := fun x _ => n *ᵥ x ∈ Fsp k r z) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b, rfl⟩
    exact hcol b
  · simp [Submodule.zero_mem]
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hx
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S3
