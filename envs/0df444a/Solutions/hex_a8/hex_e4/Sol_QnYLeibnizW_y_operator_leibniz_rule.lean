-- Prove2me | solution 1 for QnYLeibnizW.y_operator_leibniz_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:21:29.890387+00:00
-- url     : https://prove2.me/submissions/4fa8a51b-9e9e-487e-a832-468044eb605c

import Definitions.hex_3f.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateTransposeLeibniz_ExpMulVecFix
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_2b.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateTransposeLeibniz_YOperatorLeibnizRule
import Theorems.hex_bb.hex_f2.Thm_QnYLeibnizW_rdV_of_hasDerivAt
import Theorems.hex_11.hex_90.Thm_QnYLeibnizW_rdV_smul_of
import Theorems.hex_28.hex_4f.Thm_QnYLeibnizW_single_mulVec_bvec
import Theorems.hex_54.hex_2a.Thm_QnYLeibnizW_hpart_sum
import Theorems.hex_15.hex_4a.Thm_QnYLeibnizW_posL_inj
import Theorems.hex_83.hex_49.Thm_QnYLeibnizW_hpart_mem
import Theorems.hex_ab.hex_f8.Thm_QnYLeibnizW_hasDerivAt_f
import Theorems.hex_3b.hex_4f.Thm_QnYLeibnizW_hasDerivAt_yv
import Theorems.hex_e3.hex_9d.Thm_QnYLeibnizW_hasDerivAt_ybv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open QnYLeibnizW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace QnYLeibnizW
theorem _root_.solution : YLeibniz := by
  unfold YLeibniz
  intro E _ _ k r z i D a b c f hD hf g hg
  obtain ⟨hgG, hgD⟩ := hg
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hf g ⟨hgG, hgD⟩
  have hmem := hpart_mem (k := k) (r := r) (i := i) a b
  have hf1 := hasDerivAt_f f F U g (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) hU hgU hgG hF hfF hmem.1
  have hf2 := hasDerivAt_f f F U g (hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) hU hgU hgG hF hfF hmem.2
  have L1 : RdV (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) f g = fderiv ℝ F g (g * hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) := rdV_of_hasDerivAt _ g f _ hf1
  have L2 : RdV (hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) f g = fderiv ℝ F g (g * hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) := rdV_of_hasDerivAt _ g f _ hf2
  have eEH : ∀ h : Mx k r → E, EH k r (posL k r i a) (posL k r i b) h g =
      RdV (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) h g + Complex.I • RdV (hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) h g := fun h => rfl
  have e1 : ∀ (s d1 d2 : ℂ) (M1 M2 v : E), s • M1 + d1 • v + Complex.I • (s • M2 + d2 • v) =
      s • (M1 + Complex.I • M2) + (d1 + Complex.I * d2) • v := by
    intro s d1 d2 M1 M2 v
    simp only [smul_add, add_smul, mul_smul]
    rw [smul_comm Complex.I s M2]
    abel
  have hsum : (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) + Complex.I • hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) = Matrix.single (posL k r i a) (posL k r i b) (1 : ℂ) := hpart_sum _ _
  constructor
  · have R1 : RdV (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) (fun x => yv k r z i x c • f x) g =
        yv k r z i g c • fderiv ℝ F g (g * hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) + (-((hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c))) • f g :=
      rdV_smul_of _ g (fun x => yv k r z i x c) f _ _ (hasDerivAt_yv z c g _) hf1
    have R2 : RdV (hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) (fun x => yv k r z i x c • f x) g =
        yv k r z i g c • fderiv ℝ F g (g * hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) + (-((hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c))) • f g :=
      rdV_smul_of _ g (fun x => yv k r z i x c) f _ _ (hasDerivAt_yv z c g _) hf2
    have hZw : (Matrix.single (posL k r i a) (posL k r i b) (1 : ℂ) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c) = if a = c then yv k r z i g b else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
      by_cases hac : a = c
      · subst hac
        simp [yv, Matrix.mulVec, dotProduct]
      · have hne : posL k r i a ≠ posL k r i c := fun h => hac ((posL_inj a c).mp h)
        simp [hne, hac]
    have key1 : (-((hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c))) + Complex.I * (-((hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c))) =
        -(if a = c then yv k r z i g b else 0) := by
      have hc : ((hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) + Complex.I • hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c) =
          (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c) + Complex.I * (hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) *ᵥ (g⁻¹ *ᵥ fvec k r z i)) (posL k r i c) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum, hZw] at hc
      rw [hc]
      ring
    rw [eEH, eEH, R1, R2, L1, L2, e1, key1, neg_smul, ← sub_eq_add_neg, ite_smul, zero_smul]
  · have R1 : RdV (hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) (fun x => ybv k r z i x c • f x) g =
        ybv k r z i g c • fderiv ℝ F g (g * hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) +
          herm (Hpk k r) ((g * hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c)) (fvec k r z i) • f g :=
      rdV_smul_of _ g (fun x => ybv k r z i x c) f _ _ (hasDerivAt_ybv z c g _) hf1
    have R2 : RdV (hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) (fun x => ybv k r z i x c • f x) g =
        ybv k r z i g c • fderiv ℝ F g (g * hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) +
          herm (Hpk k r) ((g * hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c)) (fvec k r z i) • f g :=
      rdV_smul_of _ g (fun x => ybv k r z i x c) f _ _ (hasDerivAt_ybv z c g _) hf2
    have hlin : ∀ u v : Fin (2 * r + k + 1) → ℂ, herm (Hpk k r) u (fvec k r z i) + Complex.I * herm (Hpk k r) v (fvec k r z i) =
        herm (Hpk k r) (u + Complex.I • v) (fvec k r z i) := by
      intro u v
      simp only [herm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hv : g *ᵥ ((hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1) + Complex.I • hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c)) =
        (g * hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c) + Complex.I • ((g * hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c)) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    rw [hsum] at hv
    have key2 : herm (Hpk k r) ((g * hpart1 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c)) (fvec k r z i) +
        Complex.I * herm (Hpk k r) ((g * hpart2 (Hpk k r) (Matrix.single (posL k r i a) (posL k r i b) 1)) *ᵥ bvec (posL k r i c)) (fvec k r z i) =
        if b = c then ybv k r z i g a else 0 := by
      rw [hlin, ← hv, single_mulVec_bvec]
      by_cases hbc : b = c
      · subst hbc
        rw [if_pos rfl, if_pos rfl]
        rfl
      · rw [if_neg (fun h => hbc ((posL_inj c b).mp h).symm), if_neg hbc, Matrix.mulVec_zero]
        simp [herm]
    rw [eEH, eEH, R1, R2, L1, L2, e1, key2, ite_smul, zero_smul]
end QnYLeibnizW
