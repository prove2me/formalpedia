-- Prove2me | solution 1 for PI.LevelKSplit.W.NCL.levi_inf_unipotent_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:11.459131+00:00
-- url     : https://prove2.me/submissions/aa05b760-e305-42d6-ae89-eaec325563dc

import Mathlib
import Definitions.hex_d0.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LevLSubPerp
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_9a.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_LeviInfUnipotentEqOne
import Theorems.hex_78.hex_34.Thm_PI_LevelKSplit_W_NCL_pXv_of_span
import Theorems.hex_a0.hex_33.Thm_PI_LevelKSplit_W_NCL_pX_mem
import Theorems.hex_0f.hex_a8.Thm_PI_LevelKSplit_W_NCL_pXv_mem
import Theorems.hex_f7.hex_1b.Thm_PI_LevelKSplit_W_NCL_pV_mem_Wp
import Theorems.hex_68.hex_75.Thm_Formalism_L2_SG_Sub_mem_stabT
import Theorems.hex_15.hex_ba.Thm_PI_LevelKSplit_W_Glob_lin_fix_span
import Theorems.hex_d5.hex_20.Thm_PI_LevelKSplit_W_Glob_spanR_univ
import Theorems.hex_56.hex_fb.Thm_PI_LevelKSplit_W_NCL_decomp
import Theorems.hex_04.hex_c5.Thm_PI_LevelKSplit_W_SemiA_datR_hyp
import Theorems.hex_24.hex_bf.Thm_PI_LevelKSplit_W_SemiA_ext_lin
import Theorems.hex_9f.hex_71.Thm_PI_LevelKSplit_W_SemiG_Dat_pXv_apply
import Theorems.hex_42.hex_04.Thm_PI_VolSemiDirect_W_PG_Dat_pXv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.LevelKSplit.W.NC PI.VolSemiDirect.W
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {R σ J P T}
variable (R σ J P)
variable {R σ J P}
variable (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T)
include hσσ hJ hP
namespace PI.LevelKSplit.W.NCL
theorem _root_.solution (u : HA R σ J) (hu : u ∈ Asub R σ J P) (hu1 : u ∈ LevelUnipotentSubgroup R σ J P) : u = 1 := by
  have H : (datR R σ J P T).Hyp := datR_hyp hσσ hJ hP
  obtain ⟨_, hW, hF, _⟩ := hu
  have hS := (mem_stabT R σ J P.e u).1 (Subgroup.mem_inf.1 hu1).2
  have hf : ∀ b, lin R σ J u (ratV (F := F) R (P.f b)) = ratV (F := F) R (P.f b) := by
    intro b
    have hm : lin R σ J u (ratV (F := F) R (P.f b)) ∈
        Submodule.span (R ⊗[F] E) (Set.range (datR R σ J P T).f) := by
      have := hF b
      rw [PI.LevelKSplit.W.Glob.spanR_univ] at this
      exact this
    rw [← pXv_of_span H hm, PG.Dat.pXv_apply]
    have hc : ∀ d, (datR R σ J P T).h ((datR R σ J P T).e d) (lin R σ J u (ratV (F := F) R (P.f b))) =
        if d = b then 1 else 0 := fun d => by
      show hR R σ J (ratV (F := F) R (P.e d)) (lin R σ J u (ratV (F := F) R (P.f b))) = _
      rw [← hS d, hR_lin]
      exact H.ef d b
    simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  apply PI.LevelKSplit.W.SemiA.ext_lin
  intro x
  rw [lin_one]
  conv_lhs => rw [decomp (datR R σ J P T) x]
  rw [map_add, map_add, hW _ (pV_mem_Wp H x),
    PI.LevelKSplit.W.Glob.lin_fix_span u P.e hS _ (pX_mem x),
    PI.LevelKSplit.W.Glob.lin_fix_span u P.f hf _ (pXv_mem x)]
  exact (decomp (datR R σ J P T) x).symm
end PI.LevelKSplit.W.NCL
