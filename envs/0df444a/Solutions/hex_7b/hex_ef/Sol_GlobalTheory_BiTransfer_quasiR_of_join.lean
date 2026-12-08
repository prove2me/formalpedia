-- Prove2me | solution 1 for GlobalTheory.BiTransfer.quasiR_of_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:38.837802+00:00
-- url     : https://prove2.me/submissions/6486bdc8-0641-4b4e-98a3-b2e140d7799a

import Mathlib
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsBiSmooth
import Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Theorems.hex_fb.hex_9d.Thm_GlobalTheory_BiTransfer_dagger_rat
import Theorems.hex_52.hex_24.Thm_GlobalTheory_BiTransfer_inrH_apply
import Theorems.hex_76.hex_6d.Thm_GlobalTheory_BiTransfer_fst_inr
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_BiTransfer_snd_inl
import Theorems.hex_1e.hex_33.Thm_GlobalTheory_BiTransfer_snd_inr
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_BiTransfer_symplOH_split
import Theorems.hex_c4.hex_31.Thm_GlobalTheory_BiTransfer_join_inl_inr
import Theorems.hex_31.hex_a4.Thm_GlobalTheory_MixModel_OrthDec_resS_symm_apply
import Theorems.hex_b1.hex_8f.Thm_GlobalTheory_MixModel_ratW_eq
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_MixModel_symplOH_zero_left
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.SeeSaw GlobalTheory.ChiGrid GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BiTransfer
variable {D : D7}
variable {W A A' : HSp D} (d : OrthDec W A (negSp A')) (S : HSp D)
variable {S} {ψ : AddChar (AF D.host.F) ℂ} {C : WO A S → WO S A' → ℂ}
namespace GlobalTheory.BiTransfer
theorem _root_.solution (h : IsThetaFunO ψ W S (join d S C)) (γ) (u : WO A S) (v : WO S A') :
    C u (ratW A' S γ + v) = ψ (-(symplOH S A' (ratW A' S γ) v)) * C u v := by
    have e : inrH d S (ratW A' S γ) = ratW S W (S.gram⁻¹ * (γᴴ * A'.gram) * d.qB) := by
      rw [inrH_apply, d.resS_symm_apply, Matrix.zero_mul, zero_add, ratW_eq S W, rat_mul, ← dagger_rat S A']; rfl
    have := h.quasi (S.gram⁻¹ * (γᴴ * A'.gram) * d.qB) (inlH d S u + inrH d S v)
    rw [← e, add_left_comm, ← (inrH d S).map_add, join_inl_inr, join_inl_inr, symplOH_split d, (sndH d S).map_add, fst_inr, snd_inr,
      snd_inl, snd_inr, symplOH_zero_left, zero_add, zero_add] at this
    exact this
end GlobalTheory.BiTransfer
