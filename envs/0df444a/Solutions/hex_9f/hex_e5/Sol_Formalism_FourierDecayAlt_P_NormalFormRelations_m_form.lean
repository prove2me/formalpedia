-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.m_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:45:04.941815+00:00
-- url     : https://prove2.me/submissions/7eb0f570-7e1e-46ed-89b6-814b806c1442

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_56.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
import Theorems.hex_49.hex_19.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGGi
import Theorems.hex_de.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cW
import Theorems.hex_d1.hex_0e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cWi
import Theorems.hex_54.hex_2f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Wi_W_pow
import Theorems.hex_e4.hex_49.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_m0_mul_W_pow
import Theorems.hex_bb.hex_62.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_NFHypA_cl
import Theorems.hex_08.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_frame_mem
import Theorems.hex_c9.hex_15.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_comm_io
import Theorems.hex_3a.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul__9f635b7c413b
import Theorems.hex_b0.hex_d4.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_pow__0277170cd78b
import Theorems.hex_20.hex_1f.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_star_io__65075d5497d5
import Theorems.hex_1f.hex_45.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_facts
import Theorems.hex_35.hex_63.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_lowering_constant
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (H : NFHypA L st B K) (hS : IsStarLevel L) (w : List (Letter ℂ S)) (hf : IsFrame L (ofWord L st w))
    {Y : ℂ} (hY : star Y = Y) : ∃ (c : ℂ) (E : SlopeTestRemainingChoices S A), (∀ i j, E i j ∈ B) ∧
      (ofWord L st w).m L Y = io (L.m0 Y - c • (L.ζbi * L.GGi)) + E * io (L.GGi * (L.ζbi * L.ζ)) := by
  obtain ⟨-, -, hc, hci, hee⟩ := frame_mem H (S := S) w
  obtain ⟨e1, e2, e3⟩ := star_facts hS
  set f := ofWord L st w with hfdef
  let RB := (memRel B H.starB).mat (Ix S)
  have hE : RB.r (f.ci * star (f.ee (Y - 1)) * f.c) (f.ci * star (f.ee (Y - 1)) * f.c) :=
    RB.mul (RB.mul (fun i j => H.le (hci i j)) (RB.star (a' := f.ee (Y - 1)) (hee (Y - 1)))) fun i j => H.le (hc i j)
  have hse : ∀ i j, star (f.ee (Y - 1)) i j ∈ B := RB.star (a' := f.ee (Y - 1)) (hee (Y - 1))
  refine ⟨(f.N : ℂ) * L.TT, _, hE, ?_⟩
  have ck : L.GGi * (L.ζbi * L.ζ) ∈ Subring.closure L.fns :=
    Subring.mul_mem _ (cGGi L) (Subring.mul_mem _ (cζbi L) (cζ L))
  have sk : star (kapL L : SlopeTestRemainingChoices S A) = io (L.GGi * (L.ζbi * L.ζ)) := by
    rw [kapL, star_io', star_mul, star_mul, e1, e2, e3]
  have cX : f.c * io (L.m0 Y - ((f.N : ℂ) * L.TT) • (L.ζbi * L.GGi)) =
      io (L.m0 Y - ((f.N : ℂ) * L.TT) • (L.ζbi * L.GGi)) * f.c := comm_io fun i j => by
    have hb := H.le (hc i j)
    refine Commute.sub_right ?_ ((H.cl hb (Subring.mul_mem _ (cζbi L) (cGGi L))).smul_right _)
    rw [LevelData.m0, ← Algebra.smul_def]
    exact (H.nabs _ (hc i j)).neg_right.sub_right ((H.cl hb (Subring.mul_mem _ (cζ L) (cGGi L))).smul_right _)
  have ck' : f.c * io (L.GGi * (L.ζbi * L.ζ)) = io (L.GGi * (L.ζbi * L.ζ)) * f.c :=
    comm_io fun i j => H.cl (H.le (hc i j)) ck
  have cW' : star (f.ee (Y - 1)) * io ((L.GG * L.ζi * L.ζbi) ^ f.N) =
      io ((L.GG * L.ζi * L.ζbi) ^ f.N) * star (f.ee (Y - 1)) :=
    comm_io fun i j => (H.cl (hse i j) (cWi L)).pow_right _
  have p1 : (L.GG * L.ζi * L.ζbi) ^ f.N * L.m0 Y * (L.ζ * L.ζb * L.GGi) ^ f.N =
      L.m0 Y - ((f.N : ℂ) * L.TT) • (L.ζbi * L.GGi) := by
    rw [mul_assoc, m0_mul_W_pow, ← mul_assoc, Wi_W_pow, one_mul]
  have p2 : (L.GG * L.ζi * L.ζbi) ^ f.N * (L.GGi * (L.ζbi * L.ζ)) * (L.ζ * L.ζb * L.GGi) ^ f.N =
      L.GGi * (L.ζbi * L.ζ) := by
    rw [mul_assoc, ((cl_comm L ck (cW L)).pow_right _).eq, ← mul_assoc, Wi_W_pow, one_mul]
  rw [FrameData.m, FrameData.di, FrameData.d, FrameData.l, star_add, star_mul, star_io', star_lowering_constant hS hY, sk, wt, wti,
    io_pow', io_pow', mul_add, add_mul]
  congr 1
  · calc f.ci * io ((L.GG * L.ζi * L.ζbi) ^ f.N) * io (L.m0 Y) * (io ((L.ζ * L.ζb * L.GGi) ^ f.N) * f.c)
        = f.ci * (io ((L.GG * L.ζi * L.ζbi) ^ f.N) * io (L.m0 Y) * io ((L.ζ * L.ζb * L.GGi) ^ f.N) * f.c) := by
          simp only [mul_assoc]
      _ = _ := by rw [io_mul', io_mul', p1, ← cX, ← mul_assoc, hf.c_ci.2, one_mul]
  · calc f.ci * io ((L.GG * L.ζi * L.ζbi) ^ f.N) * (star (f.ee (Y - 1)) * io (L.GGi * (L.ζbi * L.ζ))) *
          (io ((L.ζ * L.ζb * L.GGi) ^ f.N) * f.c)
        = f.ci * (io ((L.GG * L.ζi * L.ζbi) ^ f.N) * star (f.ee (Y - 1))) * io (L.GGi * (L.ζbi * L.ζ)) *
          io ((L.ζ * L.ζb * L.GGi) ^ f.N) * f.c := by simp only [mul_assoc]
      _ = f.ci * star (f.ee (Y - 1)) * ((io ((L.GG * L.ζi * L.ζbi) ^ f.N) * io (L.GGi * (L.ζbi * L.ζ)) *
          io ((L.ζ * L.ζb * L.GGi) ^ f.N)) * f.c) := by rw [← cW']; simp only [mul_assoc]
      _ = _ := by rw [io_mul', io_mul', p2, ← ck']; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NormalFormRelations
