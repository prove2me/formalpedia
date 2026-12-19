-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.Gd_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:26:40.888624+00:00
-- url     : https://prove2.me/submissions/c592eb35-70b1-433e-900e-cb867bcf92a1

import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Definitions.hex_f6.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_TrTranslate
import Theorems.hex_2b.hex_c6.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_comm_of
import Theorems.hex_8b.hex_49.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_finOne_hU
import Theorems.hex_0c.hex_6e.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_infOne_em
import Theorems.hex_96.hex_15.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_exists_X
import Theorems.hex_5d.hex_9a.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_Tr_translate
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_18.hex_00.Thm_Formalism_FrobeniusOrbits_Principal_comm_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_c2.hex_d0.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_Wo_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
open UpperTheory.ConvolutionTheory.RankTwoDescent
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
theorem _root_.solution {D : Dat ℚ E} {P : CuspSub E 2} {L N : ℕ} {φ : GL (Fin 2) (A E) → ℂ} (hG : Gd D P L N φ) (u : ℝ) :
    Gd D P L N (fun g => φ (g * hU D u)) := by
  obtain ⟨X, hX⟩ := exists_X D u
  have hc : ∀ k, finGL E 2 k * hU D u = hU D u * finGL E 2 k := by
    intro k
    rw [← hX, infGL_comm]
  refine ⟨hG.pos, hG.dvd, hG.same, Tr_translate hG.mem _, hG.pl, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h1, B, hB, hE⟩ := hG.fix w hw
    refine ⟨?_, B, hB, ?_⟩
    · intro g k hk
      have e : H.lc w k = finGL E 2 (locGL E 2 w k) := rfl
      change φ (g * H.lc w k * hU D u) = φ (g * hU D u)
      rw [e, mul_assoc, hc, ← mul_assoc, ← e]
      exact h1 _ k hk
    · intro g
      have e : (fun y => φ (g * finGL E 2 (locGL E 2 w y) * hU D u)) = fun y => φ (g * hU D u * finGL E 2 (locGL E 2 w y)) := by
        funext y
        rw [mul_assoc, hc, ← mul_assoc]
      change UpperTheory.V.Af.Smo.Eig w B fun y => φ (g * finGL E 2 (locGL E 2 w y) * hU D u)
      rw [e]
      exact hE (g * hU D u)
  · intro k hk g
    change φ (g * em E k * hU D u) = φ (g * hU D u)
    rw [mul_assoc, comm_of (finOne_hU D u) (infOne_em hk.1), ← mul_assoc]
    exact hG.lev k hk _
  · intro y x hne v hv
    rw [Wo_right, ← hX, mul_assoc, ← map_mul] at hne
    exact hG.supp y _ hne v hv
  · intro t ht hd y x
    rw [Wo_right, Wo_right, ← hX, mul_assoc, mul_assoc, ← map_mul]
    exact hG.tor t ht hd y _
end UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
