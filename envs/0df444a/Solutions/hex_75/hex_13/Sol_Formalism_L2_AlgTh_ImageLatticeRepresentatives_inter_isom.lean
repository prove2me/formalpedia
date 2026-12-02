-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.inter_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:47:47.854281+00:00
-- url     : https://prove2.me/submissions/0b4647d1-170e-48d0-8302-1b17824b6106

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_84.hex_b3.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_relIdx_eq_card
import Theorems.hex_aa.hex_c6.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_mem_imgLat
import Theorems.hex_d8.hex_57.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_isReps_img
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_99.hex_6a.Thm_Formalism_L2_Th1_H_opUIsom
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution (H : Sesq V) (H' : Sesq W) (hH : IsHerm H) (hH' : IsHerm H') (g : V ≃ₗ[ℂ] W)
    (hg : IsIsom H H' (g : V →ₗ[ℂ] W)) (α' : W → ℂ) (A B : AddSubgroup V)
    (hα' : IsSemiChar H' (imgLat (g : V →ₗ[ℂ] W) B) α') (hAB : relIdx A B ≠ 0)
    (G : W → ℂ) (hG : G ∈ fixedBy H' α' (imgLat (g : V →ₗ[ℂ] W) A)) (z : V) :
    inter H (fun x => α' (g x)) A B (fun v => G (g v)) z =
      inter H' α' (imgLat (g : V →ₗ[ℂ] W) A) (imgLat (g : V →ₗ[ℂ] W) B) G (g z) := by
  classical
  obtain ⟨S, hS⟩ := (Formalism.L2.Th1.H.repsExist _ A B hAB).1
  have hS' := isReps_img g hS
  have hmem : ∀ (Λ : AddSubgroup V) (x : V), x ∈ Λ → g x ∈ imgLat (g : V →ₗ[ℂ] W) Λ := by
    intro Λ x hx
    rw [mem_imgLat, LinearEquiv.symm_apply_apply]; exact hx
  have hαV : IsSemiChar H B (fun x => α' (g x)) := by
    refine ⟨fun x hx => hα'.1 _ (hmem B x hx), fun x hx y hy => ?_⟩
    have h1 := hα'.2 _ (hmem B x hx) _ (hmem B y hy)
    have h2 : altE H' (g x) (g y) = altE H x y := by
      simp only [altE]; rw [show H' (g x) (g y) = H x y from hg x y]
    simp only [map_add]
    rw [h1, h2]
  have hGV : (fun v => G (g v)) ∈ fixedBy H (fun x => α' (g x)) A := by
    intro x hx z
    have hI := Formalism.L2.Th1.H.opUIsom V W H H' (g : V →ₗ[ℂ] W) hg x G z
    simp only [LinearEquiv.coe_coe] at hI
    simp only
    rw [hI]
    exact hG _ (hmem A x hx) (g z)
  rw [Formalism.L2.Th1.H.interReps _ _ hH _ _ _ hαV _ hGV _ hS z,
    Formalism.L2.Th1.H.interReps _ _ hH' _ _ _ hα' _ hG _ hS' (g z),
    relIdx_eq_card hS, relIdx_eq_card hS', Finset.card_image_of_injective _ g.injective]
  congr 1
  simp only [sumU]
  rw [Finset.sum_image (fun x _ y _ hxy => g.injective hxy)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hI := Formalism.L2.Th1.H.opUIsom V W H H' (g : V →ₗ[ℂ] W) hg x G z
  simp only [LinearEquiv.coe_coe] at hI
  rw [hI]
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
