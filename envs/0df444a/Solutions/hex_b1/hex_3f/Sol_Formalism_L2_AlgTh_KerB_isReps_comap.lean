-- Prove2me | solution 1 for Formalism.L2.AlgTh.KerB.isReps_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:38:14.681857+00:00
-- url     : https://prove2.me/submissions/f09f05c4-f002-467a-9443-4a7b9a5d6710

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
open Formalism.L2.AlgTh.KerB
open Formalism.L2.Th1.H (matH Sesq altE IsHerm IsPosDef IsLat IsReps IsSelfDual opU sumU alphaQ qOf taylorMv Th)
open Formalism.L2.Ker (VCx DVar HV alV desc derivAt0 jetC)
variable {T : Type} [Fintype T] [DecidableEq T] {a b : ℕ}
namespace Formalism.L2.AlgTh.KerB
theorem _root_.solution {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [DecidableEq V]
    (g : V ≃ₗ[ℂ] W) (L₁ L₂ : AddSubgroup W) (S : Finset W) (h : IsReps L₁ L₂ S) :
    IsReps (L₁.comap g.toLinearMap.toAddMonoidHom) (L₂.comap g.toLinearMap.toAddMonoidHom) (S.image g.symm) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    show g (g.symm s) ∈ L₂
    rw [LinearEquiv.apply_symm_apply]
    exact h1 s hs
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hg : g (g.symm s - g.symm t) ∈ L₁ := hxy
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hg
    rw [h2 s hs t ht hg]
  · intro y hy
    obtain ⟨s, hs, hys⟩ := h3 (g y) hy
    refine ⟨g.symm s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    show g (y - g.symm s) ∈ L₁
    rw [map_sub, LinearEquiv.apply_symm_apply]
    exact hys
end Formalism.L2.AlgTh.KerB
