-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat3.base_eigenvalue_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:28.964673+00:00
-- url     : https://prove2.me/submissions/9617f8df-3640-4f8d-a33f-1eab212af782

import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face3 D A3}
open Formalism.IndefR.Links.RealDat3
variable (R : RealDat3 D A3 Ks)
variable {R}
namespace Formalism.IndefR.Links.RealDat3
theorem _root_.solution {i t p} (l l' : ℝ) (h : R.Eig0 i t p l) (h' : R.Eig0 i t p l') : l = l' := by
  obtain ⟨hb, hl⟩ := h
  obtain ⟨-, hl'⟩ := h'
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hxx : (l : ℂ) • x = (l' : ℂ) • x := (hl x hx).symm.trans (hl' x hx)
  have hc : (l : ℂ) = (l' : ℂ) := by
    by_contra hne
    apply hx0
    have hne' : (l : ℂ) - (l' : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have h0 : ((l : ℂ) - (l' : ℂ)) • x = 0 := by rw [sub_smul, hxx, sub_self]
    calc x = ((l : ℂ) - (l' : ℂ))⁻¹ • (((l : ℂ) - (l' : ℂ)) • x) := by
          rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
      _ = 0 := by rw [h0, smul_zero]
  exact_mod_cast hc
end Formalism.IndefR.Links.RealDat3
