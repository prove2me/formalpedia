-- Prove2me | solution 1 for Formalism.L2.Col.nz_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:43.200148+00:00
-- url     : https://prove2.me/submissions/1d1da1d4-92b2-4095-adc6-11a4a183b2f4

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_06.hex_a8.Thm_Formalism_L2_Col_nz_base_be
import Theorems.hex_5c.hex_fa.Thm_Formalism_L2_Col_nzPt_N
import Theorems.hex_54.hex_ac.Thm_Formalism_L2_Col_nzPt_be
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} [NeZero n]
  {SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (a : GLG E n SG) (γ : UF E n) (h : GLG E n SG) (e : (γ, h) • nzPt a = nzPt a) :
    ∃ G : Matrix (Fin n) (Fin n) (𝓞 E), (∀ i j, algebraMap (𝓞 E) E (G i j) = γ.1 (Pi.single j 1) i) ∧
      ∀ w, (h w).1 * (a w).1 = (a w).1 * G.map (Ideal.Quotient.mk w.1.asIdeal) := by
  have eN : gmap γ.1 (nzPt a).1.N = (nzPt a).1.N := congrArg (fun d : DecoSet E n ∅ SG => d.1.N) e
  rw [nzPt_N] at eN
  have hmem : ∀ j, γ.1 (Pi.single j 1) ∈ stdLat E n := by
    intro j
    rw [← eN, mem_gmap, LinearEquiv.symm_apply_apply]
    have := single_mem_stdLat (E := E) (n := n) j 1
    rwa [map_one] at this
  choose G hG using fun j => (mem_stdLat _).1 (hmem j)
  refine ⟨Matrix.of fun i j => G j i, fun i j => hG j i, fun w => ?_⟩
  have eB : ∀ x, (h w).1.mulVec ((nzPt a).1.be w (γ.1.symm x)) = (nzPt a).1.be w x := fun x =>
    congrFun (congrFun (congrArg (fun d : DecoSet E n ∅ SG => d.1.be) e) w) x
  ext i j
  have h1 := congrFun (eB (γ.1 (Pi.single j 1))) i
  rw [LinearEquiv.symm_apply_apply, nzPt_be, nzPt_be] at h1
  have h2 : (Pi.single j 1 : Sp E n) = fun i => algebraMap (𝓞 E) E ((Pi.single j 1 : Fin n → 𝓞 E) i) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h3 : γ.1 (Pi.single j 1) = fun i => algebraMap (𝓞 E) E (G j i) := funext fun i => (hG j i).symm
  rw [h3, nz_base_be, h2, nz_base_be, Matrix.mulVec_mulVec] at h1
  have h4 : (fun i => Ideal.Quotient.mk w.1.asIdeal ((Pi.single j 1 : Fin n → 𝓞 E) i)) =
      (Pi.single j 1 : Fin n → 𝓞 E ⧸ w.1.asIdeal) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h4, Matrix.mulVec_single_one] at h1
  rw [Matrix.col_apply] at h1
  rw [h1, Matrix.mul_apply]
  rfl
end Formalism.L2.Col
