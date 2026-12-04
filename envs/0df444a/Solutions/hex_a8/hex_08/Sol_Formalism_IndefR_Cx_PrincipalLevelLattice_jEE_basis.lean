-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.jEE_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:10:42.316015+00:00
-- url     : https://prove2.me/submissions/b7404ead-430f-42c5-b840-1c597b319030

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_e1.hex_79.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_cpt_single
import Theorems.hex_6d.hex_a5.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_rowsMap_bijective
import Theorems.hex_2c.hex_e1.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_jEE_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
variable {X b} {c : ℂ →+* ℂ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (X b)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (h2 : X.H2 cr b) (I : RowsId X b c E) (hn : 0 < X.nP b) (σ : K →+* ℂ) (hc : ∀ a, Bs.v0.embedding a = c (σ a)) :
    LinearIndependent ℂ (fun i => jEE X cr b h2 I hn σ hc (Pi.basisFun K (Fin ((lv (fc X.zs) b).dQ Bs.μ0)) i)) ∧
      Submodule.span ℂ (Set.range (fun i => jEE X cr b h2 I hn σ hc (Pi.basisFun K (Fin ((lv (fc X.zs) b).dQ Bs.μ0)) i))) = ⊤ := by
  have hf : (fun i => jEE X cr b h2 I hn σ hc (Pi.basisFun K (Fin ((lv (fc X.zs) b).dQ Bs.μ0)) i)) =
      fun i => rowsMap X cr b h2 I hn (Pi.single i 1) := by
    funext i
    rw [Pi.basisFun_apply, jEE_apply, cpt_single]
  have hsm : ∀ (z : ℂ) (w : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → ℂ), z • rowsMap X cr b h2 I hn w = rowsMap X cr b h2 I hn (c z • w) := by
    intro z w; rw [map_smulₛₗ, I.c_c]
  rw [hf]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp_rw [hsm, ← map_sum] at hg
    have h0 : ∑ j, c (g j) • (Pi.single j 1 : Fin ((lv (fc X.zs) b).dQ Bs.μ0) → ℂ) = 0 :=
      (rowsMap_bijective X cr b h2 I hn).1 (hg.trans (map_zero _).symm)
    have h1 := congrFun h0 i
    simpa [Finset.sum_apply, Pi.single_apply] using h1
  · rw [eq_top_iff]
    intro w _
    obtain ⟨y, rfl⟩ := (rowsMap_bijective X cr b h2 I hn).2 w
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => c (y i), ?_⟩
    simp_rw [hsm, I.c_c, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
end Formalism.IndefR.Cx.PrincipalLevelLattice
