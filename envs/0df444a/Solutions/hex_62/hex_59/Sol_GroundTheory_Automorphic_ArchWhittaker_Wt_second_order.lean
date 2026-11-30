-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.Wt_second_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:52.044152+00:00
-- url     : https://prove2.me/submissions/02592758-3c20-45d5-80c3-ce2687b1e83b

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
import Theorems.hex_50.hex_61.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_smul
import Theorems.hex_98.hex_4a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt
import Theorems.hex_8e.hex_78.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_Rop
import Theorems.hex_66.hex_3b.Thm_GroundTheory_Automorphic_ArchWhittaker_Rop_mem
import Theorems.hex_d5.hex_91.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_Rop
import Theorems.hex_e2.hex_d1.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_Lop
import Theorems.hex_c9.hex_39.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_bT
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
variable (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ} (hψ : HasDerivAt ψ β 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {k : ℤ} {v : H} (hv : IsSm σ v) (hk : v ∈ weightSpace σ k) {α : ℂ}
    (hα : Lop σ (Rop σ v) = α • v) (t : ℝ) :
    Wt σ l (dπ σ lH (dπ σ lH v)) t = 2 * Wt σ l (dπ σ lH v) t +
      (α + (bT β t + k) * (bT β t + k + 2) - 2 * bT β t) * Wt σ l v t := by
  have hR := isSm_Rop hv
  have hRk : Rop σ v ∈ weightSpace σ (k + 2) := Rop_mem hv hk

  have d1 := hasDerivAt_Wt hl hR t
  have d2 : HasDerivAt (Wt σ l (Rop σ v))
      (Wt σ l (dπ σ lH (dπ σ lH v)) t + (2 * bT β t * Wt σ l v t +
        (bT β t + k) * Wt σ l (dπ σ lH v) t)) t := by
    have e : Wt σ l (Rop σ v) = fun s => Wt σ l (dπ σ lH v) s + (bT β s + k) * Wt σ l v s := by
      funext s; exact Wt_Rop hl hψ hW hv hk s
    rw [e]
    exact (hasDerivAt_Wt hl (isSm_dπ σ hv lH) t).add
      (((hasDerivAt_bT hl hψ hW t).add_const (k : ℂ)).mul (hasDerivAt_Wt hl hv t)) |>.congr_deriv
        (by ring)
  have hd := d1.unique d2
  have hL := Wt_Lop hl hψ hW hR hRk t
  rw [hα, Wt_smul hv, hd, Wt_Rop hl hψ hW hv hk t] at hL
  push_cast at hL
  linear_combination -hL
end GroundTheory.Automorphic.ArchWhittaker
