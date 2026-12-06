-- Prove2me | solution 1 for GlobalTheory.TorFinKill.rho_kill_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:48.149662+00:00
-- url     : https://prove2.me/submissions/2bfcc487-163f-4fe4-8451-2af5506c65af

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
import Theorems.hex_ab.hex_4e.Thm_GlobalTheory_TorFinKill_isUni_exp
import Theorems.hex_cf.hex_04.Thm_GlobalTheory_TorFinKill_isSkew_real_smul
import Theorems.hex_bd.hex_f3.Thm_GlobalTheory_TorFinKill_rho_apply_eq_deriv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3b.hex_aa.Thm_GlobalTheory_T_nilradical_adjoint_exp_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]
namespace GlobalTheory.TorFinKill
theorem _root_.solution {J : Matrix (Fin n) (Fin n) ℂ} (hJh : Jᴴ = J) (hJ : IsUnit J.det)
    {s : Matrix (Fin n) (Fin n) ℂ → G} (hs : IsMulOn J s)
    {ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s)} (hρ : IsRightDer J s ρ) {x : Fin n → ℂ}
    {N : Subgroup G} (hN : ∀ u, IsUni J u → u - 1 ∈ nilRad J x → s u ∈ N)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsSkew J Z) (hZn : Z ∈ nilRad J x) {f : smLoc J s} (hf : IsLeftInv N f) :
    (ρ Z f).1 1 = 0 := by
  rw [rho_apply_eq_deriv hs hρ hZ]
  have hc : (fun τ : ℝ => f.1 (1 * lineOf s Z τ)) = fun _ => f.1 1 := by
    funext τ
    have hmem : lineOf s Z τ ∈ N := by
      refine hN _ (isUni_exp hJ (isSkew_real_smul hZ τ)) ?_
      exact (GlobalTheory.T.nilradical_adjoint_exp_stable n J hJh hJ x _ (Submodule.smul_of_tower_mem _ τ hZn)).2
    rw [one_mul, ← mul_one (lineOf s Z τ), hf _ hmem]
  rw [hc, deriv_const]
end GlobalTheory.TorFinKill
