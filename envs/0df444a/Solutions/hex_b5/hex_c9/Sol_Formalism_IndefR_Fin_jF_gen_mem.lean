-- Prove2me | solution 1 for Formalism.IndefR.Fin.jF_gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:39:17.709145+00:00
-- url     : https://prove2.me/submissions/2bbf0418-7f0e-4c3c-af85-5246f953b02d

import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Theorems.hex_3a.hex_d2.Thm_Formalism_IndefR_Fin_jF_tmul
import Theorems.hex_ed.hex_e9.Thm_Formalism_IndefR_Fin_gen_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
set_option maxHeartbeats 1600000
namespace Formalism.IndefR.Fin
theorem _root_.solution (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
    (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) {z : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D)
    {c : D.host.E} (hc : c ∈ D.host.AA) {s : Fin S.rank → D.host.E} (hs : s ∈ ΛS) {t : Fin T.rank → D.host.E}
    (ht : t ∈ ΛT) :
    (Matrix.of fun i j => jF D z * ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j)) : WO S T) ∈
      latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨β, hβ, y, rfl⟩ := hx
    have hyc : (y : D.host.E) * c ∈ D.host.AA := by
      have := Submodule.smul_mem (D.host.AA : Submodule (𝓞 D.host.E) D.host.E) y hc
      rwa [Algebra.smul_def] at this
    have hm : (Matrix.of fun i j => jF D (β ⊗ₜ[D.host.F] (y : D.host.E)) *
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j)) : WO S T) =
        Matrix.of fun i j => pairA D.host.F 0 β ⊗ₜ[D.host.F] ((y : D.host.E) * c * t i * ∑ k, star (s k) * S.gram k j) := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, jF_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc, mul_assoc,
        mul_assoc]
    rw [hm]
    exact gen_mem S T ΛS ΛT hβ hyc hs ht
  | zero =>
    have hm : (Matrix.of fun i j => jF D 0 *
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j)) : WO S T) = 0 := by
      ext i j; rw [Matrix.of_apply, map_zero, zero_mul]; rfl
    rw [hm]; exact zero_mem _
  | add x y _ _ hx hy =>
    have hm : (Matrix.of fun i j => jF D (x + y) *
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j)) : WO S T) =
        (Matrix.of fun i j => jF D x * ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j))) +
        (Matrix.of fun i j => jF D y * ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j))) := by
      ext i j; rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, map_add, add_mul]
    rw [hm]; exact add_mem hx hy
  | neg x _ hx =>
    have hm : (Matrix.of fun i j => jF D (-x) *
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j)) : WO S T) =
        -(Matrix.of fun i j => jF D x * ((1 : AF D.host.F) ⊗ₜ[D.host.F] (c * t i * ∑ k, star (s k) * S.gram k j))) := by
      ext i j; rw [Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply, map_neg, neg_mul]
    rw [hm]; exact neg_mem hx
end Formalism.IndefR.Fin
