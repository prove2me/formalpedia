-- Prove2me | solution 1 for GlobalTheory.Member.AALev.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:55.121923+00:00
-- url     : https://prove2.me/submissions/e32e96d6-a469-4710-be16-57e29295fc47

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Theorems.hex_42.hex_64.Thm_GlobalTheory_Member_AALev_fv_smul
import Theorems.hex_93.hex_38.Thm_GlobalTheory_Member_AALev_fv_add
import Theorems.hex_1e.hex_dc.Thm_GlobalTheory_Member_AALev_fv_zero
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_Member_AALev_fv_mem_hat
import Theorems.hex_8c.hex_2a.Thm_GlobalTheory_Member_AALev_hat_smul_adele
import Theorems.hex_e0.hex_12.Thm_GlobalTheory_Member_AALev_inv_smul_mulHat
import Theorems.hex_4b.hex_a2.Thm_GlobalTheory_Member_AALev_mulHat_smul_int
import Theorems.hex_63.hex_d3.Thm_GlobalTheory_Member_AALev_mem_of_forall_mul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member GlobalTheory.Member.AALev
open GlobalTheory.AdLat
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Member.AALev
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) {A : FractionalIdeal (𝓞 E)⁰ E} (hA : A ≠ 0)
    (T : (Fin n → RA F E) →ₗ[RA F E] (Fin n → RA F E)) (M : ℕ) (I : Ideal (𝓞 E)) :
    (∀ b ∈ I, ∀ z ∈ hat F (L : Set (Fin n → E)), ∃ y ∈ hat F (L : Set (Fin n → E)),
        T (((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) : RA F E) • z) = M • y) ↔
      ∀ a ∈ I • Submodule.span (𝓞 E)
          {w | ∃ a : E, a ∈ A ∧ ∃ v, fv F v ∈ hat F (L : Set (Fin n → E)) ∧ w = a • v},
        ∃ w ∈ mulHat A (hat F (L : Set (Fin n → E))), T (fv F a) = M • w := by
  constructor
  · intro h a ha
    refine Submodule.smul_induction_on ha (fun b hb x hx => ?_) (fun x y hx hy => ?_)
    · have hx' : fv F x ∈ mulHat A (hat F (L : Set (Fin n → E))) := by
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, ha, v, hv, rfl⟩ := hx
          rw [fv_smul]
          exact AddSubgroup.subset_closure ⟨a, ha, _, hv, rfl⟩
        | zero => rw [fv_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [fv_add]; exact add_mem hx hy
        | smul c x _ hx =>
          change fv F ((c : E) • x) ∈ _
          rw [fv_smul]; exact mulHat_smul_int L A c hx
      change ∃ w ∈ _, T (fv F ((b : E) • x)) = M • w
      rw [fv_smul]
      generalize fv F x = w at hx'
      induction hx' using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨a, ha, z, hz, rfl⟩ := hz
        obtain ⟨y, hy, e⟩ := h b hb z hz
        refine ⟨_, AddSubgroup.subset_closure ⟨a, ha, y, hy, rfl⟩, ?_⟩
        rw [smul_comm, map_smul, e, smul_comm]
      | zero => exact ⟨0, zero_mem _, by rw [smul_zero, map_zero, smul_zero]⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', hx', e⟩ := hx
        obtain ⟨y', hy', e'⟩ := hy
        exact ⟨x' + y', add_mem hx' hy', by rw [smul_add, map_add, e, e', smul_add]⟩
      | neg x _ hx =>
        obtain ⟨x', hx', e⟩ := hx
        exact ⟨-x', neg_mem hx', by rw [smul_neg, map_neg, e, smul_neg]⟩
    · obtain ⟨x', hx', e⟩ := hx
      obtain ⟨y', hy', e'⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', by rw [fv_add, map_add, e, e', smul_add]⟩
  · intro h b hb z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨c, hc, x, hx, rfl⟩ := hz
      have h1 : T (fv F ((b : E) • x)) ∈ (hat F (L : Set (Fin n → E))).map (nsmulAddMonoidHom M) := by
        refine mem_of_forall_mul hA _ _ fun a' ha' a ha => ?_
        obtain ⟨w, hw, e⟩ := h (b • (a • x))
          (Submodule.smul_mem_smul hb (Submodule.subset_span ⟨a, ha, x, fv_mem_hat _ hx, rfl⟩))
        refine ⟨_, inv_smul_mulHat L hA ha' hw, ?_⟩
        have e2 : (b • (a • x) : Fin n → E) = a • ((b : E) • x) := smul_comm (b : E) a x
        rw [e2, fv_smul, map_smul] at e
        rw [e, smul_comm]
        rfl
      obtain ⟨y, hy, e⟩ := h1
      refine ⟨_, hat_smul_adele _ c hc hy, ?_⟩
      have e3 : (fun i => c ⊗ₜ[F] x i : Fin n → RA F E) = (c ⊗ₜ[F] (1 : E) : RA F E) • fv F x := by
        funext i
        change _ = (c ⊗ₜ[F] (1 : E) : RA F E) * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ x i
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [e3, smul_comm, map_smul, ← fv_smul, ← e, smul_comm M]
      rfl
    | zero => exact ⟨0, zero_mem _, by rw [smul_zero, map_zero, smul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', e⟩ := hx
      obtain ⟨y', hy', e'⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', by rw [smul_add, map_add, e, e', smul_add]⟩
    | neg x _ hx =>
      obtain ⟨x', hx', e⟩ := hx
      exact ⟨-x', neg_mem hx', by rw [smul_neg, map_neg, e, smul_neg]⟩
end GlobalTheory.Member.AALev
