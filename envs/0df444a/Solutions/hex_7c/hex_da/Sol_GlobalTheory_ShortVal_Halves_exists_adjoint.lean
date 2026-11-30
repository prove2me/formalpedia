-- Prove2me | solution 1 for GlobalTheory.ShortVal.Halves.exists_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:38.46655+00:00
-- url     : https://prove2.me/submissions/caf7b911-055a-4505-b1d5-d0444c096da9

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalvesFreeAndAdjoint
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortVal GlobalTheory.ShortVal.Halves
namespace GlobalTheory.ShortVal.Halves
theorem _root_.solution {R P Q Z : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup Z] (s : R → R) (B : P → Q → Z) (hadd : ∀ u v w, B u (v + w) = B u v + B u w)
    (hbal : ∀ a u v, B u (a • v) = B (s a • u) v)
    (hnd : ∀ v w, (∀ u, B u v = B u w) → v = w)
    (hrep : ∀ (g : P →ₗ[R] P) (v : Q), ∃ w, ∀ u, B (g u) v = B u w) :
    ∃ adj : (P ≃ₗ[R] P) → (Q ≃ₗ[R] Q), (∀ g g', adj (g * g') = adj g' * adj g) ∧
      ∀ (k : Q ≃ₗ[R] Q) (g : P ≃ₗ[R] P), (∀ u v, B (g u) v = B u (k v)) ↔ k = adj g := by
  classical
  choose st hst using hrep
  have hsm : ∀ (g : P →ₗ[R] P) (a : R) (v : Q), st g (a • v) = a • st g v := by
    intro g a v
    refine hnd _ _ fun u => ?_
    rw [← hst g (a • v) u, hbal, ← map_smul g, hst g v (s a • u), ← hbal]
  have had : ∀ (g : P →ₗ[R] P) (v w : Q), st g (v + w) = st g v + st g w := by
    intro g v w
    refine hnd _ _ fun u => ?_
    rw [← hst g (v + w) u, hadd, hadd, ← hst g v u, ← hst g w u]
  have hcomp : ∀ (g h : P →ₗ[R] P) (v : Q), st (g ∘ₗ h) v = st h (st g v) := by
    intro g h v
    refine hnd _ _ fun u => ?_
    rw [← hst (g ∘ₗ h) v u, LinearMap.comp_apply, hst g v (h u), hst h (st g v) u]
  have hid : ∀ v : Q, st LinearMap.id v = v := by
    intro v
    refine hnd _ _ fun u => ?_
    rw [← hst LinearMap.id v u, LinearMap.id_apply]
  let T : (P →ₗ[R] P) → (Q →ₗ[R] Q) := fun g => ⟨⟨st g, had g⟩, hsm g⟩
  have hT : ∀ g v, T g v = st g v := fun _ _ => rfl
  have hinv : ∀ g : P ≃ₗ[R] P, ∀ v, T g (T g.symm v) = v := by
    intro g v
    rw [hT, hT, ← hcomp]
    have h1 : (g.symm : P →ₗ[R] P) ∘ₗ (g : P →ₗ[R] P) = LinearMap.id := LinearMap.ext fun x => by simp
    rw [h1, hid]
  have hinv' : ∀ g : P ≃ₗ[R] P, ∀ v, T g.symm (T g v) = v := by
    intro g v
    rw [hT, hT, ← hcomp]
    have h1 : (g : P →ₗ[R] P) ∘ₗ (g.symm : P →ₗ[R] P) = LinearMap.id := LinearMap.ext fun x => by simp
    rw [h1, hid]
  let adj : (P ≃ₗ[R] P) → (Q ≃ₗ[R] Q) := fun g =>
    LinearEquiv.ofLinear (T g) (T g.symm) (LinearMap.ext (hinv g)) (LinearMap.ext (hinv' g))
  have hadj : ∀ g v, adj g v = st g v := fun _ _ => rfl
  refine ⟨adj, fun g g' => ?_, fun k g => ⟨fun h => ?_, ?_⟩⟩
  · refine LinearEquiv.ext fun v => ?_
    rw [LinearEquiv.mul_apply, hadj, hadj, hadj, ← hcomp]
    congr 1
  · refine LinearEquiv.ext fun v => hnd _ _ fun u => ?_
    rw [hadj, ← h u v]
    exact hst _ v u
  · rintro rfl u v
    rw [hadj]
    exact hst _ v u
end GlobalTheory.ShortVal.Halves
