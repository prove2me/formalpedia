-- Prove2me | solution 1 for PI.LocCntLat.GE.glueEta_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:04:46.827301+00:00
-- url     : https://prove2.me/submissions/b99ed288-b924-470b-8639-4665207960c3

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Theorems.hex_b3.hex_0d.Thm_PI_LocCntLat_GE_h_expand
import Theorems.hex_34.hex_c4.Thm_PI_LocCntLat_GE_MMo_le
import Theorems.hex_cd.hex_78.Thm_PI_LocCntLat_GE_hermitian_span_orthogonal_W0
import Theorems.hex_aa.hex_af.Thm_PI_LocCntLat_GE_hermitian_W0_orthogonal_span
import Theorems.hex_cd.hex_11.Thm_PI_LocCntLat_GE_dwMk_eq_iff
import Theorems.hex_4b.hex_36.Thm_PI_LocCntLat_GE_prM
import Theorems.hex_d6.hex_74.Thm_PI_LocCntLat_GE_prN
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open PI PI.LocCntLat PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.LocCntLat.GE
theorem _root_.solution (M : Model F E) (r : ℕ) : GlueEta M r := by
  intro hOK V _ _ H t hg
  have hSD := hg.1.1
  have hLam : ∀ x y : V, x ∈ t.abelian₂ → y ∈ t.abelian₂ → H.h x y ∈ M.L.O := fun x y hx hy => (hSD.2.2 x).1 hx y hy
  have liftM : ∀ m : ↥(MMsharp H t), ∃ w : ↥(ThSharp H t (ThL H t)), (m : V) + w ∈ t.abelian₂ := by
    intro m
    obtain ⟨n, hn, hmn⟩ := prM hOK H t hg m m.2
    refine ⟨⟨n, hn, fun n' hn' => ?_⟩, hmn⟩
    have e := H.h_add_left (m : V) n n'
    rw [hermitian_span_orthogonal_W0 H t m.2.1 hn'.2, zero_add] at e
    rw [← e]
    exact hLam _ _ hmn hn'.1
  have liftW : ∀ w : ↥(ThSharp H t (ThL H t)), ∃ m : ↥(MMsharp H t), (m : V) + w ∈ t.abelian₂ := by
    intro w
    obtain ⟨m, hm, hmw⟩ := prN hOK H t hg w w.2
    exact ⟨⟨m, hm⟩, hmw⟩
  let G : Submodule M.L.O (↥(MMsharp H t) × ↥(ThSharp H t (ThL H t))) :=
    { carrier := {p | (p.1 : V) + (p.2 : V) ∈ t.abelian₂}
      add_mem' := fun {a b} ha hb => by
        show ((a.1 + b.1 : ↥(MMsharp H t)) : V) + ((a.2 + b.2 : ↥(ThSharp H t (ThL H t))) : V) ∈ t.abelian₂
        rw [Submodule.coe_add, Submodule.coe_add, add_add_add_comm]
        exact t.abelian₂.add_mem ha hb
      zero_mem' := by
        show ((0 : ↥(MMsharp H t)) : V) + ((0 : ↥(ThSharp H t (ThL H t))) : V) ∈ t.abelian₂
        rw [Submodule.coe_zero, Submodule.coe_zero, add_zero]
        exact t.abelian₂.zero_mem
      smul_mem' := fun c p hp => by
        show ((c • p.1 : ↥(MMsharp H t)) : V) + ((c • p.2 : ↥(ThSharp H t (ThL H t))) : V) ∈ t.abelian₂
        rw [Submodule.coe_smul, Submodule.coe_smul, ← smul_add]
        exact t.abelian₂.smul_mem c hp }
  let α : G →ₗ[M.L.O] DDt H t :=
    (Submodule.mkQ _).comp ((LinearMap.fst M.L.O _ _).comp G.subtype)
  let β : G →ₗ[M.L.O] DDW H t (ThL H t) :=
    (Submodule.mkQ _).comp ((LinearMap.snd M.L.O _ _).comp G.subtype)
  have hα : Function.Surjective α := by
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨w, hw⟩ := liftM m
    exact ⟨⟨(m, w), hw⟩, rfl⟩
  have hβ : Function.Surjective β := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, hm⟩ := liftW w
    exact ⟨⟨(m, w), hm⟩, rfl⟩
  have hker : LinearMap.ker α = LinearMap.ker β := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (Submodule.Quotient.mk p.val.1 : DDt H t) = 0 ↔
      (Submodule.Quotient.mk p.val.2 : DDW H t (ThL H t)) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.subtype_apply]
    have hp : (p.val.1 : V) + (p.val.2 : V) ∈ t.abelian₂ := p.2
    constructor
    · intro hm
      refine ⟨?_, p.val.2.2.1⟩
      have := t.abelian₂.sub_mem hp (MMo_le H t hg hm)
      rwa [add_sub_cancel_left] at this
    · intro hw
      have h1 : (p.val.1 : V) ∈ t.abelian₂ := by
        have := t.abelian₂.sub_mem hp hw.1
        rwa [add_sub_cancel_right] at this
      exact hg.2.2.2 _ h1 p.val.1.2.1
  let η : DDt H t ≃ₗ[M.L.O] DDW H t (ThL H t) :=
    (α.quotKerEquivOfSurjective hα).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (β.quotKerEquivOfSurjective hβ))
  have hη : ∀ g : G, η (α g) = β g := by
    intro g
    show (β.quotKerEquivOfSurjective hβ) (Submodule.quotEquivOfEq _ _ hker
      ((α.quotKerEquivOfSurjective hα).symm (α g))) = β g
    have e1 : (α.quotKerEquivOfSurjective hα).symm (α g) = Submodule.Quotient.mk g := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rw [e1, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have key : ∀ (m : ↥(MMsharp H t)) (w : ↥(ThSharp H t (ThL H t))),
      η (ddMk H t m) = dwMk H t _ w ↔ (m : V) + w ∈ t.abelian₂ := by
    intro m w
    obtain ⟨w0, hw0⟩ := liftM m
    have e : η (ddMk H t m) = dwMk H t _ w0 := hη ⟨(m, w0), hw0⟩
    rw [e, dwMk_eq_iff]
    constructor
    · rintro ⟨hl, -⟩
      have e2 : (m : V) + w = ((m : V) + w0) - ((w0 : V) - w) := by abel
      rw [e2]
      exact t.abelian₂.sub_mem hw0 hl
    · intro hmw
      refine ⟨?_, ?_⟩
      · have e2 : (w0 : V) - w = ((m : V) + w0) - ((m : V) + w) := by abel
        rw [e2]
        exact t.abelian₂.sub_mem hw0 hmw
      · exact (H.W0 t.f t.f').sub_mem w0.2.1 w.2.1
  refine ⟨η, key, fun m m' w w' h1 h2 => ?_⟩
  have := hLam _ _ ((key m w).1 h1) ((key m' w').1 h2)
  rw [h_expand, hermitian_span_orthogonal_W0 H t m.2.1 w'.2.1, hermitian_W0_orthogonal_span H t m'.2.1 w.2.1, add_zero, add_zero] at this
  exact this
end PI.LocCntLat.GE
