-- Prove2me | solution 1 for GlobalTheory.GenericFrames.isMeagre_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:57:34.845848+00:00
-- url     : https://prove2.me/submissions/079bd5be-9c8c-4fc9-a9eb-59a4f5f3e362

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodMulVec
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlasStatement
import Definitions.hex_f7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsComponentOfModelChartsStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableHolomorphicFamiliesSmoothStatement
import Definitions.hex_3c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendstoStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Theorems.hex_b9.hex_10.Thm_GlobalTheory_AdaptedPeriods_exists_holPeriods_adapted
import Theorems.hex_32.hex_9a.Thm_GlobalTheory_FamRigid_ex_eq_of_level_group
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FrameNorm_frBor_of_triangular_period
import Theorems.hex_50.hex_39.Thm_GlobalTheory_FrameSign_im_neg_of_isPeriod
import Theorems.hex_fd.hex_61.Thm_GlobalTheory_GenericFrames_dictionary
import Theorems.hex_ce.hex_7d.Thm_GlobalTheory_GenericFrames_interior_rel
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_GenericFrames_isMeagre_translates
import Theorems.hex_76.hex_de.Thm_GlobalTheory_GenericFrames_isSigmaCompact_rel
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_PerBor_moveMat_mulVec
import Theorems.hex_14.hex_b8.Thm_GlobalTheory_PeriodLin_exists_period_mulVec
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_latMinkowski
import Theorems.hex_56.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_rmul_lact
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GenericFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem solution (U : Formalism.L2.PjFree.Unf Xo c σ r) (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (k : U.Comp) {A : Type} [CommRing A] [Algebra c.F A] (yA : FrPt Xo c A) {m : ℕ}
    {B : Set (Fin m → ℂ)} (φ : (Fin m → ℂ) → (A →ₐ[c.F] CAt σ)) (y : (Fin m → ℂ) → FrPt Xo c (CAt σ))
    (hB : IsOpen B) (hφ : ∀ a, DifferentiableOn ℂ (fun b => Formalism.L2.PjFree.toC (φ b a)) B)
    (hy : ∀ b ∈ B, FrMap (φ b) yA (y b))
    (hmono : ∀ b ∈ B, ∀ b' ∈ B, ∀ t, FrBor t (y b) (y b') → φ b = φ b') (a : A)
    (hne : ∀ b ∈ B, ∃ᶠ b' in 𝓝 b, Formalism.L2.PjFree.toC (φ b' a) ≠ 0) :
    IsMeagre {x | ∃ hx : x ∈ (U.X k).dom, ∃ b ∈ B, Formalism.L2.PjFree.toC (φ b a) = 0 ∧
      ∃ t, FrBor t (U.un k ⟨x, hx⟩) (y b)} := by
  obtain ⟨hr, hty, -, hfib, -, g, e, F, ik, ψ, hef, hun⟩ := hU
  obtain ⟨-, hmul, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  have loc : ∀ b₀ ∈ B, ∃ B' ∈ 𝓝[B] b₀, IsMeagre {x | ∃ hx : x ∈ (U.X k).dom, ∃ b ∈ B',
      Formalism.L2.PjFree.toC (φ b a) = 0 ∧ ∃ t, FrBor t (U.un k ⟨x, hx⟩) (y b)} := by
    intro b₀ hb₀
    obtain ⟨B', k', P, hB', hb', hs, hP, hyP⟩ :=
      GlobalTheory.AdaptedPeriods.exists_holPeriods_adapted E H Dw l Xo c σ g e F A yA m B φ y hB hφ hy b₀ hb₀
    refine ⟨B', mem_nhdsWithin_of_mem_nhds (hB'.mem_nhds hb'), ?_⟩
    rcases Set.eq_empty_or_nonempty {x | ∃ hx : x ∈ (U.X k).dom, ∃ b ∈ B',
      Formalism.L2.PjFree.toC (φ b a) = 0 ∧ ∃ t, FrBor t (U.un k ⟨x, hx⟩) (y b)} with h0 | ⟨x₁, hx₁, b₁, hb₁, -, t₁, ht₁⟩
    · rw [h0]
      exact IsMeagre.empty
    obtain ⟨P₁, hP₁, hP₁', hu₁, -⟩ := hun k ⟨x₁, hx₁⟩
    obtain rfl : ik k = k' := F.disj _ _ _ _ hP₁' (hP.1 b₁ hb₁) (hu₁.symm.trans (ht₁.1.symm.trans (hyP b₁ hb₁).1))
    obtain ⟨idx, hper, hsupp, honto⟩ := dictionary c σ e _ (U.X k) (ψ k) hσ (F.sig _).1 (F.sig _).2 hr
      (hty k).1 (hty k).2 (hef k) (GlobalTheory.FrameSign.im_neg_of_isPeriod E H Dw l c σ g e _ r (U.X k) (ψ k) hσ hr
        (hty k).1 (hty k).2 (hef k) x₁ hx₁ P₁ hP₁ hP₁')
    let T : Fin g → Fin g → Prop := fun j j' => (e j).1 = (e j').1 ∧ ((e j).2 : ℕ) ≤ (e j').2
    let ρ : (F.Di (ik k)).La → Fin r → E := fun v => ψ k v
    have hbor : ∀ x (hx : x ∈ (U.X k).dom), ∀ b ∈ B', ∀ h, Rel (U.X k) idx ρ T x (P b) h →
        IsUnit h.det ∧ ∃ t, FrBor t (U.un k ⟨x, hx⟩) (y b) := by
      intro x hx b hb h hh
      obtain ⟨P₀, hP₀, hP₀', hux, hud, -⟩ := hun k ⟨x, hx⟩
      have hPS : ∀ v, P₀ v = h *ᵥ P b v := fun v => funext fun j => (hP₀ v j).trans ((hper _ _ j).trans (hh.2 v j))
      obtain ⟨t, ht, -⟩ := GlobalTheory.FrameNorm.frBor_of_triangular_period E H Dw l Xo c σ g e F _ (P b) P₀ h (y b)
        (U.un k ⟨x, hx⟩) (hP.1 b hb) hP₀' hPS hh.1 (hyP b hb).1 hux (hyP b hb).2 hud
      exact ⟨(GlobalTheory.FamRigid.ex_eq_of_level_group GlobalTheory.latMinkowski E H Dw l Xo _ g _ F _ (P b) P₀
        (LinearEquiv.refl _ _) h (hP.1 b hb) hP₀' (fun _ _ => rfl) (fun a _ => ⟨0, by simp⟩)
        (fun a => ⟨0, by simp⟩) hPS).1, t, ht⟩
    have hPc : ∀ v, ContinuousOn (fun b => P b v) B' := fun v => (hP.2 v).continuousOn
    have h1 := isSigmaCompact_rel (U.X k) idx ρ T hB' (fun b => P b) hPc (fun b => Formalism.L2.PjFree.toC (φ b a))
      ((hφ a).continuousOn.mono hs)
    have h2 := interior_rel (U.X k) idx ρ T hB' (fun b => P b) hPc (fun b => Formalism.L2.PjFree.toC (φ b a))
      (fun v hv => ⟨(ψ k).symm ⟨v, hv⟩, by simp [ρ]⟩) (fun b hb => hne b (hs hb))
      (fun x₀ hx₀ b₀ hb₀ h hh b hb => by
        obtain ⟨P', hP', hP'e⟩ := GlobalTheory.PeriodLin.exists_period_mulVec E H _ g _ (P b) h (hP.1 b hb)
          (hbor x₀ hx₀ b₀ hb₀ h hh).1 (fun j j' hj => by rw [(hh.1 j j' hj).1])
        obtain ⟨x, hx, hxe⟩ := honto P' hP'
        exact ⟨x, hx, hh.1, fun v j => (hxe v j).trans (congrFun (hP'e v) j)⟩)
      (fun x hx b hb b' hb' h h' hh hh' => by
        obtain ⟨-, t, ht⟩ := hbor x hx b hb h hh
        obtain ⟨-, t', ht'⟩ := hbor x hx b' hb' h' hh'
        rw [hmono b (hs hb) b' (hs hb') _ (hmul _ _ _ _ _ (hinv _ _ _ ht) ht')])
    refine (isMeagre_translates (U.X k) h1 h2).mono ?_
    rintro x ⟨hx, b, hb, h0, t, ht⟩
    obtain ⟨x', hx', hxe⟩ := honto (P b) (hP.1 b hb)
    obtain ⟨-, t', ht'⟩ := hbor x' hx' b hb 1 ⟨fun j j' hj => by
      obtain rfl : j = j' := by
        by_contra hjj
        exact hj (Matrix.one_apply_ne hjj)
      exact ⟨rfl, le_rfl⟩, fun v j => by rw [Matrix.one_mulVec]; exact hxe v j⟩
    obtain ⟨γ, -, β, hβ, hxγ⟩ := (hfib k k ⟨x', hx'⟩ ⟨x, hx⟩).1 ⟨_, hmul _ _ _ _ _ ht' (hinv _ _ _ ht)⟩
    have hxγ' : x = rmul (lact γ x') β := eq_of_heq (Sigma.mk.inj hxγ).2
    refine Set.mem_iUnion.2 ⟨γ, rmul x' β, ⟨OrthogonalFrameDomain.rmul_mem_dom _ hx' hβ, b, hb, h0,
      PerBor.moveMat (U.X k).p0 idx β, hsupp β hβ, fun v j => ?_⟩, ?_⟩
    · exact congrFun (PerBor.moveMat_mulVec _ idx hβ (U.X k).Gm x' (ρ v) (P b v)
        (fun j => pc (U.X k) (rmul x' β) (ρ v) (idx j).1 (idx j).2) (fun j => (hxe v j).symm) (fun _ => rfl)) j
    · rw [hxγ', AR.Up.PairUnfoldPf.rmul_lact]
  choose! B' hB' hM using loc
  obtain ⟨s, hsB, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hB'
  refine (isMeagre_biUnion hsc fun b hb => hM b (hsB hb)).mono ?_
  rintro x ⟨hx, b, hb, h⟩
  obtain ⟨b₀, hb₀, hbb⟩ := Set.mem_iUnion₂.1 (hcov hb)
  exact Set.mem_iUnion₂.2 ⟨b₀, hb₀, hx, b, hbb, h⟩
