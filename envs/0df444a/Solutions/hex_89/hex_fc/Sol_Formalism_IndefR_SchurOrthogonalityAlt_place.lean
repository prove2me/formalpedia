-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:55.800009+00:00
-- url     : https://prove2.me/submissions/d7dacee3-52fa-4ff1-bc9c-57152b65b646

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_54.hex_b4.Thm_Formalism_IndefR_SchurOrthogonalityAlt_polar
import Theorems.hex_e7.hex_e1.Thm_Formalism_IndefR_SchurOrthogonalityAlt_to_square_integrable_apply
import Theorems.hex_6e.hex_3a.Thm_Formalism_IndefR_SchurOrthogonalityAlt_inner_toLp
import Theorems.hex_bb.hex_94.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sobCont_add
import Theorems.hex_70.hex_af.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sobCont_smul
import Theorems.hex_10.hex_d7.Thm_Formalism_IndefR_SchurOrthogonalityAlt_piR_norm
import Theorems.hex_cc.hex_15.Thm_Formalism_IndefR_SchurOrthogonalityAlt_commutant_scalar
import Theorems.hex_39.hex_b7.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sm_dense
import Theorems.hex_5e.hex_d6.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sm_stable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (M : DSModel V S)
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {M θ} {J : Set (GA D V)} {χ : GA D V → ℂ} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
set_option maxHeartbeats 1000000
open Classical
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (hSC : Formalism.IndefR.Leaf.SchurClosable) (hR : RightRegularUnitary V θ μ 𝓕)
    (hcl : ClosableInSquareIntegrable M θ μ 𝓕) (hθ : IsInfFam θ) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ)
    {T T' : MMap M} (hT : GoodMap θ M μ 𝓕 T) (hT' : GoodMap θ M μ 𝓕 T') (τ : D.what₂.Tau) (v v' : M.Vec) :
    ∃ c : ℂ, ∀ x y : M.sm τ, ∫ g in 𝓕, star (T (Function.update v τ x) g) * T' (Function.update v' τ y) g ∂μ =
      c * ⟪(x : M.H τ), (y : M.H τ)⟫_ℂ := by
  haveI : CompleteSpace (M.H τ) := (M.ds τ).1
  obtain ⟨π', hπ'n, hπ'⟩ := hR hθ hμ h𝓕 τ
  have h₁ : ∀ w, MemLp (T.toLinearMap v τ w) 2 (μ.restrict 𝓕) := fun w => hT.l2 _
  have h₂ : ∀ w, MemLp (T'.toLinearMap v' τ w) 2 (μ.restrict 𝓕) := fun w => hT'.l2 _
  have hab : ∀ a b : ℂ, ∀ w, MemLp ((a • T.toLinearMap v τ + b • T'.toLinearMap v' τ) w) 2 (μ.restrict 𝓕) :=
    fun a b w => ((h₁ w).const_smul a).add ((h₂ w).const_smul b)
  have hcomb : ∀ a b : ℂ, toL2 (a • T.toLinearMap v τ + b • T'.toLinearMap v' τ) (hab a b) =
      a • toL2 (T.toLinearMap v τ) h₁ + b • toL2 (T'.toLinearMap v' τ) h₂ := by
    intro a b
    apply LinearMap.ext
    intro w
    show (hab a b w).toLp _ = a • (h₁ w).toLp _ + b • (h₂ w).toLp _
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (by simp))
  obtain ⟨c, hc⟩ := polar (toL2 (T.toLinearMap v τ) h₁) (toL2 (T'.toLinearMap v' τ) h₂)
    (fun x y : M.sm τ => ⟪(x : M.H τ), (y : M.H τ)⟫_ℂ) (fun a b => by
      rw [← hcomb a b]
      generalize hab a b = hL
      generalize hLdef : a • T.toLinearMap v τ + b • T'.toLinearMap v' τ = L at hL ⊢
      have hLw : ∀ w : M.sm τ, L w = a • T (Function.update v τ w) + b • T' (Function.update v' τ w) := by
        intro w; rw [← hLdef]; rfl
      have hleft : ∀ (w : M.sm τ), ∀ γ ∈ GQ V, ∀ z, L w (γ * z) = L w z := by
        intro w γ hγ z
        rw [hLw, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
          hT.left _ γ hγ z, hT'.left _ γ hγ z]
      have hequiv : ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ w w' : M.sm τ, (w' : M.H τ) = M.rep τ g w →
          L w' = rTr V (atTau θ V τ g) (L w) := by
        intro g hg w w' hw
        have e1 := hT.equiv τ g hg (Function.update v τ w) w' (by rw [Function.update_self]; exact hw)
        have e2 := hT'.equiv τ g hg (Function.update v' τ w) w' (by rw [Function.update_self]; exact hw)
        rw [Function.update_idem] at e1 e2
        rw [hLw, hLw, e1, e2]
        rfl
      have hcont : ∀ z, ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧ ∀ w : M.sm τ, ℓ w = L w z := by
        intro z
        obtain ⟨ℓ₁, hℓ₁, e₁⟩ := hT.cont τ v z
        obtain ⟨ℓ₂, hℓ₂, e₂⟩ := hT'.cont τ v' z
        refine ⟨a • ℓ₁ + b • ℓ₂, sobCont_add (sobCont_smul a hℓ₁) (sobCont_smul b hℓ₂), fun w => ?_⟩
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, e₁, e₂, hLw]
        rfl
      have hint : ∀ (g : Gt V τ) (x : M.sm τ) (hx : piR M τ g x ∈ M.sm τ),
          toL2 L hL ⟨piR M τ g x, hx⟩ = π' g (toL2 L hL x) := by
        intro g x hx
        obtain ⟨hF', he⟩ := hπ' g (L x) (hleft x) (hL x)
        rw [to_square_integrable_apply, to_square_integrable_apply, he]
        exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (hequiv (gm g) (gm_mem g) x ⟨piR M τ g x, hx⟩ rfl))
      have hcv : ∀ w : M.sm τ, Continuous (L w) := by
        intro w; rw [hLw]; exact ((hT.cv _).const_smul a).add ((hT'.cv _).const_smul b)
      have hclo := hcl hθ hμ h𝓕 τ L hL hleft hequiv hcont hcv
      have hclo' : ∀ (u : ℕ → M.sm τ) (y : Lp ℂ 2 (μ.restrict 𝓕)),
          Tendsto (fun n => (u n : M.H τ)) atTop (𝓝 0) → Tendsto (fun n => toL2 L hL (u n)) atTop (𝓝 y) →
            y = 0 := by
        intro u y h1 h2
        simp only [to_square_integrable_apply] at h2
        exact hclo u y h1 h2
      obtain ⟨c, -, hc⟩ := hSC (Gt V τ) (M.H τ) (Lp ℂ 2 (μ.restrict 𝓕)) (piR M τ) π' (piR_norm M τ) hπ'n
        (commutant_scalar M τ) (M.sm τ) (toL2 L hL) (sm_dense M τ) (fun g x hx => sm_stable M τ g hx)
        hint hclo'
      exact ⟨c, fun x y => hc x y⟩)
  refine ⟨c, fun x y => ?_⟩
  have e := hc x y
  rw [to_square_integrable_apply, to_square_integrable_apply, inner_toLp] at e
  exact e
end Formalism.IndefR.SchurOrthogonalityAlt
