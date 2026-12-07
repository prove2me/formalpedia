-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Vf.eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:35.257196+00:00
-- url     : https://prove2.me/submissions/96ea5370-f0d9-4d24-82a2-496b88b16e97

import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Theorems.hex_a1.hex_17.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_std_ne_one
import Theorems.hex_d9.hex_34.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_tens_smul
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b6.hex_f5.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_injective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_5c.hex_3b.Thm_GlobalTheory_VacBridge_rho_acts_locCo
import Theorems.hex_2b.hex_59.Thm_PositivityTheory_ThKH_Iwas_mul_sg
import Theorems.hex_ae.hex_17.Thm_PositivityTheory_ThKH_Locrep_acts_res
import Theorems.hex_dc.hex_b5.Thm_PositivityTheory_ThKH_Locrep_evA_inA
import Theorems.hex_ab.hex_e5.Thm_PositivityTheory_ThKH_Locrep_ev_put
import Theorems.hex_97.hex_1e.Thm_PositivityTheory_ThKH_Locrep_exists_base
import Theorems.hex_17.hex_61.Thm_PositivityTheory_ThKH_Locrep_inv_putA
import Theorems.hex_10.hex_7c.Thm_PositivityTheory_ThKH_Locrep_res_mem
import Theorems.hex_1f.hex_d9.Thm_PositivityTheory_ThK_Vac_local_line
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Cone.Vf
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F} {κ : Type} [Fintype κ] (co : Darboux B κ)
    {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (Γ : Set W) (hAt : ∀ γ ∈ Γ, At (evFin F v) γ)
    (hΓ : ∀ z, At (evFin F v) z → (∀ γ ∈ Γ, ψ (B γ z) = 1) → z ∈ Γ) (χ : W → ℂ) {φ : (κ → Fv F v) → ℂ}
    (hs : φ ∈ SB _) (h0 : φ ≠ 0) (hφ : ∀ γ ∈ Γ, schr (psiAt ψ v) (locCo co v γ) φ = χ γ • φ)
    (T : Module.End ℂ ((κ → AF F) → ℂ)) (hp : ∀ Φ ∈ schA F κ, T Φ ∈ schA F κ)
    (ha : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ T ∈ (adeleClass F).adm κ) (A : W → W)
    (hi : ∀ w, ∀ Φ ∈ schA F κ, T (co.rho ψ w Φ) = co.rho ψ (A w) (T Φ)) (hw : ∀ u, sg v 1 • u = 0 → A u = u)
    (hA : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, A γ' = γ ∧ χ γ' = χ γ) : ∃ c : ℂ, Acts (evFin F v) T φ (c • φ) := by
  obtain ⟨r₀, x₀, h₀, h₁⟩ := exists_base κ v
  have ac : Acts (evFin F v) T φ (res v x₀ (T (tens (evFin F v) φ r₀))) := by
    refine acts_res v hψ.1 (std_ne_one hψ v) hψ.2.1 hp ha (fun w h1 h2 Φ hΦ => ?_) h₁ hs (h₀ φ hs)
    obtain ⟨u, rfl⟩ := co.e.surjective w
    have hu : sg v 1 • u = 0 := by
      apply co.e.injective
      rw [map_smul, map_zero]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change sg v 1 * (co.e u).1 i = 0
        rw [mul_comm, mul_sg, show evFin F v ((co.e u).1 i) = 0 from congrFun h1 i, zero_mul, map_zero]
      · change sg v 1 * (co.e u).2 i = 0
        rw [mul_comm, mul_sg, show evFin F v ((co.e u).2 i) = 0 from congrFun h2 i, zero_mul, map_zero]
    have := hi u Φ hΦ
    rwa [hw u hu] at this
  set φ' := res v x₀ (T (tens (evFin F v) φ r₀))
  have hs' : φ' ∈ SB _ := res_mem v x₀ (hp _ (h₀ φ hs).2)
  have rt : ∀ f : (κ → Fv F v) → ℂ, res v x₀ (tens (evFin F v) f r₀) = f := fun f => funext fun y => by
    change f (evA κ v (putA v x₀ y)) * r₀ (putA v x₀ y) = _
    rw [ev_put (evA_inA v), inv_putA v (h₀ φ hs).1, h₁, mul_one]
  obtain ⟨c, hc⟩ := local_line co hψ v Γ hAt hΓ χ hs hs' h0 hφ fun γ hγ => by
    obtain ⟨γ', hγ', e1, e2⟩ := hA γ hγ
    have a1 := GlobalTheory.VacBridge.rho_acts_locCo co ψ v γ (hAt γ hγ) φ' r₀ (h₀ _ hs')
    have a2 := GlobalTheory.VacBridge.rho_acts_locCo co ψ v γ' (hAt γ' hγ') φ r₀ (h₀ _ hs)
    have a3 := hi γ' _ (h₀ φ hs).2
    rw [a2, hφ γ' hγ', tens_smul, map_smul, e1, e2, ac r₀ (h₀ φ hs), a1, ← tens_smul] at a3
    rw [← rt (schr _ _ _), ← a3, rt]
  exact ⟨c, hc ▸ ac⟩
end PositivityTheory.ThKG.Loc.Cone.Vf
