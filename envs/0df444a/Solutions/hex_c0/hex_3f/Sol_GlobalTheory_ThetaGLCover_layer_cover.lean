-- Prove2me | solution 1 for GlobalTheory.ThetaGLCover.layer_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:03:53.875463+00:00
-- url     : https://prove2.me/submissions/d2757418-df5f-4ffc-83bb-b2ee9eafa1fd

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingTopEmb
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatSweepSmoothlyInduced
import Definitions.hex_e4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankFiltrationExists
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_28.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfFiniteDimensional
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotient
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Theorems.hex_31.hex_56.Thm_GlobalTheory_RankStrataProof_isSmoothChar_omChar
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_1d.hex_59.Thm_GlobalTheory_ThetaGLCover_exists_coinvMap
import Theorems.hex_89.hex_30.Thm_GlobalTheory_ThetaGLCover_isSmoothChar_one
import Theorems.hex_40.hex_bd.Thm_GlobalTheory_ThetaGLCover_mem_of_res_eq_zero
import Theorems.hex_d1.hex_03.Thm_GlobalTheory_ThetaGLCover_om_apply
import Theorems.hex_4b.hex_db.Thm_GlobalTheory_ThetaGLCover_res_surjective
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_ThetaGLRank_om_mem_rkSub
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
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open GlobalTheory GlobalTheory.ThetaGLCover
open GlobalTheory.RankStrataProof GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} → ∀ (ρ t : ℕ) (h : ρ + t = m),
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GlobalTheory.SmGL.Levi k (GlobalTheory.SmGL.Two (Fin ρ) (Fin t))) W),
      GlobalTheory.PRep.IsSmooth τ ∧ GlobalTheory.SmGL.HasFiniteLength τ ∧
      ∃ f : GlobalTheory.SmGL.IndSpLower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) τ →ₗ[ℂ] (Matrix (Fin n) (Fin m) k → ℂ),
        (∀ (g : GL (Fin m) k) (v : GlobalTheory.SmGL.IndSpLower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) τ),
          f (GlobalTheory.SmGL.parIndLower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) τ g v) -
              GlobalTheory.SplitWeil.om 1 g (1 : GL (Fin n) k) (f v) ∈
            GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m (ρ + 1)) ∧
        GlobalTheory.ThetaGLRank.rkSub k n m ρ ≤
          GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m (ρ + 1) ⊔ LinearMap.range f := by
  intro k _ _ _ _ n m χ hχ ρ t h
  let ψ : GL (Fin n) k →* ℂˣ := (omChar (Fin m) (Fin n) 1).comp (MonoidHom.inr _ _) * χ⁻¹
  have hψ : IsSmoothChar ψ :=
    ((isSmoothChar_omChar _root_.GlobalTheory.ThetaGLCover.isSmoothChar_one).comp _ (continuous_const.prodMk continuous_id)).mul
      (IsSmoothChar.inv hχ)
  have hρ : ρ = Fintype.card (Fin ρ) := (Fintype.card_fin ρ).symm
  obtain ⟨W, _, _, τ, hτ, hτ', q, hq, hqg, hq0⟩ := exists_coinvMap (stdSum h) hρ hψ
  refine ⟨W, _, _, τ, hτ, hτ', ?_⟩
  set C := aug m χ ⊔ rkSub k n m (ρ + 1)
  have hker : ∀ Φ : rkSub k n m ρ, q (res k n m ρ Φ) = 0 → Φ.1 ∈ C := by
    intro Φ hΦ
    have h1 : res k n m ρ Φ ∈ (C.comap (rkSub k n m ρ).subtype).map (res k n m ρ) := by
      refine Submodule.span_le.2 ?_ (hq0 _ hΦ)
      rintro w ⟨γ, Ψ, hw⟩
      obtain ⟨Ψ, rfl⟩ := res_surjective ρ Ψ
      have h2 : om 1 (1 : GL (Fin m) k) γ Ψ.1 ∈ rkSub k n m ρ :=
        ⟨Model.om_mem_SB 1 1 γ Ψ.2.1, fun x hx => by
          rw [om_apply _ _ Ψ.2.1, Ψ.2.2 _ (by rwa [rank_act]), mul_zero]⟩
      refine ⟨((χ γ)⁻¹ : ℂˣ).val • (⟨_, h2⟩ - (χ γ : ℂ) • Ψ), ?_, Subtype.ext (funext fun x => ?_)⟩
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, Ψ.1, Ψ.2.1, rfl⟩))
      · rw [hw]
        show ((χ γ)⁻¹ : ℂˣ).val * (om 1 (1 : GL (Fin m) k) γ Ψ.1 x.1 - (χ γ : ℂ) * Ψ.1 x.1) =
          ((omChar (Fin m) (Fin n) 1 (1, γ) * (χ γ)⁻¹ : ℂˣ) : ℂ) * Ψ.1 (act x.1 (1, γ)) - Ψ.1 x.1
        rw [om_apply _ _ Ψ.2.1, mul_sub, Units.inv_mul_cancel_left, Units.val_mul]
        ring
    obtain ⟨Ψ, hΨ, e⟩ := h1
    have h3 : (Φ - Ψ).1 ∈ rkSub k n m (ρ + 1) := mem_of_res_eq_zero (by rw [map_sub, e, sub_self])
    simpa using C.add_mem (Submodule.mem_sup_right h3) hΨ
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective (q ∘ₗ res k n m ρ)
    (LinearMap.range_eq_top.2 (hq.comp (res_surjective ρ)))
  have hS' : ∀ v, q (res k n m ρ (S v)) = v := fun v => LinearMap.congr_fun hS v
  refine ⟨(rkSub k n m ρ).subtype ∘ₗ S, fun g v => ?_, fun Φ hΦ => ?_⟩
  · refine hker (S (parIndLower _ _ g v) - ⟨_, om_mem_rkSub ρ g (S v).2⟩) ?_
    rw [map_sub, map_sub, hS', hqg g (res k n m ρ (S v)) _ fun x => om_apply g 1 (S v).2.1 x.1, hS', sub_self]
  · have h1 := hker (⟨Φ, hΦ⟩ - S (q (res k n m ρ ⟨Φ, hΦ⟩))) (by rw [map_sub, map_sub, hS', sub_self])
    simpa using Submodule.add_mem_sup h1 (LinearMap.mem_range_self ((rkSub k n m ρ).subtype ∘ₗ S)
      (q (res k n m ρ ⟨Φ, hΦ⟩)))
