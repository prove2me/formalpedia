-- Prove2me | solution 1 for GlobalTheory.T.theta_submodule_sup_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:15:03.26661+00:00
-- url     : https://prove2.me/submissions/447f2890-3acc-4e81-8a92-1d35aaaa5c7d

import Mathlib
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTopStatement
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Theorems.hex_2e.hex_d8.Thm_GlobalTheory_RankStrataProof_continuous_lAct
import Theorems.hex_31.hex_56.Thm_GlobalTheory_RankStrataProof_isSmoothChar_omChar
import Theorems.hex_1d.hex_3e.Thm_GlobalTheory_RankStrataProof_lAct_mul
import Theorems.hex_c4.hex_39.Thm_GlobalTheory_RankStrataProof_lAct_one
import Theorems.hex_b7.hex_c4.Thm_GlobalTheory_RankStrataProof_lAct_val
import Theorems.hex_43.hex_0a.Thm_GlobalTheory_SmGL_FinitenessModel_hasFiniteLength_of_finiteDimensional
import Theorems.hex_50.hex_fd.Thm_GlobalTheory_SmGL_InductionFiniteLength_lower
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_ba.hex_11.Thm_GlobalTheory_T_chain_length_bound_of_sup_inf
import Theorems.hex_81.hex_16.Thm_GlobalTheory_ThetaGLCover_coinvMk_surjective
import Theorems.hex_97.hex_93.Thm_GlobalTheory_ThetaGLCover_exists_indEquiv
import Theorems.hex_ad.hex_af.Thm_GlobalTheory_ThetaGLCover_exists_indLower_coinv
import Theorems.hex_49.hex_b0.Thm_GlobalTheory_ThetaGLCover_finiteDimensional_coinv
import Theorems.hex_89.hex_30.Thm_GlobalTheory_ThetaGLCover_isSmoothChar_one
import Theorems.hex_c1.hex_85.Thm_GlobalTheory_ThetaGLCover_isSmooth_coinvRep
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_ThetaGLCover_isSmooth_levRep
import Theorems.hex_d0.hex_62.Thm_GlobalTheory_ThetaGLCover_leftOp_apply
import Theorems.hex_40.hex_bd.Thm_GlobalTheory_ThetaGLCover_mem_of_res_eq_zero
import Theorems.hex_f1.hex_69.Thm_GlobalTheory_ThetaGLCover_mem_rel_of_coinvMk
import Theorems.hex_d1.hex_03.Thm_GlobalTheory_ThetaGLCover_om_apply
import Theorems.hex_4b.hex_db.Thm_GlobalTheory_ThetaGLCover_res_surjective
import Theorems.hex_66.hex_f1.Thm_GlobalTheory_ThetaGLLayer_layer_bound_of_cover
import Theorems.hex_8f.hex_d8.Thm_GlobalTheory_ThetaGLLayer_om_zero
import Theorems.hex_0f.hex_4a.Thm_GlobalTheory_ThetaGLLayer_rkSub_eq_bot_of_lt
import Theorems.hex_0d.hex_d3.Thm_GlobalTheory_ThetaGLRank_IsSub_inf
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaGLRank_isSub_aug_sup
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_ThetaGLRank_om_mem_rkSub
import Theorems.hex_8f.hex_82.Thm_GlobalTheory_ThetaGLRank_rkSub_succ_le
import Theorems.hex_72.hex_88.Thm_GlobalTheory_ThetaGLRank_rkSub_zero
import Theorems.hex_e7.hex_72.Thm_GlobalTheory_ThetaGLSub_IsSub_sup
import Theorems.hex_9b.hex_ff.Thm_GlobalTheory_ThetaGLSub_SumProper_exists_max
import Theorems.hex_00.hex_90.Thm_GlobalTheory_ThetaGLSub_SumProper_isSmooth_rhoQ
import Theorems.hex_ec.hex_d6.Thm_GlobalTheory_ThetaGLSub_SumProper_mk_om
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_ThetaGLSub_SumProper_rhoQ_mk
import Theorems.hex_c6.hex_b6.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_eq_zero_iff
import Theorems.hex_a2.hex_43.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_equivariant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open scoped TensorProduct
namespace GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Lower
variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Lower
end GlobalTheory.RankStrataProof
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open scoped TensorProduct
namespace GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Lower
variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Lower
end GlobalTheory.RankStrataProof
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {k}
end Local
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
namespace GlobalTheory.ThetaGLCover
section Strata
open GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
end Strata
end GlobalTheory.ThetaGLCover
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
namespace GlobalTheory.ThetaGLCover
section Strata
open GlobalTheory.RankStrataProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d]
theorem exists_coinvMap (e : c ⊕ d ≃ a) {κ : ℕ} (hκ : κ = Fintype.card c) {ψ : GL b k →* ℂˣ}
    (hψ : IsSmoothChar ψ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ (Levi k (Two c d)) W),
      IsSmooth τ ∧ HasFiniteLength τ ∧
    ∃ q : SB (RankIn k a b {κ}) →ₗ[ℂ] IndSpLower (two e) τ, Function.Surjective q ∧
      (∀ g (Φ Φ' : SB (RankIn k a b {κ})), (∀ x, Φ'.1 x = (rChar k a b g : ℂ) * Φ.1 (rAct _ x g)) →
        q Φ' = parIndLower (two e) τ g (q Φ)) ∧
      ∀ Φ, q Φ = 0 → Φ ∈ Submodule.span ℂ {w : SB (RankIn k a b {κ}) | ∃ (h : GL b k)
        (Ψ : SB (RankIn k a b {κ})), ∀ x, w.1 x = (ψ h : ℂ) * Ψ.1 (lAct _ x h) - Ψ.1 x} := by
  haveI := finiteDimensional_coinv e hκ hψ
  refine ⟨_, _, _, coinvRep e {κ} ψ, isSmooth_coinvRep _ _ _,
    FinitenessModel.hasFiniteLength_of_finiteDimensional _, ?_⟩
  refine (exists_indEquiv (k := k) (b := b) e hκ).elim fun E hE => ?_
  refine (exists_indLower_coinv e (isSmooth_levRep (k := k) (b := b) e {κ})
    (coinvMk e {κ} ψ) (leftOp e {κ} ψ) (coinvMk_surjective e {κ} ψ) (mem_rel_of_coinvMk e {κ} ψ)).elim
    fun q hh => ?_
  have h1 := hh.1
  have hq := hh.2.1
  have h2 := hh.2.2
  refine ⟨q ∘ₗ E.toLinearMap, h1.comp E.surjective, fun g Φ Φ' h => ?_, fun Φ hΦ => ?_⟩
  · have : E Φ' = parIndLower (two e) (levRep k b e {κ}) g (E Φ) :=
      Subtype.ext (Subtype.ext (funext fun x => Subtype.ext (funext fun y => by
        rw [parIndLower_apply, hE, hE, h, map_mul, rAct_mul, Units.val_mul, mul_assoc])))
    exact (congrArg q this).trans (hq _ _)
  · have h3 := h2 (E Φ) hΦ
    rw [← E.symm_apply_apply Φ]
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ h3 : E Φ ∈ Submodule.comap E.symm.toLinearMap _)
    rintro w ⟨h, z, hw⟩
    obtain ⟨Ψ, rfl⟩ := E.surjective z
    let Ψ' : SB (RankIn k a b {κ}) := twist (sbRep (lAct {κ}) (lAct_one _) (lAct_mul _)
      (continuous_slice (lAct {κ}) (continuous_lAct _))) ψ h Ψ
    have hΨ' : ∀ x, Ψ'.1 x = (ψ h : ℂ) * Ψ.1 (lAct _ x h) := fun _ => rfl
    clear_value Ψ'
    have : w = E (Ψ' - Ψ) :=
      Subtype.ext (Subtype.ext (funext fun x => Subtype.ext (funext fun y => by
        have h4 : rAct _ (colL e {κ} y h).1 x = lAct _ (rAct _ y.1 x) h := Subtype.ext (by
          show (rAct _ (lAct _ y.1 h) _).1 = _
          rw [rAct_val, lAct_val, lAct_val, rAct_val, Matrix.mul_assoc])
        rw [hw, Submodule.coe_sub, Pi.sub_apply, leftOp_apply, hE, hE, hE, Submodule.coe_sub, Pi.sub_apply,
          hΨ', h4]
        ring)))
    refine Submodule.subset_span ⟨h, Ψ, fun x => ?_⟩
    rw [this, LinearEquiv.coe_coe, E.symm_apply_apply, Submodule.coe_sub, Pi.sub_apply, hΨ']
end Strata
end GlobalTheory.ThetaGLCover
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
namespace GlobalTheory.ThetaGLCover
section Main
open GlobalTheory.RankStrataProof GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
theorem layer_cover : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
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
    ((isSmoothChar_omChar isSmoothChar_one).comp _ (continuous_const.prodMk continuous_id)).mul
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
end Main
end GlobalTheory.ThetaGLCover
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_finite_length_levi_quotient : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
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
  first | exact @GlobalTheory.ThetaGLCover.layer_cover | exact GlobalTheory.ThetaGLCover.layer_cover | (intros; apply GlobalTheory.ThetaGLCover.layer_cover <;> assumption)
end
section
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank GlobalTheory.SmGL
open GlobalTheory.ThetaGLLayer
theorem GlobalTheory.ThetaGLLayer.layer_bound : GlobalTheory.FunPr.Hypotheses₂ → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} → ∀ ρ : ℕ,
    ∃ L : ℕ, ∀ (r : ℕ) (N : Fin r → Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)),
      StrictMono N → (∀ i, GlobalTheory.ThetaGLSub.IsSub χ (N i) ∧
        GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m (ρ + 1) ≤ N i ∧
        N i ≤ GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m ρ) → r ≤ L := by
  intro hP k _ _ _ _ n m χ hχ ρ
  by_cases hρ : ρ ≤ m
  · have h : ρ + (m - ρ) = m := Nat.add_sub_cancel' hρ
    obtain ⟨W, _, _, τ, hτs, hτl, f, hf, hs⟩ := GlobalTheory.T.exists_finite_length_levi_quotient k n m χ hχ ρ (m - ρ) h
    have hπ := ((hP.bernsteinZelevinskyFiniteness k).2.2.1).lower (GlobalTheory.SmGL.two (GlobalTheory.SmGL.stdSum h)) hτs hτl
    exact layer_bound_of_cover χ ρ _ hπ f hf hs
  · have hπ : GlobalTheory.SmGL.HasFiniteLength (GlobalTheory.SmGL.ofChar (1 : GL (Fin m) k →* ℂˣ)) :=
      GlobalTheory.SmGL.hasFiniteLength_of_isIrreducible (GlobalTheory.SmGL.isIrreducible_ofChar _)
    refine layer_bound_of_cover χ ρ _ hπ 0 (fun g v => ?_) ?_
    · simp [om_zero]
    · rw [rkSub_eq_bot_of_lt (by omega)]; exact bot_le
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.theta_rank_submodule_chain_bounded : GlobalTheory.FunPr.Hypotheses₂ → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} → ∀ ρ : ℕ,
    ∃ L : ℕ, ∀ (r : ℕ) (N : Fin r → Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)),
      StrictMono N → (∀ i, GlobalTheory.ThetaGLSub.IsSub χ (N i) ∧
        GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m (ρ + 1) ≤ N i ∧
        N i ≤ GlobalTheory.ThetaGLSub.aug m χ ⊔ GlobalTheory.ThetaGLRank.rkSub k n m ρ) → r ≤ L := by
  first | exact @GlobalTheory.ThetaGLLayer.layer_bound | exact GlobalTheory.ThetaGLLayer.layer_bound | (intros; apply GlobalTheory.ThetaGLLayer.layer_bound <;> assumption)
end
section
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub
namespace GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
theorem rkSub_succ_n : rkSub k n m (n + 1) = ⊥ := by
  refine eq_bot_iff.2 fun Φ h => ?_
  refine funext fun x => h.2 x ?_
  have : x.rank ≤ n := by simpa using Matrix.rank_le_height x
  omega
end GlobalTheory.ThetaGLRank
end
end
section
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank
namespace GlobalTheory.ThetaGLRank
theorem boundedChains_thetaGL : GlobalTheory.FunPr.Hypotheses₂ → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} →
    ∃ L : ℕ, ∀ (r : ℕ) (N : Fin r → Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)),
      StrictMono N → (∀ i, GlobalTheory.ThetaGLSub.IsSub χ (N i)) → r ≤ L := by
  intro P k _ _ _ _ n m χ hχ
  have key : ∀ d : ℕ, ∃ L : ℕ, ∀ (r : ℕ) (N : Fin r → Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)),
      StrictMono N → (∀ i, IsSub χ (N i) ∧ N i ≤ aug m χ ⊔ rkSub k n m (n + 1 - d)) → r ≤ L := by
    intro d
    induction d with
    | zero =>
      refine ⟨1, fun r N hN hQ => ?_⟩
      by_contra h
      push_neg at h
      have e : ∀ i, N i = aug m χ := fun i =>
        le_antisymm (by simpa [rkSub_succ_n] using (hQ i).2) (hQ i).1.1
      have hlt : (⟨0, by omega⟩ : Fin r) < ⟨1, h⟩ := by simp [Fin.lt_def]
      exact (hN hlt).ne (by rw [e, e])
    | succ d ih =>
      obtain ⟨L1, h1⟩ := ih
      by_cases hd : d ≤ n
      · obtain ⟨L2, h2⟩ := GlobalTheory.T.theta_rank_submodule_chain_bounded P k n m χ hχ (n - d)
        have e1 : n + 1 - d = n - d + 1 := by omega
        have e2 : n + 1 - (d + 1) = n - d := by omega
        refine ⟨L1 + L2, GlobalTheory.T.chain_length_bound_of_sup_inf (aug m χ ⊔ rkSub k n m (n + 1 - d))
          (fun x => IsSub χ x ∧ x ≤ aug m χ ⊔ rkSub k n m (n + 1 - (d + 1)))
          (fun x => IsSub χ x ∧ x ≤ aug m χ ⊔ rkSub k n m (n + 1 - d))
          (fun x => IsSub χ x ∧ aug m χ ⊔ rkSub k n m (n - d + 1) ≤ x ∧ x ≤ aug m χ ⊔ rkSub k n m (n - d))
          L1 L2 ?_ ?_ h1 (fun r N hN hQ => h2 r N hN hQ)⟩
        · intro x hx
          exact ⟨GlobalTheory.ThetaGLRank.IsSub.inf hx.1 (isSub_aug_sup χ _), inf_le_right⟩
        · intro x hx
          refine ⟨GlobalTheory.ThetaGLSub.IsSub.sup hx.1 (isSub_aug_sup χ _), ?_, ?_⟩
          · rw [← e1]; exact le_sup_right
          · refine sup_le (e2 ▸ hx.2) ?_
            rw [e1]
            exact sup_le_sup_left (rkSub_succ_le _) _
      · refine ⟨L1, fun r N hN hQ => h1 r N hN fun i => ⟨(hQ i).1, ?_⟩⟩
        have : n + 1 - (d + 1) = n + 1 - d := by omega
        rw [← this]; exact (hQ i).2
  obtain ⟨L, hL⟩ := key (n + 1)
  refine ⟨L, fun r N hN hQ => hL r N hN fun i => ⟨hQ i, ?_⟩⟩
  rw [Nat.sub_self, rkSub_zero]
  exact le_sup_of_le_right (hQ i).2.1
end GlobalTheory.ThetaGLRank
end
end
section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.theta_submodule_chain_bounded : GlobalTheory.FunPr.Hypotheses₂ → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} →
    ∃ L : ℕ, ∀ (r : ℕ) (N : Fin r → Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)),
      StrictMono N → (∀ i, GlobalTheory.ThetaGLSub.IsSub χ (N i)) → r ≤ L := by
  first | exact @GlobalTheory.ThetaGLRank.boundedChains_thetaGL | exact GlobalTheory.ThetaGLRank.boundedChains_thetaGL | (intros; apply GlobalTheory.ThetaGLRank.boundedChains_thetaGL <;> assumption)
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
namespace GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}
theorem isIrreducible_rhoQ {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M)
    (hne : M ≠ SB _) (hmax : ∀ Q, IsSub χ Q → M ≤ Q → Q = M ∨ Q = SB _) :
    (rhoQ M hM.2.2).IsIrreducible := by
  have key : ∀ U : Subrepresentation (rhoQ M hM.2.2),
      IsSub χ ((U.toSubmodule.comap (res M).mkQ).map (SB _).subtype) ∧
        M ≤ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype := by
    intro U
    have hin : ∀ Φ ∈ M, Φ ∈ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype := by
      intro Φ hΦ
      refine ⟨⟨Φ, hM.2.1 hΦ⟩, ?_, rfl⟩
      have h0 : (res M).mkQ ⟨Φ, hM.2.1 hΦ⟩ = 0 := (Submodule.Quotient.mk_eq_zero (res M)).2 hΦ
      change (res M).mkQ _ ∈ U.toSubmodule
      rw [h0]; exact U.toSubmodule.zero_mem
    refine ⟨⟨fun z hz => hin z (hM.1 hz), Submodule.map_subtype_le _ _, ?_⟩, hin⟩
    rintro g _ ⟨Ψ, hΨ, rfl⟩
    refine ⟨rhoS k n m g Ψ, ?_, rfl⟩
    change (res M).mkQ Ψ ∈ U.toSubmodule at hΨ
    change (res M).mkQ (rhoS k n m g Ψ) ∈ U.toSubmodule
    rw [← rhoQ_mk M hM.2.2]
    exact U.apply_mem_toSubmodule g hΨ
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hne ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · refine le_antisymm hM.2.1 fun Φ hΦ => ?_
    have h1 : (res M).mkQ ⟨Φ, hΦ⟩ ∈ (⊤ : Subrepresentation (rhoQ M hM.2.2)) := trivial
    rw [← h] at h1
    have h2 : (res M).mkQ ⟨Φ, hΦ⟩ = 0 := h1
    exact (Submodule.Quotient.mk_eq_zero (res M)).1 h2
  · obtain ⟨hQ, hMQ⟩ := key U
    rcases hmax _ hQ hMQ with h | h
    · left
      refine SetLike.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (res M) v
        have h3 : (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype :=
          ⟨Φ, hv, rfl⟩
        rw [h] at h3
        show (res M).mkQ Φ = 0
        exact (Submodule.Quotient.mk_eq_zero (res M)).2 h3
      · have h4 : v = 0 := hv
        rw [h4]
        exact U.toSubmodule.zero_mem
    · right
      refine SetLike.ext fun v => ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (res M) v
      have h3 : (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype := by
        rw [h]; exact Φ.2
      obtain ⟨Ψ, hΨ, hΨΦ⟩ := h3
      have : Ψ = Φ := Subtype.ext hΨΦ
      rw [← this]
      exact hΨ
end GlobalTheory.ThetaGLSub.SumProper
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
namespace GlobalTheory.ThetaGLSub.SumProper
theorem main : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.Published.MinguezThetaGL → ∀ (k : Type) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n m : ℕ), 1 ≤ n → 1 ≤ m →
    ∀ χ : GL (Fin n) k →* ℂˣ, IsOpen {g | χ g = 1} →
    ∀ N N' : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ), GlobalTheory.ThetaGLSub.IsSub χ N → GlobalTheory.ThetaGLSub.IsSub χ N' →
      N ≠ GlobalTheory.SplitWeil.SB _ → N' ≠ GlobalTheory.SplitWeil.SB _ → N ⊔ N' ≠ GlobalTheory.SplitWeil.SB _ := by
  intro hP hMin k _ _ _ _ n m hn hm χ hχ N N' hN hN' hne hne' hsup
  obtain ⟨L, hL⟩ := GlobalTheory.T.theta_submodule_chain_bounded hP k n m χ hχ
  obtain ⟨M, hM, hMne, hNM, hMmax⟩ := exists_max hL hN hne
  obtain ⟨M', hM', hM'ne, hNM', hM'max⟩ := exists_max hL hN' hne'
  have hout : ∀ {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)}, IsSub χ M → M ≠ SB _ →
      ∃ Φ : SB (Matrix (Fin n) (Fin m) k), (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∉ M := by
    intro M hM hMne
    by_contra H
    push_neg at H
    exact hMne (le_antisymm hM.2.1 fun φ hφ => H ⟨φ, hφ⟩)
  have hsm : IsSmooth (ofChar χ) := (isSmooth_ofChar_iff χ).2 hχ
  obtain ⟨Φ₀, hΦ₀⟩ := hout hM hMne
  obtain ⟨Φ₁, hΦ₁⟩ := hout hM' hM'ne
  have hx : (res M).mkQ Φ₀ ≠ 0 := fun h => hΦ₀ ((Submodule.Quotient.mk_eq_zero (res M)).1 h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  have hyp : ∃ f : SB (Matrix (Fin n) (Fin m) k) →ₗ[ℂ] ℂ, f ≠ 0 ∧
      ∀ (h : GL (Fin n) k) (Φ Φ' : SB (Matrix (Fin n) (Fin m) k)),
        (Φ' : Matrix (Fin n) (Fin m) k → ℂ) = om 1 (1 : GL (Fin m) k) h Φ → f Φ' = ofChar χ h (f Φ) := by
    refine ⟨ℓ ∘ₗ (res M).mkQ, fun h0 => hℓ (LinearMap.congr_fun h0 Φ₀), fun h Φ Φ' hΦ => ?_⟩
    simp only [LinearMap.comp_apply, ofChar_apply]
    rw [mk_om hM 1 h Φ Φ' hΦ, map_one, Module.End.one_apply, map_smul, smul_eq_mul]
  obtain ⟨V₀, _, _, π', -, -, -, hU, hprop⟩ := hMin k n m hn hm ℂ (ofChar χ) hsm (isIrreducible_ofChar χ) hyp
  have omq : ∀ {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M), M ≠ SB _ →
      OmQuot 1 (rhoQ M hM.2.2) (ofChar χ) := by
    intro M hM hMne
    obtain ⟨Φ, hΦ⟩ := hout hM hMne
    refine ⟨tmap M LinearMap.id, fun h0 => hΦ ((tmap_eq_zero_iff M LinearMap.id Function.injective_id Φ).1
      (LinearMap.congr_fun h0 Φ)), tmap_equivariant hM (rhoQ M hM.2.2) LinearMap.id (fun _ _ => rfl)⟩
  obtain ⟨e⟩ := hU _ (rhoQ M hM.2.2) (isSmooth_rhoQ M hM.2.2) (isIrreducible_rhoQ hM hMne hMmax) (omq hM hMne)
  obtain ⟨e'⟩ := hU _ (rhoQ M' hM'.2.2) (isSmooth_rhoQ M' hM'.2.2) (isIrreducible_rhoQ hM' hM'ne hM'max)
    (omq hM' hM'ne)
  let F := tmap M e.toIntertwiningMap.toLinearMap
  let F' := tmap M' e'.toIntertwiningMap.toLinearMap
  have hF0 : ∀ Φ, F Φ = 0 ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M :=
    tmap_eq_zero_iff M _ (fun a b h => e.toLinearEquiv.injective h)
  have hF0' : ∀ Φ, F' Φ = 0 ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M' :=
    tmap_eq_zero_iff M' _ (fun a b h => e'.toLinearEquiv.injective h)
  have hFe := tmap_equivariant hM π' e.toIntertwiningMap.toLinearMap
    (fun g x => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x)
  have hFe' := tmap_equivariant hM' π' e'.toIntertwiningMap.toLinearMap
    (fun g x => LinearMap.congr_fun (e'.toIntertwiningMap.isIntertwining' g) x)
  have hFne : F ≠ 0 := fun h0 => hΦ₀ ((hF0 Φ₀).1 (LinearMap.congr_fun h0 Φ₀))
  obtain ⟨c, hc⟩ := hprop F F' (by rintro X (rfl | rfl); exacts [hFe, hFe']) hFne
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hΦ₁ ((hF0' Φ₁).1 (LinearMap.congr_fun hc Φ₁))
  have hker : ∀ Φ : SB (Matrix (Fin n) (Fin m) k),
      (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M' := by
    intro Φ
    rw [← hF0, ← hF0', hc, LinearMap.smul_apply, smul_eq_zero, or_iff_right hc0]
  have hMM' : M' ≤ M := fun φ hφ => (hker ⟨φ, hM'.2.1 hφ⟩).2 hφ
  apply hMne
  refine le_antisymm hM.2.1 ?_
  rw [← hsup]
  exact sup_le hNM (hNM'.trans hMM')
end GlobalTheory.ThetaGLSub.SumProper
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.Published.MinguezThetaGL → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ χ : GL (Fin n) k →* ℂˣ, IsOpen {g | χ g = 1} →
    ∀ N N' : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ), GlobalTheory.ThetaGLSub.IsSub χ N → GlobalTheory.ThetaGLSub.IsSub χ N' →
      N ≠ GlobalTheory.SplitWeil.SB _ → N' ≠ GlobalTheory.SplitWeil.SB _ → N ⊔ N' ≠ GlobalTheory.SplitWeil.SB _ := by
  first | exact @GlobalTheory.ThetaGLSub.SumProper.main | exact GlobalTheory.ThetaGLSub.SumProper.main | (intros; apply GlobalTheory.ThetaGLSub.SumProper.main <;> assumption)
