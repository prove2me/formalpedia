-- Prove2me | solution 1 for GlobalTheory.PureAtPlace.schA_le_span_tens
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:37:11.760095+00:00
-- url     : https://prove2.me/submissions/37f92fb0-a891-4877-b2e4-fda0d2b4d88e

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingOpenSubgroupsFinite
import Definitions.hex_1f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateOpenSubgroupsFinite
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensors
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_79.hex_92.Thm_GlobalTheory_LocalBoxIndicator_indicator_mem_SB
import Theorems.hex_95.hex_90.Thm_GlobalTheory_PureAtPlace_continuous_evT
import Theorems.hex_f9.hex_f4.Thm_GlobalTheory_PureAtPlace_continuous_prT
import Theorems.hex_70.hex_0f.Thm_GlobalTheory_PureAtPlace_continuous_sgT
import Theorems.hex_d5.hex_a0.Thm_GlobalTheory_PureAtPlace_exists_compact_clopen
import Theorems.hex_90.hex_69.Thm_GlobalTheory_PureAtPlace_good_box
import Theorems.hex_49.hex_d6.Thm_GlobalTheory_PureAtPlace_good_empty
import Theorems.hex_3f.hex_7d.Thm_GlobalTheory_PureAtPlace_good_union
import Theorems.hex_02.hex_5e.Thm_GlobalTheory_PureAtPlace_indicator_union_eq
import Theorems.hex_17.hex_0f.Thm_GlobalTheory_PureAtPlace_lc_Fv
import Theorems.hex_1e.hex_fd.Thm_GlobalTheory_PureAtPlace_prT_prT
import Theorems.hex_82.hex_01.Thm_GlobalTheory_PureAtPlace_restF_add_at
import Theorems.hex_8e.hex_ed.Thm_GlobalTheory_PureAtPlace_sgT_add_prT
import Theorems.hex_e8.hex_b4.Thm_GlobalTheory_PureAtPlace_tens_restF
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
namespace GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
attribute [local instance] GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
theorem mem_SB_prod {a : (κ → Fv F v) → ℂ} {b : (κ → Af F) → ℂ} (ha : a ∈ SB (κ → Fv F v)) (hb : b ∈ SB (κ → Af F)) :
    (fun y => a (evT v y) * b (prT v y)) ∈ SB (κ → Af F) := by
  refine ⟨(ha.1.comp_continuous (continuous_evT v)).mul (hb.1.comp_continuous (continuous_prT v)), ?_⟩
  have hK : IsCompact ((fun p : (κ → Fv F v) × (κ → Af F) => sgT v p.1 + p.2) '' (tsupport a ×ˢ tsupport b)) :=
    (IsCompact.prod ha.2 hb.2).image (((continuous_sgT v).comp continuous_fst).add continuous_snd)
  refine HasCompactSupport.intro' hK hK.isClosed fun y hy => ?_
  by_contra h
  apply hy
  have h' := mul_ne_zero_iff.1 h
  exact ⟨(evT v y, prT v y), ⟨subset_tsupport _ h'.1, subset_tsupport _ h'.2⟩, sgT_add_prT v y⟩
end GlobalTheory.PureAtPlace
end
end
section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
namespace GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
attribute [local instance] GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
theorem good_compl {W : Set (κ → Af F)} (h : Good v W) : Good v Wᶜ := by
  intro s hs
  have e : Wᶜ.indicator s = s - W.indicator s := by
    funext z; by_cases hz : z ∈ W <;> simp [hz]
  rw [e]; exact sub_mem hs (h s hs)
end GlobalTheory.PureAtPlace
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv
open GlobalTheory.SliceSchwartz
open scoped RestrictedProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.TamePartR
theorem td_adic {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    TotallyDisconnectedSpace (v.adicCompletion F) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_zero]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun x hx => ?_⟩
  by_contra hne
  have hr : (Valued.v : Valuation (v.adicCompletion F) _).restrict x ≠ 0 :=
    (Valuation.zero_iff _).not.mpr hne
  have hc := Valued.isClopen_ball (R := v.adicCompletion F)
    ((Valued.v : Valuation (v.adicCompletion F) _).restrict x)
  have h0 : (0 : v.adicCompletion F) ∈
      {y | (Valued.v : Valuation (v.adicCompletion F) _).restrict y <
        (Valued.v : Valuation (v.adicCompletion F) _).restrict x} := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact pos_iff_ne_zero.mpr hr
  have h1 := hc.connectedComponent_subset h0 hx
  exact (lt_irrefl ((Valued.v : Valuation (v.adicCompletion F) _).restrict x)) h1
end GlobalTheory.TamePartR
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv
open GlobalTheory.SliceSchwartz
open scoped RestrictedProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.TamePartR
theorem td_of_inj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace Y]
    (f : X → Y) (hf : Continuous f) (hi : Function.Injective f) : TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs => ?_⟩
  have h := (hs.image f hf.continuousOn).subsingleton
  exact fun x hx y hy => hi (h (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy))
end GlobalTheory.TamePartR
end
end
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv
open GlobalTheory.SliceSchwartz
open scoped RestrictedProduct
open scoped Classical
noncomputable section
namespace GlobalTheory.TamePartR
theorem totallyDisconnected_finiteAdele : ∀ (F : Type) [Field F] [NumberField F], TotallyDisconnectedSpace (FiniteAdeleRing (𝓞 F) F) := by
  intro F _ _
  haveI : ∀ v : HeightOneSpectrum (𝓞 F), TotallyDisconnectedSpace (v.adicCompletion F) := fun v => td_adic v
  haveI : TotallyDisconnectedSpace (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]) :=
    td_of_inj (fun x v => x v) (continuous_pi fun v => RestrictedProduct.continuous_eval v)
      fun x y h => Subtype.ext (funext fun v => congrFun h v)
  exact inferInstanceAs (TotallyDisconnectedSpace (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]))
end GlobalTheory.TamePartR
end
end
section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
namespace GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
attribute [local instance] GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
theorem mem_Sp [Finite κ] {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) : g ∈ Sp v κ := by
  haveI := lc_Fv v
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele F
  haveI := GlobalTheory.TamePartR.totallyDisconnected_finiteAdele F
  haveI := GlobalTheory.TamePartR.td_adic v
  have hcl : IsClosed (Function.support g) := by
    have : Function.support g = (g ⁻¹' {0})ᶜ := by ext; simp
    rw [this]; exact (hg.1.isOpen_fiber 0).isClosed_compl
  have hcpt : IsCompact (Function.support g) := by
    have := hg.2
    rw [HasCompactSupport, tsupport, hcl.closure_eq] at this
    exact this
  let p : Set (κ → Af F) → Prop := fun T => ∃ W, Good v W ∧ T ⊆ W ∧ W.indicator g ∈ Sp v κ
  have hp : p (Function.support g) := by
    refine hcpt.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, good_empty v, subset_rfl, by rw [Set.indicator_empty]; exact (Sp v κ).zero_mem⟩
    · rintro s t hst ⟨W, hW, htW, h⟩
      exact ⟨W, hW, hst.trans htW, h⟩
    · rintro s t ⟨W₁, hW₁, hs, h₁⟩ ⟨W₂, hW₂, ht, h₂⟩
      refine ⟨W₁ ∪ W₂, good_union v hW₁ hW₂, Set.union_subset_union hs ht, ?_⟩
      rw [indicator_union_eq]
      exact add_mem h₁ (good_compl v hW₁ _ h₂)
    · intro x _
      let Φ : (κ → Fv F v) × (κ → Af F) → κ → Af F := fun q => sgT v q.1 + prT v q.2
      have hΦc : Continuous Φ :=
        ((continuous_sgT v).comp continuous_fst).add ((continuous_prT v).comp continuous_snd)
      have hΦ : ∀ y, Φ (evT v y, prT v y) = y := fun y => by
        simp only [Φ, prT_prT]; exact sgT_add_prT v y
      have hU : Φ ⁻¹' {y | g y = g x} ∈ 𝓝 (evT v x, prT v x) := by
        refine hΦc.continuousAt.preimage_mem_nhds ?_
        rw [hΦ]; exact (hg.1.isOpen_fiber (g x)).mem_nhds rfl
      obtain ⟨u, hu, t, ht, hut⟩ := mem_nhds_prod_iff.1 hU
      obtain ⟨B₁, hB₁, hB₁c, hx₁, hB₁u⟩ := exists_compact_clopen hu
      obtain ⟨B₂, hB₂, hB₂c, hx₂, hB₂t⟩ := exists_compact_clopen ht
      have hWo : IsOpen {y | evT v y ∈ B₁ ∧ prT v y ∈ B₂} :=
        (hB₁.isOpen.preimage (continuous_evT v)).inter (hB₂.isOpen.preimage (continuous_prT v))
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds ⟨hx₁, hx₂⟩), _, good_box v hB₁ hB₂, subset_rfl, ?_⟩
      have e : {y | evT v y ∈ B₁ ∧ prT v y ∈ B₂}.indicator g =
          g x • fun y => B₁.indicator (1 : (κ → Fv F v) → ℂ) (evT v y) * B₂.indicator 1 (prT v y) := by
        funext y
        by_cases e1 : evT v y ∈ B₁ <;> by_cases e2 : prT v y ∈ B₂
        · have hy : g y = g x := by
            have := hut (show (evT v y, prT v y) ∈ u ×ˢ t from ⟨hB₁u e1, hB₂t e2⟩)
            rw [Set.mem_preimage, hΦ] at this
            exact this
          simp [Set.indicator, e1, e2, hy]
        all_goals simp [Set.indicator, e1, e2]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _,
        GlobalTheory.LocalBoxIndicator.indicator_mem_SB hB₁ hB₁c, GlobalTheory.LocalBoxIndicator.indicator_mem_SB hB₂ hB₂c, rfl⟩)
  obtain ⟨W, -, hW, h⟩ := hp
  rwa [Set.indicator_eq_self.2 hW] at h
end GlobalTheory.PureAtPlace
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.PureAtPlace
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (κ : Type) [Fintype κ],
    schA F κ ≤ Submodule.span ℂ {Φ | ∃ (φ : (κ → Fv F v) → ℂ) (r : (κ → AF F) → ℂ), φ ∈ SB (κ → Fv F v) ∧
      (∀ φ' ∈ SB (κ → Fv F v), Rest (evFin F v) φ' r) ∧ Φ = tens (evFin F v) φ r} := by
  intro F _ _ v κ _
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, g, hg, rfl⟩
  have hgS := mem_Sp v hg
  clear hg
  induction hgS using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hs
    refine Submodule.subset_span ⟨a, restF v f b, ha, fun φ' hφ' => ⟨fun x z hz => restF_add_at v f b x z hz, ?_⟩,
      (tens_restF v f b a).symm⟩
    rw [tens_restF]
    exact Submodule.subset_span ⟨f, _, mem_SB_prod v hφ' hb, rfl⟩
  | zero =>
    have e : pureA F f 0 = 0 := by funext x; simp [pureA]
    rw [e]; exact zero_mem _
  | add x y _ _ hx hy =>
    have e : pureA F f (x + y) = pureA F f x + pureA F f y := by funext z; simp [pureA, mul_add]
    rw [e]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : pureA F f (c • x) = c • pureA F f x := by funext z; simp [pureA]; ring
    rw [e]; exact Submodule.smul_mem _ c hx
