-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.highest_weight_graph_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:00.138685+00:00
-- url     : https://prove2.me/submissions/706b8846-d05a-4b42-a112-a9442f3ae941

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
import Theorems.hex_62.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_HW_product_action_apply
import Theorems.hex_2d.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_product_action_lie_relations
import Theorems.hex_1e.hex_32.Thm_Formalism_REAL_compact_span_eq_lowering
import Theorems.hex_5d.hex_b0.Thm_Formalism_REAL_lowering_span_weight_scalar
import Theorems.hex_20.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kSpan_le
import Theorems.hex_54.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kSpan_stable
import Theorems.hex_f0.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_mem_kSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {E : Fin n → Fin n → Module.End ℂ P} {F : Fin n → Fin n → Module.End ℂ M}
    (hE : KRel ε E) (hEu : KUnit ε E) (hF : KRel ε F) {Λ : Fin n → ℝ} {V : Submodule ℂ M}
    (hV : IsKIrrHW ε F Λ V) {x0 : P} (hx0 : KHighest ε E Λ x0) (hx00 : x0 ≠ 0) {w : M} (hwV : w ∈ V)
    (hw0 : w ≠ 0) (hw : IsKHWVec ε F Λ w) :
    ∃ Γ : Submodule ℂ (P × M), (∀ a b, ε a = ε b → ∀ y ∈ Γ, prodEndomorphismFamily E F a b y ∈ Γ) ∧
      (∀ y : P, ∃ v, (y, v) ∈ Γ) ∧ (∀ v, ((0 : P), v) ∈ Γ → v = 0) ∧ (∀ y ∈ Γ, y.2 ∈ V) ∧ (x0, w) ∈ Γ := by
  classical
  have hQ : KRel ε (prodEndomorphismFamily E F) := product_action_lie_relations hE hF
  set Z := kSpan ε E x0 with hZ
  set Γ0 := kSpan ε (prodEndomorphismFamily E F) (x0, w) with hΓ0def
  have hZst : KStable ε E Z := uq_kSpan_stable ε E x0
  have hZo : KStable ε E Zᗮ := by
    intro a b hab y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro u hu
    rw [← hEu b a hab.symm u y]
    exact hy _ (hZst b a hab.symm u hu)
  have hΓ0st : KStable ε (prodEndomorphismFamily E F) Γ0 := uq_kSpan_stable ε _ _
  have hΓ0 : Γ0 ≤ Z.prod V := by
    refine uq_kSpan_le ε _ (Submodule.mem_prod.2 ⟨uq_mem_kSpan ε E x0, hwV⟩) ?_
    intro a b hab y hy
    rw [Submodule.mem_prod] at hy ⊢
    exact ⟨hZst a b hab _ hy.1, hV.2.1 a b hab _ hy.2⟩
  have hfst : ∀ z ∈ Z, ∃ v, (z, v) ∈ Γ0 := by
    intro z hz
    have hle : Z ≤ Γ0.map (LinearMap.fst ℂ P M) := by
      refine uq_kSpan_le ε E (Submodule.mem_map.2 ⟨(x0, w), uq_mem_kSpan ε _ _, rfl⟩) ?_
      intro a b hab u hu
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
      exact Submodule.mem_map.2 ⟨prodEndomorphismFamily E F a b y, hΓ0st a b hab y hy, rfl⟩
    obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 (hle hz)
    refine ⟨y.2, ?_⟩
    rw [← hyz]
    exact hy
  have hN : ∀ v, ((0 : P), v) ∈ Γ0 → v = 0 := by
    set N := Γ0.comap (LinearMap.inr ℂ P M) with hNdef
    have hNV : N ≤ V := fun v hv => (Submodule.mem_prod.1 (hΓ0 hv)).2
    have hNst : IsKStableSub ε F N := by
      intro a b hab v hv
      have h1 := hΓ0st a b hab _ hv
      rw [Submodule.mem_comap]
      simpa [product_action_apply] using h1
    rcases hV.2.2.1 N hNV hNst with h | h
    · intro v hv
      have hvN : v ∈ N := hv
      rw [h] at hvN
      exact (Submodule.mem_bot ℂ).1 hvN
    · exfalso
      have hwN : w ∈ N := h ▸ hwV
      have hkh : KHighest ε (prodEndomorphismFamily E F) Λ (x0, w) :=
        ⟨fun a => Prod.ext (hx0.1 a) (hw.1 a), fun a b hab he => Prod.ext (hx0.2 a b hab he) (hw.2 a b hab he)⟩
      have hwt : IsWeight (prodEndomorphismFamily E F) Λ ((0 : P), w) := fun a => Prod.ext (by simp [product_action_apply]) (hw.1 a)
      have hmem : ((0 : P), w) ∈ lowSpan ε (prodEndomorphismFamily E F) (x0, w) := by
        rw [← compact_span_eq_lowering hQ hkh]
        exact hwN
      obtain ⟨c, hc⟩ := lowering_span_weight_scalar hQ hkh hmem hwt
      have h1 : c • x0 = 0 := (congrArg Prod.fst hc).symm
      have hc0 : c = 0 := (smul_eq_zero.1 h1).resolve_right hx00
      have h2 : w = c • w := congrArg Prod.snd hc
      rw [hc0, zero_smul] at h2
      exact hw0 h2
  refine ⟨Γ0 ⊔ Zᗮ.prod ⊥, ?_, ?_, ?_, ?_, Submodule.mem_sup_left (uq_mem_kSpan ε _ _)⟩
  · intro a b hab y hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine Submodule.add_mem_sup (hΓ0st a b hab y1 hy1) ?_
    rw [Submodule.mem_prod] at hy2 ⊢
    refine ⟨hZo a b hab _ hy2.1, ?_⟩
    show F a b y2.2 ∈ (⊥ : Submodule ℂ M)
    rw [(Submodule.mem_bot ℂ).1 hy2.2, map_zero]
    exact Submodule.zero_mem _
  · intro y
    have htop : Z ⊔ Zᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hy : y ∈ Z ⊔ Zᗮ := htop ▸ Submodule.mem_top
    obtain ⟨z, hz, z', hz', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨v, hv⟩ := hfst z hz
    refine ⟨v + 0, ?_⟩
    have : ((z + z' : P), v + 0) = (z, v) + (z', 0) := rfl
    rw [this]
    exact Submodule.add_mem_sup hv (Submodule.mem_prod.2 ⟨hz', Submodule.zero_mem _⟩)
  · intro v hv
    obtain ⟨γ, hγ, ζ, hζ, hsum⟩ := Submodule.mem_sup.1 hv
    have hζ' := Submodule.mem_prod.1 hζ
    have hζ2 : ζ.2 = 0 := (Submodule.mem_bot ℂ).1 hζ'.2
    have h1 : γ.1 + ζ.1 = 0 := congrArg Prod.fst hsum
    have h2 : γ.2 + ζ.2 = v := congrArg Prod.snd hsum
    have hγZ : γ.1 ∈ Z := (Submodule.mem_prod.1 (hΓ0 hγ)).1
    have hγZo : γ.1 ∈ Zᗮ := by
      have : γ.1 = -ζ.1 := eq_neg_of_add_eq_zero_left h1
      rw [this]
      exact Zᗮ.neg_mem hζ'.1
    have hγ0 : γ.1 = 0 := by
      have : γ.1 ∈ Z ⊓ Zᗮ := ⟨hγZ, hγZo⟩
      rw [Submodule.inf_orthogonal_eq_bot] at this
      exact (Submodule.mem_bot ℂ).1 this
    have hγ' : ((0 : P), γ.2) ∈ Γ0 := by
      have : ((0 : P), γ.2) = γ := Prod.ext hγ0.symm rfl
      rw [this]
      exact hγ
    rw [← h2, hN _ hγ', hζ2, add_zero]
  · intro y hy
    have hle : Γ0 ⊔ Zᗮ.prod ⊥ ≤ (⊤ : Submodule ℂ P).prod V :=
      sup_le (hΓ0.trans (Submodule.prod_mono le_top le_rfl)) (Submodule.prod_mono le_top bot_le)
    exact (Submodule.mem_prod.1 (hle hy)).2
end ReciprocityTheory.ChartRestriction.DS.HW
