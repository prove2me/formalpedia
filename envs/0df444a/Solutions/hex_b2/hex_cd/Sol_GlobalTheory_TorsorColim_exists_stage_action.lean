-- Prove2me | solution 1 for GlobalTheory.TorsorColim.exists_stage_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:29:53.116281+00:00
-- url     : https://prove2.me/submissions/d8a2488e-1ff3-43b1-8e6d-25260c1a0236

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered
import Theorems.hex_a9.hex_58.Thm_GlobalTheory_TorsorColim_exists_stage_eq
import Theorems.hex_e9.hex_45.Thm_GlobalTheory_TorsorColim_exists_stage_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim
namespace GlobalTheory.TorsorColim
theorem _root_.solution {K : Type} [SmallCategory K] [IsFiltered K] {G : Type} [Monoid G]
    [Finite G] {R S : CommRingCat.{0}} (P E : K ⥤ CommRingCat.{0})
    (β : ∀ k, R ⟶ P.obj k) (φ : R ⟶ S) (hφ : φ.hom.FinitePresentation)
    (u : P ⟶ E) (v : (Functor.const _).obj S ⟶ E)
    (hpo : ∀ k, IsPushout φ (β k) (v.app k) (u.app k))
    (c : Cocone E) (hc : IsColimit c) (τ : G → (c.pt ⟶ c.pt)) (τ1 : τ 1 = 𝟙 _)
    (τm : ∀ g h, τ (g * h) = τ h ≫ τ g)
    (τu : ∀ g k, u.app k ≫ c.ι.app k ≫ τ g = u.app k ≫ c.ι.app k) :
    ∃ (m : K) (σ : G → (E.obj m ⟶ E.obj m)), σ 1 = 𝟙 _ ∧ (∀ g h, σ (g * h) = σ h ≫ σ g) ∧
      (∀ g, u.app m ≫ σ g = u.app m) ∧ ∀ g, σ g ≫ c.ι.app m = c.ι.app m ≫ τ g := by
  let α : (Functor.const K).obj R ⟶ E := (Functor.const K).map φ ≫ v
  let w : ∀ k, S ⟶ E.obj k := fun k => v.app k
  let ι : ∀ k, E.obj k ⟶ c.pt := fun k => c.ι.app k
  have hα : ∀ k, α.app k = φ ≫ w k := fun k => rfl
  have hι : ∀ {k l} (f : k ⟶ l), E.map f ≫ ι l = ι k := fun f => c.w f
  have hw : ∀ {k l} (f : k ⟶ l), w k ≫ E.map f = w l := fun f =>
    (v.naturality f).symm.trans (Category.id_comp _)
  have hpo' : ∀ k, IsPushout φ (β k) (w k) (u.app k) := hpo
  have τu' : ∀ g k, u.app k ≫ ι k ≫ τ g = u.app k ≫ ι k := τu
  have k₀ : K := IsFiltered.nonempty.some
  have hwι : ∀ k, w k ≫ ι k = w k₀ ≫ ι k₀ := fun k => by
    rw [← hι (IsFiltered.leftToMax k k₀), ← hι (IsFiltered.rightToMax k k₀), reassoc_of% hw,
      reassoc_of% hw]
  obtain ⟨k, s, hs⟩ := exists_stage_factor E α φ c hc hφ (fun g : G => w k₀ ≫ ι k₀ ≫ τ g)
    (fun g k => by
      change φ ≫ w k₀ ≫ ι k₀ ≫ τ g = (φ ≫ w k) ≫ ι k
      rw [← reassoc_of% (hwι k), (hpo' k).w, reassoc_of% (hpo' k).w, τu', Category.assoc])
  have hs1 : ∀ g, φ ≫ s g = φ ≫ w k := fun g => (hs g).1
  have hs2 : ∀ g, s g ≫ ι k = w k₀ ≫ ι k₀ ≫ τ g := fun g => (hs g).2
  let σ : ∀ {l} (_ : k ⟶ l), G → (E.obj l ⟶ E.obj l) := fun {l} f g =>
    (hpo' l).desc (s g ≫ E.map f) (u.app l) (by
      rw [reassoc_of% hs1, hw, (hpo' l).w])
  have σw : ∀ {l} (f : k ⟶ l) g, w l ≫ σ f g = s g ≫ E.map f := fun f g => (hpo' _).inl_desc _ _ _
  have σu : ∀ {l} (f : k ⟶ l) g, u.app l ≫ σ f g = u.app l := fun f g => (hpo' _).inr_desc _ _ _
  have σι : ∀ {l} (f : k ⟶ l) g, σ f g ≫ ι l = ι l ≫ τ g := fun {l} f g => by
    apply (hpo' l).hom_ext
    · rw [reassoc_of% σw, hι, hs2, reassoc_of% (hwι l)]
    · rw [reassoc_of% σu, τu']
  have σmap : ∀ {l} (f : k ⟶ l) g, σ (𝟙 k) g ≫ E.map f = E.map f ≫ σ f g := fun {l} f g => by
    apply (hpo' k).hom_ext
    · rw [reassoc_of% σw, reassoc_of% hw, σw, E.map_id, Category.id_comp]
    · rw [reassoc_of% σu, ← u.naturality_assoc, σu, u.naturality]
  obtain ⟨m, p, hp⟩ := exists_stage_eq (I := Option (G × G)) E α φ c hc
    (RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_finitePresentation hφ)) (k := k)
    (fun i => i.elim (s 1) (fun x => s (x.1 * x.2)))
    (fun i => i.elim (w k) (fun x => s x.2 ≫ σ (𝟙 k) x.1))
    (by
      rintro (_ | x)
      · exact hs1 _
      · exact hs1 _)
    (by
      rintro (_ | x)
      · rfl
      · change φ ≫ s x.2 ≫ σ (𝟙 k) x.1 = φ ≫ w k
        rw [reassoc_of% hs1, σw, E.map_id, Category.comp_id, hs1])
    (by
      rintro (_ | x)
      · change s 1 ≫ ι k = w k ≫ ι k
        rw [hs2, τ1, Category.comp_id, hwι k]
      · change s (x.1 * x.2) ≫ ι k = (s x.2 ≫ σ (𝟙 k) x.1) ≫ ι k
        rw [Category.assoc, σι, reassoc_of% hs2, hs2, τm])
  refine ⟨m, σ p, ?_, fun g h => ?_, σu p, σι p⟩
  · apply (hpo' m).hom_ext
    · rw [σw, Category.comp_id, ← hw p]
      exact hp none
    · rw [σu, Category.comp_id]
  · apply (hpo' m).hom_ext
    · rw [σw, reassoc_of% σw, ← σmap, ← Category.assoc]
      exact hp (some (g, h))
    · rw [σu, reassoc_of% σu, σu]
end GlobalTheory.TorsorColim
