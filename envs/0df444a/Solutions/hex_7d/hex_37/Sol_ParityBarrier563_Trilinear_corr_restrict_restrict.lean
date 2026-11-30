-- Prove2me | solution 1 for ParityBarrier563.Trilinear.corr_restrict_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:49.59218+00:00
-- url     : https://prove2.me/submissions/4d9f6f0c-b02a-4abe-91b5-630bb68b55fc

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

namespace ParityBarrier563.Trilinear.INFAux

open ParityBarrier563.Trilinear

lemma fill_none {V : Type} {ρ : Restriction V} {z : Live ρ → Bool} {v : V} (h : ρ v = none) :
    fill ρ z v = z ⟨v, h⟩ := by
  unfold fill
  split
  · rfl
  · rename_i c h'; rw [h] at h'; cases h'

lemma fill_some {V : Type} {ρ : Restriction V} {z : Live ρ → Bool} {v : V} {c : Bool}
    (h : ρ v = some c) : fill ρ z v = c := by
  unfold fill
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i c' h'; rw [h] at h'; cases h'; rfl

lemma compose_none {V : Type} {φ : Restriction V} {ρ : Restriction (Live φ)} {v : V}
    (h : φ v = none) : compose φ ρ v = ρ ⟨v, h⟩ := by
  unfold compose
  split
  · rfl
  · rename_i c h'; rw [h] at h'; cases h'

lemma compose_some {V : Type} {φ : Restriction V} {ρ : Restriction (Live φ)} {v : V} {c : Bool}
    (h : φ v = some c) : compose φ ρ v = some c := by
  unfold compose
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i c' h'; rw [h] at h'; cases h'; rfl

lemma live_of_compose {V : Type} {φ : Restriction V} {ρ : Restriction (Live φ)} {v : V}
    (h : compose φ ρ v = none) : φ v = none := by
  rcases hv : φ v with _ | c
  · rfl
  · rw [compose_some hv] at h; cases h

def liveEquiv {V : Type} (φ : Restriction V) (ρ : Restriction (Live φ)) :
    Live ρ ≃ Live (compose φ ρ) where
  toFun w := ⟨w.1.1, by rw [compose_none w.1.2]; exact w.2⟩
  invFun y := ⟨⟨y.1, live_of_compose y.2⟩, by
    have := y.2
    rw [compose_none (ρ := ρ) (live_of_compose y.2)] at this
    exact this⟩
  left_inv w := rfl
  right_inv y := rfl

lemma fill_fill {V : Type} (φ : Restriction V) (ρ : Restriction (Live φ)) (z : Live ρ → Bool) :
    fill φ (fill ρ z) = fill (compose φ ρ) (fun y => z ((liveEquiv φ ρ).symm y)) := by
  funext v
  rcases hφ : φ v with _ | c
  · rw [fill_none hφ]
    rcases hρ : ρ ⟨v, hφ⟩ with _ | c
    · have hc : compose φ ρ v = none := by rw [compose_none hφ]; exact hρ
      rw [fill_none hρ, fill_none hc]
      rfl
    · have hc : compose φ ρ v = some c := by rw [compose_none hφ]; exact hρ
      rw [fill_some hρ, fill_some hc]
  · rw [fill_some hφ, fill_some (compose_some hφ)]

lemma isCNF_map {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B) (b : ℕ)
    (J : BoolFn B) (hJ : IsCNF b J) :
    IsCNF b (fun x : A → Bool => J (fun y => x (e.symm y))) := by
  obtain ⟨F, -, hw, hF⟩ := hJ
  let g : Literal B → Literal A := fun l => (e.symm l.1, l.2)
  refine ⟨F.image (fun C => C.image g), le_top, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    unfold width
    rw [Finset.image_image]
    have : (Prod.fst ∘ g) = (fun l : Literal B => e.symm l.1) := rfl
    rw [this]
    have h2 : C.image (fun l : Literal B => e.symm l.1) = (C.image Prod.fst).image e.symm := by
      rw [Finset.image_image]; rfl
    rw [h2, Finset.card_image_of_injective _ e.symm.injective]
    exact hw C hC
  · intro x
    rw [hF]
    constructor
    · intro h C' hC'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨l, hl, hx⟩ := h C hC
      exact ⟨g l, Finset.mem_image_of_mem _ hl, hx⟩
    · intro h C hC
      obtain ⟨l', hl', hx⟩ := h _ (Finset.mem_image_of_mem _ hC)
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
      exact ⟨l, hl, hx⟩

lemma avg_map {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)
    (G : RealFn B) :
    avg (fun x : A → Bool => G (fun y => x (e.symm y))) = avg G := by
  unfold avg
  have hc : Fintype.card (A → Bool) = Fintype.card (B → Bool) :=
    Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl Bool))
  rw [hc]
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma corr_map {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)
    (b : ℕ) (F : RealFn B) :
    corr b (fun x : A → Bool => F (fun y => x (e.symm y))) = corr b F := by
  unfold corr
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨fun y => J (fun a => y (e a)), ?_, ?_⟩
    · have := isCNF_map e.symm b J hJ
      simpa using this
    · rw [← avg_map e]
      unfold ind
      simp only [Equiv.symm_apply_apply]
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨fun x => J (fun y => x (e.symm y)), isCNF_map e b J hJ, ?_⟩
    rw [← avg_map e]
    rfl

end ParityBarrier563.Trilinear.INFAux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.INFAux in
theorem solution (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) (ψ : RealFn V)
    (φ : Restriction V) (ρ : Restriction (Live φ)) :
    corr b (restrict ρ (restrict φ ψ)) = corr b (restrict (compose φ ρ) ψ) := by
  have h : restrict ρ (restrict φ ψ) =
      fun z => restrict (compose φ ρ) ψ (fun y => z ((liveEquiv φ ρ).symm y)) := by
    funext z
    unfold restrict
    rw [fill_fill]
  rw [h]
  exact corr_map (liveEquiv φ ρ) b _
