-- Prove2me | solution 1 for MPCRO.pir
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:55:20.194577+00:00
-- url     : https://prove2.me/submissions/fba7591e-b6e4-488c-a5df-3dad90888076

import Theorems.hex_88.hex_46.Thm_MPCRO_eavesdrop
import Theorems.hex_3d.hex_10.Thm_MPCRO_decode

open MPCRO

namespace MPCROPirAux

lemma avg_nonneg {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) (h : ∀ ω, 0 ≤ g ω) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

lemma avg_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (g : Ω' → ℝ) :
    avg (fun ω => g (e ω)) = avg g := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma cost_cut_two (τ : Transcript 2) : cost (cut {0} τ) = cost τ := by
  unfold cost cut
  rw [List.map_map]
  congr 1

/-- Bits of a `b`-bit entry. -/
def EB (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- An `N·b`-bit string as a database of `N` entries of `b` bits. -/
def dbEquiv (N b : ℕ) : (Fin (N * b) → Bool) ≃ (Fin N → Fin (2 ^ b)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)).trans
    (Equiv.arrowCongr (Equiv.refl _) (EB b))

lemma dbEquiv_apply (N b : ℕ) (D : Fin (N * b) → Bool) (k : Fin N) :
    dbEquiv N b D k = EB b (fun r => D (finProdFinEquiv (k, r))) := by
  simp [dbEquiv, Equiv.arrowCongr_apply, Equiv.curry]
  rfl

lemma dec_ok (N b : ℕ) (D : Fin (N * b) → Bool) (j : Fin (N * b)) :
    (EB b).symm (dbEquiv N b D (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2 = D j := by
  rw [dbEquiv_apply, Equiv.symm_apply_apply]
  exact congrArg D (finProdFinEquiv.apply_symm_apply j)

end MPCROPirAux

open MPCROPirAux

theorem solution : ∃ C : ℕ, ∀ (N b : ℕ) (X : Type) [Fintype X] [DecidableEq X] (ℓ : ℕ)
    (P : Protocol 2 X ℓ (PIR.In N (Fin (2 ^ b))) (PIR.Out (Fin (2 ^ b)))) (Q : ℕ) (ε δ : ℝ),
    P.QueryBound Q → P.SelfDelimiting → P.Correct (PIR.f N (Fin (2 ^ b))) ε →
    P.CutPrivateFor (PIR.f N (Fin (2 ^ b))) {0} δ (C * (Q + 1) ^ 2) →
    2 * ε + 4 * δ ≤ 2 / 5 →
    ∀ i : Fin N, (N * b : ℝ) / 50 ≤
      avg fun p : (Fin N → Fin (2 ^ b)) × P.Coins => (cost (P.trans (PIR.input p.1 i) p.2) : ℝ) := by
  obtain ⟨C, hC⟩ := MPCRO.eavesdrop
  refine ⟨C, ?_⟩
  intro N b X _ _ ℓ P Q ε δ hQ hsd hcor hpriv hεδ i
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp only [Nat.cast_zero, mul_zero, zero_div]
    exact avg_nonneg _ fun _ => Nat.cast_nonneg _
  -- the bit-level instance
  let x : (Fin (N * b) → Bool) → Fin (N * b) → ∀ a, PIR.In N (Fin (2 ^ b)) a :=
    fun D j => PIR.input (dbEquiv N b D) (finProdFinEquiv.symm j).1
  let dec : Fin (N * b) → PIR.Out (Fin (2 ^ b)) 1 → Bool :=
    fun j o => (EB b).symm o (finProdFinEquiv.symm j).2
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hS : ∀ D i i', ∀ a ∈ ({0} : Finset (Fin 2)), x D i a = x D i' a := by
    intro D i i' a ha
    rw [Finset.mem_singleton] at ha
    subst ha
    rfl
  have hSc : ∀ D D' i, ∀ a ∉ ({0} : Finset (Fin 2)), x D i a = x D' i a := by
    intro D D' i a ha
    have : a = 1 := by
      rw [Finset.mem_singleton] at ha
      omega
    subst this
    rfl
  have hfS : ∀ D i i', ∀ a ∈ ({0} : Finset (Fin 2)),
      PIR.f N (Fin (2 ^ b)) (x D i) a = PIR.f N (Fin (2 ^ b)) (x D i') a := by
    intro D i i' a ha
    rw [Finset.mem_singleton] at ha
    subst ha
    rfl
  have hdec : ∀ D j, dec j (PIR.f N (Fin (2 ^ b)) (x D j) 1) = D j := by
    intro D j
    exact dec_ok N b D j
  let i₀ : Fin (N * b) := finProdFinEquiv (i, ⟨0, hb⟩)
  obtain ⟨E, -, hE⟩ := hC P (PIR.f N (Fin (2 ^ b))) {0} 1 h1 (N * b) x dec hS hSc hfS hdec
    Q ε δ hQ hcor hpriv i₀
  have hdecode := MPCRO.decode P {0} (N * b) (fun D => x D i₀)
    (fun j O r τ => (E j r τ).eval O) hsd (fun j => by
      have := hE j
      refine le_trans ?_ this
      linarith)
  have hx₀ : ∀ D, x D i₀ = PIR.input (dbEquiv N b D) i := by
    intro D
    show PIR.input _ (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hb⟩))).1 = _
    rw [Equiv.symm_apply_apply]
  simp only [cost_cut_two, hx₀] at hdecode
  have heq := avg_equiv ((dbEquiv N b).prodCongr (Equiv.refl P.Coins))
    (fun p : (Fin N → Fin (2 ^ b)) × P.Coins => (cost (P.trans (PIR.input p.1 i) p.2) : ℝ))
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id] at heq
  rw [← heq]
  push_cast at hdecode
  exact hdecode
