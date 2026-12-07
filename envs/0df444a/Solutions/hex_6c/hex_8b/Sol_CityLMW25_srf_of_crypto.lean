-- Prove2me | solution 1 for CityLMW25.srf_of_crypto
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T19:52:15.821025+00:00
-- url     : https://prove2.me/submissions/f6c29b19-d3d2-4e56-b3a7-d043dae8c37c

import Mathlib
import Definitions.hex_cd.hex_fe.Def_CityLMW25


namespace CityLMW25
namespace OA

variable {X Y D Z α β : Type}

@[simp] lemma run_pure (O : X → Y) (a : α) : (pure a : OA X Y α).run O = a := rfl
@[simp] lemma run_query (O : X → Y) (x : X) (k : Y → OA X Y α) :
    (query x k).run O = (k (O x)).run O := rfl

lemma run_bind (O : X → Y) (A : OA X Y α) (f : α → OA X Y β) :
    (A.bind f).run O = (f (A.run O)).run O := by
  induction A with
  | pure a => rfl
  | query x k ih => exact ih (O x)

lemma run_inline (B : X → OA D Z Y) (R : D → Z) (A : OA X Y α) :
    (A.inline B).run R = A.run (fun x => (B x).run R) := by
  induction A with
  | pure a => rfl
  | query x k ih =>
    show ((B x).bind fun y => inline B (k y)).run R = _
    rw [run_bind]; exact ih _

lemma QB_mono {A : OA X Y α} {t t' : ℕ} (h : A.QB t) (ht : t ≤ t') : A.QB t' := by
  induction A generalizing t t' with
  | pure a => trivial
  | query x k ih =>
    cases t with
    | zero => exact absurd h (by simp [QB])
    | succ t =>
      obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
      exact fun y => ih y (h y) (by omega)

lemma QB_bind {A : OA X Y α} {f : α → OA X Y β} {s t : ℕ} (hA : A.QB s)
    (hf : ∀ a, (f a).QB t) : (A.bind f).QB (s + t) := by
  induction A generalizing s with
  | pure a => exact QB_mono (hf a) (by omega)
  | query x k ih =>
    cases s with
    | zero => exact absurd hA (by simp [QB])
    | succ s =>
      rw [show s + 1 + t = (s + t) + 1 by omega]
      exact fun y => ih y (hA y)

lemma QB_inline (B : X → OA D Z Y) {tB : ℕ} (hB : ∀ x, (B x).QB tB) {A : OA X Y α} {t : ℕ}
    (hA : A.QB t) : (A.inline B).QB (tB * t) := by
  induction A generalizing t with
  | pure a => trivial
  | query x k ih =>
    cases t with
    | zero => exact absurd hA (by simp [QB])
    | succ t =>
      show ((B x).bind fun y => inline B (k y)).QB (tB * (t + 1))
      rw [Nat.mul_succ, Nat.add_comm]
      exact QB_bind (hB x) fun y => ih y (hA y)

end OA

lemma srfOracle_run {D : Type} (R : D → Bool) : (fun x => (srfOracle D x).run R) = R := rfl

end CityLMW25

namespace CityLMW25

open OA

/-- Inline the crypto-oracle program into every algorithm of the scheme. -/
def inlineScheme {N M ℓ : ℕ} {X Y D : Type} (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) :
    OScheme N M ℓ D Bool where
  K := S.K
  St := S.St
  CK := S.CK
  CP := S.CP
  CQ := S.CQ
  CD := S.CD
  keygen c := (S.keygen c).inline B
  prep k db c := (S.prep k db c).inline B
  query k i c := (S.query k i c).inline B
  dec k st i a c := (S.dec k st i a c).inline B

theorem srf_of_crypto' {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) {tB tK tP tQ : ℕ}
    (hB : ∀ x, (B x).QB tB) (hq : S.QBounds tK tP tQ) :
    ∃ T : OScheme N M ℓ D Bool,
      T.QBounds (tB * tK) (tB * tP) (tB * tQ) ∧
      Fintype.card T.K = Fintype.card S.K ∧
      (∀ ε : ℝ, S.Correct B ε → T.Correct (srfOracle D) ε) ∧
      ∀ (Bq : ℕ) (δ : ℝ), S.Secure B Bq δ → T.Secure (srfOracle D) Bq δ := by
  refine ⟨inlineScheme S B, ⟨fun c => QB_inline B hB (hq.1 c),
    fun k db c => QB_inline B hB (hq.2.1 k db c), fun k i c => QB_inline B hB (hq.2.2 k i c)⟩,
    rfl, ?_, ?_⟩
  · intro ε h db i
    have := h db i
    simp only [inlineScheme, run_inline, srfOracle_run] at this ⊢
    exact this
  · intro Bq δ h db u v huv
    have := h db u v huv
    have e : ∀ w : Fin Bq → Fin N, (inlineScheme S B).view (srfOracle D) db w = S.view B db w := by
      intro w; funext x
      simp only [OScheme.view, inlineScheme, run_inline, srfOracle_run]
    rw [e u, e v]; exact this

end CityLMW25

open CityLMW25 in
theorem solution {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) {tB tK tP tQ : ℕ}
    (hB : ∀ x, (B x).QB tB) (hq : S.QBounds tK tP tQ) :
    ∃ T : OScheme N M ℓ D Bool,
      T.QBounds (tB * tK) (tB * tP) (tB * tQ) ∧
      Fintype.card T.K = Fintype.card S.K ∧
      (∀ ε : ℝ, S.Correct B ε → T.Correct (srfOracle D) ε) ∧
      ∀ (Bq : ℕ) (δ : ℝ), S.Secure B Bq δ → T.Secure (srfOracle D) Bq δ := by
  apply CityLMW25.srf_of_crypto' <;> assumption
