-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.cochain_fromTriv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:37:15.538965+00:00
-- url     : https://prove2.me/submissions/b1b7599a-8526-4004-9591-3e0b08787c05

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_8e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetExtensionSquareZero
import Definitions.hex_95.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphism
import Theorems.hex_b5.hex_5d.Thm_GlobalTheory_AnPer_Charts_exists_jet_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
namespace GlobalTheory.AnPer.Charts
theorem _root_.solution (K : Charts F) (h : C1 K.Oc) (l : Λ)
    (H : ∀ (k : K.K) (T : K.Obj) (χ : K.jet k ⟶ T), χ.deg = l → h _ _ (jet0 k ≫ χ) = h _ _ (jet1 k ≫ χ))
    {k : K.K} (T : K.Obj) (hle : K.le l T.k k) (ρ : Hol (K.W k) →+* T.C)
    (hρ : Close T.J (T.ρ.comp (sh hle)) ρ) :
    ∀ hc : ∀ f, ρ (K.cst k f) = algebraMap (Hol F.V) T.C f,
      h _ _ (fromTriv T hle ρ hc hρ) = h _ _ (ptHom T hle) := by
  induction hρ with
  | refl => intro hc; rfl
  | @tail ρ₁ ρ₂ hab s ih =>
    intro hc₂
    obtain ⟨n, h1, h2, h3⟩ := s
    have hc₁ : ∀ f, ρ₁ (K.cst k f) = algebraMap (Hol F.V) T.C f := fun f ↦ by
      rw [← hc₂ f, h3]
      simp [dw_cst]
    rw [← ih hc₁]
    obtain ⟨χ, hdeg, e0, e1, -⟩ := GlobalTheory.AnPer.Charts.exists_jet_factor K (fromTriv T hle ρ₁ hc₁ hab)
      (fromTriv T hle ρ₂ hc₂ (Relation.ReflTransGen.tail hab ⟨n, h1, h2, h3⟩)) n rfl h1 h2 (fun x ↦ h3 x)
    rw [← e0, ← e1]
    exact (H k T χ hdeg).symm
end GlobalTheory.AnPer.Charts
