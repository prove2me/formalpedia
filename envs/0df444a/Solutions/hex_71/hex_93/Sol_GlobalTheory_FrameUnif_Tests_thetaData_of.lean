-- Prove2me | solution 1 for GlobalTheory.FrameUnif.Tests.thetaData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:59.582567+00:00
-- url     : https://prove2.me/submissions/295ec709-9e2a-47db-b22e-83fa8826799c

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.FrameUnif.Tests
theorem _root_.solution {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1))
    (M : ModelsOf F r) (k : Fin F.n) (Pf : Frame (M.X k).Ψ r → ((F.Di k).La →+ (Fin g → ℂ)))
    (per : IsPerFr e F M k Pf) (m : ℕ) (co : (Fin m → ℂ) ≃L[ℂ] Frame (M.X k).Ψ r)
    (ho : IsOpen (M.X k).dom) (hc : IsPreconnected (M.X k).dom)
    (holPer : IsHolPeriods (F.Di k) (fun j => relab c σ (e j).1) (co ⁻¹' (M.X k).dom) (fun b => Pf (co b)))
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (F.Di k).La)
    (sympl : ∀ a a', (F.Di k).EF (bas a) (bas a') = -omegaStd a a')
    (adapt : (∀ i, ∃ v, H.w0 ^ 4 • bas (Pi.single (Sum.inl i) 1) = bas (Pi.single (Sum.inl i) 1) + (8 : ℕ) • v) ∧
      ∀ i, ∃ v, H.w0 ^ 4 • bas (Pi.single (Sum.inr i) 1) = (8 : ℕ) • v)
    (h ta : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (norm : ∀ b ∈ co ⁻¹' (M.X k).dom, IsUnit (h b).det ∧ (ta b).IsSymm ∧ ((ta b).map Complex.im).PosDef ∧ ∀ i,
      h b *ᵥ Pf (co b) (bas (Pi.single (Sum.inl i) 1)) = Pi.single i 1 ∧
      h b *ᵥ Pf (co b) (bas (Pi.single (Sum.inr i) 1)) = ta b *ᵥ Pi.single i 1)
    (hol : ∀ i j, DifferentiableOn ℂ (fun b => h b i j) (co ⁻¹' (M.X k).dom) ∧
      DifferentiableOn ℂ (fun b => ta b i j) (co ⁻¹' (M.X k).dom)) :
    Nonempty (ThetaData e F M k) := by
  have hc' : IsPreconnected (co ⁻¹' (M.X k).dom) := co.toHomeomorph.isPreconnected_preimage.2 hc
  obtain ⟨c₁, c₂, h1, h2, fr, f1, f2, f3, f4, f5⟩ := F.theta k m _ (fun b => Pf (co b)) bas (-1) h ta
    (ho.preimage co.continuous) hc' holPer (fun a b => by simp [sympl])
    (fun b hb => ⟨(norm b hb).2.2.1, (norm b hb).2.2.2⟩)
  exact ⟨⟨Pf, per, fun x hx => by simpa using holPer.1 (co.symm x) (by simpa using hx), m, co, holPer, bas, sympl,
    adapt, h, ta, norm, hol, c₁, c₂, h1, h2, fr, f1, f2, f3, f4, f5⟩⟩
end GlobalTheory.FrameUnif.Tests
