-- Prove2me | solution 1 for GlobalTheory.HolRead.Descent.descent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:53:15.76795+00:00
-- url     : https://prove2.me/submissions/94fb76bc-cbfd-4033-92da-6a72688dc030

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondenceStatement
import Definitions.hex_ec.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicExpansionInDictionary
import Theorems.hex_a7.hex_5c.Thm_GlobalTheory_HolRead_Descent_archM_eq_of_frIs
import Theorems.hex_72.hex_10.Thm_GlobalTheory_HolRead_Descent_archM_mul
import Theorems.hex_5d.hex_6d.Thm_GlobalTheory_HolRead_Descent_lact_mul
import Theorems.hex_6f.hex_01.Thm_GlobalTheory_HolRead_Descent_lact_rmul
import Theorems.hex_17.hex_75.Thm_GlobalTheory_T_frame_unit_correspondence
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_T_gramSchmidt_flagDomain_orthonormalFrames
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
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Descent
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → Data D.host.E r) (dict : GA D V → Σ k, Frame (X k).Ψ r) (Kf : Subgroup (GA D V)) (x₀ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (ψ : GA D V → ℂ), IsInfFam θ → BaseDict θ V hr X dict Kf x₀ → (∀ k, ∀ γ ∈ (X k).Γ, (X k).χ (la k) γ = 1) → (∀ γ ∈ GQ V, ∀ g, ψ (γ * g) = ψ g) → (∀ k ∈ Kf, ∀ g, ψ (g * k) = ψ g) → (∀ (k : Comp) (g : GA D V), ∃ Q : Frame (X k).Ψ r → ℂ, DifferentiableOn ℂ Q (X k).dom ∧ (∀ y ∈ (X k).dom, ∀ b ∈ Bor (X k).Ψ r, Q (rmul y b) = bchar (la k) b * Q y) ∧ ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr (X k) x₀ u y → Q y = ψ (g * u)) → ∃ P : FDSec X, (∀ k, (X k).IsSec (la k) (P k)) ∧ (∀ g, ψ g = P (dict g).1 (dict g).2) ∧ ∀ C : ℝ, (∀ g, ‖ψ g‖ ≤ C) → ∀ k, ∀ y ∈ (X k).dom, (X k).pnorm (la k) (P k) y ≤ C := by
  intro D θ V r hr Comp X dict Kf x₀ la ψ hθ hB hχ hL hR hQ
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hF : ∀ (k : Comp) (h h' : GA D V) (z : Frame (X k).Ψ r), ∀ γ ∈ (X k).Γ,
      dict h = ⟨k, z⟩ → dict h' = ⟨k, lact γ z⟩ → ψ h' = ψ h := by
    intro k h h' z γ hγ e e'
    have key : ∀ p : Σ k, Frame (X k).Ψ r, p = ⟨k, z⟩ →
        ∃ γ' ∈ (X p.1).Γ, dict h' = ⟨p.1, lact γ' p.2⟩ := by
      rintro p rfl
      exact ⟨γ, hγ, e'⟩
    obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hB3 h h' (key _ e)
    rw [hR κ hκ, hL δ hδ]
  have hK : ∀ k : Comp, ∃ Q : Frame (X k).Ψ r → ℂ, DifferentiableOn ℂ Q (X k).dom ∧
      (∀ y ∈ (X k).dom, ∀ b ∈ Bor (X k).Ψ r, Q (rmul y b) = bchar (la k) b * Q y) ∧
      ∀ y, IsUnitFr (X k) y → ∃ h, ∃ γ ∈ (X k).Γ, dict h = ⟨k, lact γ y⟩ ∧ Q y = ψ h := by
    intro k
    obtain ⟨hM, hN, g, rfl⟩ := hB1 k
    obtain ⟨U1, U2, -, U4, -⟩ := GlobalTheory.T.frame_unit_correspondence D θ V r hr (X (dict g).1) x₀ hθ hM hN
    obtain ⟨γ, hγ, hfr, hu⟩ := hB2 g
    obtain ⟨a, ha, hfa⟩ := U2 _ (U1 _ _ hfr)
    have ea := archM_eq_of_frIs hM hN hfr hfa
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hQ (dict g).1 (γ * g * a⁻¹)
    refine ⟨Q, hQ1, hQ2, fun y hy => ?_⟩
    obtain ⟨v, hv, hfv⟩ := U2 y hy
    obtain ⟨γ', hγ', y', hd, hfy'⟩ := hu (a⁻¹ * v) (mul_mem (inv_mem ha) hv)
    have hfy : FrIs θ V hr (X (dict g).1) x₀ v y' := by
      intro ρ τ hτ
      rw [hfy' ρ τ hτ, archM_mul V _ (γ * g), ea ρ, ← archM_mul, mul_inv_cancel_left]
    obtain rfl : y' = y := U4 v _ _ hfy hfv
    refine ⟨_, γ', hγ', hd, ?_⟩
    rw [hQ3 v hv _ hfv, ← hL γ hγ (g * (a⁻¹ * v))]
    simp only [mul_assoc]
  choose P hP1 hP2 hP3 using hK
  refine ⟨P, fun k => ⟨hP1 k, hP2 k, fun γ hγ x hx => ?_⟩, fun g => ?_, fun C hC k x hx => ?_⟩
  · obtain ⟨G1, G2, -, -, G5, -⟩ := GlobalTheory.T.gramSchmidt_flagDomain_orthonormalFrames D.host.E r (X k)
    obtain ⟨y, hy, b, hb, rfl⟩ := G2 x hx
    have hy' := G5 y hy γ hγ
    obtain ⟨h, γ₁, hγ₁, hd, he⟩ := hP3 k y hy
    obtain ⟨h', γ₂, hγ₂, hd', he'⟩ := hP3 k _ hy'
    have e : ψ h' = ψ h := by
      refine hF k h h' _ (γ₂ * γ * γ₁⁻¹) (mul_mem (mul_mem hγ₂ hγ) (inv_mem hγ₁)) hd ?_
      rw [hd', ← lact_mul, ← lact_mul, inv_mul_cancel_right]
    rw [hχ k γ hγ, one_mul, lact_rmul, hP2 k _ (G1 _ hy') b hb, hP2 k _ (G1 _ hy) b hb, he, he', e]
  · obtain ⟨hM, hN, -⟩ := hB1 (dict g).1
    obtain ⟨U1, -⟩ := GlobalTheory.T.frame_unit_correspondence D θ V r hr (X (dict g).1) x₀ hθ hM hN
    obtain ⟨γ, -, hfr, -⟩ := hB2 g
    obtain ⟨h, γ₁, hγ₁, hd, he⟩ := hP3 _ _ (U1 _ _ hfr)
    rw [he]
    exact (hF _ g h _ γ₁ hγ₁ rfl hd).symm
  · obtain ⟨G1, G2, -, -, -, -, G7⟩ := GlobalTheory.T.gramSchmidt_flagDomain_orthonormalFrames D.host.E r (X k)
    obtain ⟨y, hy, b, hb, rfl⟩ := G2 x hx
    rw [G7 (la k) (P k) y hy b hb (hP2 k y (G1 y hy) b hb)]
    obtain ⟨h, -, -, -, he⟩ := hP3 k y hy
    rw [he]
    exact hC h
