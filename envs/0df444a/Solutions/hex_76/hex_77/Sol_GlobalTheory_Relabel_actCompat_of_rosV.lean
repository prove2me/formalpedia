-- Prove2me | solution 1 for GlobalTheory.Relabel.actCompat_of_rosV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:35:26.286953+00:00
-- url     : https://prove2.me/submissions/fb9c323d-7866-45f0-abf6-521f80e1359d

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Definitions.hex_e6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValues
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionQuotientActionCompatOfRosatiValues
import Theorems.hex_19.hex_b2.Thm_GlobalTheory_Relabel_c_smul_val
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_Relabel_actq_cancel
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_5d.hex_66.Thm_GlobalTheory_Ex_GtValues_c_eq
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_f1.hex_87.Thm_GlobalTheory_Relabel_gtAct_values
import Theorems.hex_5c.hex_fc.Thm_GlobalTheory_Relabel_twJ_mulEquiv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.Relabel
namespace GlobalTheory.Relabel
theorem _root_.solution : GlobalFnsSt → BrGtSt → AllD fun {E} _ _ _ {H} D => letI := H.starRing; ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F] (A : ArcF D R F) (D' : DegPre R') [Module (𝓞 E) D'.X] (oa' : D'.OAct (𝓞 E)), D'.PsiEven → D'.TauBimult → ∀ (N' : NumD F) (ν' : NumOf D' F N') (k : ℕ) (β : A.N.Form k) (u : Fˣ) (r : ℕ → Fˣ) (J : NumD.Iso (A.N.twist β u) N'), Roots u r → A.Bal β → (∀ (x : 𝓞 E) y, ν'.eX (J.e (A.act x y)) = x • ν'.eX (J.e y)) → (∀ (x : 𝓞 E) b, J.φ (actV (N := A.N) A.ν A.oa.onB x b) = actV ν' oa'.onB x (J.φ b)) → (∀ a : 𝓞 E, ∃ ρ ρ', RosV A.ν A.oa.onB a ρ ∧ RosV ν' oa'.onB a ρ' ∧ ∀ b b' : A.N.A, ρ' (J.φ b) (J.φ b') * (J.h (actV (N := A.N) A.ν A.oa.onB (star a) b) * J.h b' * J.h (b * actV (N := A.N) A.ν A.oa.onB a b') : Fˣ) = ρ b b' * (J.h (actV (N := A.N) A.ν A.oa.onB (star a) b * b') * J.h b * J.h (actV (N := A.N) A.ν A.oa.onB a b') : Fˣ)) → ActCompat A.ν A.oa ν' oa' β u r J := by
  intro hG hB E _ _ _ H D
  letI := H.starRing
  intro R R' _ _ _ _ F _ _ _ _ A D' _ oa' he' hb' N' ν' k β u r J hr hbal hX hA hρ
  intro j hj x p₀ p₁ p₀' p₁' q₀ q₁ q₀' q₁' ⟨q, hqy, hqg, hqe⟩ h₀ h₁ t₀ t₁ h₀' h₁'
  obtain ⟨-, -, -, -, B⟩ := hB R A.D₀ A.even A.bimult F A.N A.ν
  obtain ⟨-, -, -, -, B'⟩ := hB R' D' he' hb' F N' ν'
  obtain ⟨τ, hτ, hτe, -⟩ := (twJ_mulEquiv F A.N N' k β u J).1 (r j) j (hr.pow hj)
  obtain ⟨qv, hqv, -⟩ := (B j).1 q
  obtain ⟨q', hq'⟩ := (B' j).2.1 (τ qv)
  have tq := (hτ qv _).1 rfl
  obtain ⟨ρ, ρ', hρ₁, hρ₂, hρ₃⟩ := hρ x
  obtain ⟨vb, vs⟩ := ((gtAct_values hG R A.D₀ F A.N A.ν (𝓞 E)).2 A.oa x ρ hρ₁ _ _ _ _ h₀.2 hqv.2).1 hqg
  have hy : qv.1.1.toAdd = A.act x q₀.1.1.toAdd := by
    rw [ArcF.act, A.ν.eX.eq_symm_apply, hqv.1, h₀.1, hqy]
  obtain ⟨P, ⟨Py, Pb, Ps⟩, Py', Pb', Ps'⟩ := tq
  obtain ⟨P₀, ⟨P₀y, P₀b, P₀s⟩, P₀y', P₀b', P₀s'⟩ := t₀
  refine ⟨q', ?_, ?_, ?_⟩
  · rw [← hq'.1, ← h₀'.1, Py', P₀y', Py, P₀y]
    exact (congrArg (fun y => ν'.eX (J.e y)) hy).trans (hX _ _)
  · refine ((gtAct_values hG R' D' F N' ν' (𝓞 E)).2 oa' x ρ' hρ₂ _ _ _ _ h₀'.2 hq'.2).2 ⟨?_, ?_⟩
    · rw [Pb', P₀b', Pb, P₀b, vb]
      exact hA _ _
    · rw [J.e.surjective.forall]
      intro (χ : A.N.X)
      have e₁ := vs χ
      have e₂ := Ps' χ
      have e₃ := P₀s' (A.act (star x) χ)
      have e₄ := hρ₃ (A.N.c χ) q₀.1.2.b
      have c₁ : (A.N.twist β u).c (A.act (star x) χ) = actV (N := A.N) A.ν A.oa.onB (star x) (A.N.c χ) :=
        c_smul_val A.ν A.oa (star x) χ
      rw [Ps, Pb, vb, hy, hbal] at e₂
      rw [P₀s, P₀b, c₁] at e₃
      have l : ν'.eX.symm (star x • ν'.eX (J.e χ)) = J.e (A.act (star x) χ) := by
        rw [ν'.eX.symm_apply_eq, hX]
      have c₂ : N'.c (J.e χ) = J.φ (A.N.c χ) := J.c_eq χ
      rw [l, c₂, P₀b', P₀b]
      exact actq_cancel e₁ e₂ e₃ e₄
  · refine ((B' j).2.2 q' p₁' _ _ hq' h₁').2 ?_
    rw [← (hτ q₁ q₁').2 t₁]
    exact (hτe _ _).1 (((B j).2.2 q p₁ _ _ hqv h₁).1 hqe)
end GlobalTheory.Relabel
