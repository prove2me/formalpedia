-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.valIntAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:50.103608+00:00
-- url     : https://prove2.me/submissions/f33a83fa-bef5-4aeb-994d-06d27afe3954

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c1.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_IntSpanGSmul
import Theorems.hex_f2.hex_14.Thm_Formalism_L2_G_RelativeIndexFlags_intSpanG_smul
import Theorems.hex_2b.hex_7b.Thm_Formalism_L2_G_RelativeIndexFlags_fnOf_congr
import Theorems.hex_31.hex_b9.Thm_Formalism_L2_G_RelativeIndexFlags_atInf_bc
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_G_RelativeIndexFlags_isTr_trF
import Theorems.hex_2c.hex_01.Thm_Formalism_L2_G_RelativeIndexFlags_isTr_trF_inv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ}
  {G : GAtP p} {e : LL →+* G.Kf} {A : LocAt F E n G} {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
  {V cls : Type} [AddCommGroup V] [Module LL V] {embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ)}
  {yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (hcore : WeylLatticeDescent) (hfrac : IsFractionRing G.O G.Kf)
    (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (R0 : Subring LL) (hR0 : ∀ x, x ∈ R0 ↔ e x ∈ Set.range (algebraMap G.O G.Kf))
    (lam : Tau → DomWeight n) (hw : WtTie G.P A.rk pos lam)
    (hex : ValEx S emb embLL G A pos embV yc)
    (Bas : cls → GL (Fin n) E → Prop) (hBex : ∀ c, ∃ B', Bas c B')
    (hlat : ∀ (i : G.comp) (L : G.P.Tup) (c : cls) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (γ : GL (Fin n) E) (κ : S.U),
      (∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) →
      γ ∈ UJ (σ : E →+* E) J → A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * (yc c).1 * κ.1) →
      ∀ B', Bas c B' → ∀ v (s : Fin (G.P.n' v)), extO G.O (G.P.ι v) (G.P.σ v) s.val (L v) =
        colSpan G.O ((nAt G.P A.rk pos (fun τ => bc (tE τ) (A.B⁻¹ * γ * B')) v s).map e))
    (hchi : ∀ κ : S.U, ∃ r ∈ R0, r⁻¹ ∈ R0 ∧ embLL r = (S.chi κ : ℂ)) :
    ValIntAt S emb embLL G e A pos embV yc (fun x c => ∀ B', Bas c B' → ∃ P ∈ IntSpanG embLL R0 lam,
      ∀ z, embV x c z = fnOf _ (shiftOf lam) (atInf emb ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) P z) := by
  rintro x i L c hL ⟨g, γ, κ, hg, hγ, hpt⟩
  have hQ := valC_spec hex x i L hL
  have hval := hQ.2 g hg c γ hγ κ hpt
  have hcmp : cmpC S emb embLL G e A pos embV yc x i L = MvPolynomial.map e (valC S emb embLL G A pos embV yc x i L) := by
    unfold cmpC; rw [if_pos hL]
  rw [hcmp]
  obtain ⟨r, hr, hr', hrχ⟩ := hchi κ
  have hr0 : embLL r ≠ 0 := by rw [hrχ]; exact (S.chi κ).ne_zero
  have hM : (fun τ => ((bc (tE τ) A.B⁻¹ : GL (Fin n) LL) : Matrix (Fin n) (Fin n) LL).map embLL) = crdB emb A.B := by
    funext τ; ext a b; exact htE τ _
  have hNM : ∀ B' : GL (Fin n) E, (fun τ => (((bc (tE τ) (A.B⁻¹ * γ * B'))⁻¹ * bc (tE τ) A.B⁻¹ : GL (Fin n) LL) :
      Matrix (Fin n) (Fin n) LL).map embLL) = atInf emb ((B'⁻¹ * γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
    intro B'
    funext τ
    have e1 : (bc (tE τ) (A.B⁻¹ * γ * B'))⁻¹ * bc (tE τ) A.B⁻¹ = bc (tE τ) (B'⁻¹ * γ⁻¹) := by
      rw [← map_inv, ← map_mul]; congr 1; group
    rw [e1]
    ext a b; exact htE τ _
  have hfn : ∀ (B' : GL (Fin n) E) (Pp : MvPolynomial (Tau × Fin n × Fin n) ℂ) (z z' : Frames (gramC J emb)),
      IsTr (atInf emb (γ : Matrix (Fin n) (Fin n) E)) z' z →
      fnOf (gramC J emb) (shiftOf lam) (atInf emb ((B'⁻¹ * γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) Pp z =
        fnOf (gramC J emb) (shiftOf lam) (atInf emb ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) Pp z' := by
    intro B' Pp z z' hz
    refine fnOf_congr _ _ _ _ _ _ _ fun τ => ?_
    rw [hz τ, atInf_bc, atInf_bc, atInf_bc, ← Matrix.mul_assoc, ← Units.val_mul, ← map_mul]
    congr 3
    group
  have hc := fun B' (hB' : Bas c B') => hcore G.P A.rk pos (gramC J emb) embLL e R0 hfrac hR0 lam hw (fun τ => bc (tE τ) A.B⁻¹)
    (fun τ => bc (tE τ) (A.B⁻¹ * γ * B')) L (hlat i L c g γ κ hg hγ hpt B' hB') (valC S emb embLL G A pos embV yc x i L)
  constructor
  · intro hmem B' hB'
    obtain ⟨Pp, hPp, hev⟩ := (hc B' hB').1 hmem
    refine ⟨embLL r⁻¹ • Pp, intSpanG_smul _ _ _ _ hr' hPp, fun z' => ?_⟩
    have h1 := hev (trF emb γ z')
    rw [hM, hNM, hval _ z' (isTr_trF emb γ z'), hfn B' Pp _ z' (isTr_trF emb γ z'), ← hrχ] at h1
    rw [map_smul, Pi.smul_apply, ← h1, smul_eq_mul, map_inv₀, inv_mul_cancel_left₀ hr0]
  · intro hI
    obtain ⟨B', hB'⟩ := hBex c
    obtain ⟨Pp, hPp, hev⟩ := hI B' hB'
    refine (hc B' hB').2 ⟨embLL r • Pp, intSpanG_smul _ _ _ _ hr hPp, fun z => ?_⟩
    rw [hM, hNM, hval z _ (isTr_trF_inv emb γ z), hfn B' _ z _ (isTr_trF_inv emb γ z), map_smul, Pi.smul_apply, ← hev, hrχ,
      smul_eq_mul]
end Formalism.L2.G.RelativeIndexFlags
