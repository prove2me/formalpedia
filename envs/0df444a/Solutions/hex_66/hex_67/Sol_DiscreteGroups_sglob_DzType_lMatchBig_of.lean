-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lMatchBig_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:16.656537+00:00
-- url     : https://prove2.me/submissions/b94a5cc3-c68a-4e32-9041-32d2806cd20e

import Mathlib
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Theorems.hex_33.hex_2e.Thm_DiscreteGroups_sglob_DzType_aut_eps
import Theorems.hex_49.hex_69.Thm_DiscreteGroups_sglob_DzType_exists_addChar
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_31.hex_50.Thm_GlobalTheory_LocGL_IrrGL_isCusp_of
import Theorems.hex_8b.hex_05.Thm_GlobalTheory_LocLanglands_Laws_tw_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (H1 : LCusp) (H2 : LDepth) (HO : LOne) (HP : LPin) (HK : LKondo) (HFP : FinPair) (HPs : LPsi)
    (HG : GenSph) (HR : Red) (HT : LTw) (HE : GalEps) : LMatchBig := by
  intro E E' Ω _ _ _ _ _ _ _ _ _ _ _ _ g _ A w h w' h' rc hrc i hi n hn hbig hg hN a' ha' K _ _ red hr hk θ hθ τ hτ hf σ hs
    ξ hξ hξf
  by_cases h1 : n = 1
  · exact HO E E' Ω g A w h w' h' rc hrc i hi n hn h1 hg hN a' ha' K red hr hk θ hθ τ hτ hf σ hs ξ hξ hξf
  have hb : 16 * n ^ 2 < g := hbig.resolve_left h1
  have h2 : 2 ≤ n := by omega
  have hcard : Nat.card K = g ^ n := by
    have e : (𝓞 E' ⧸ w'.asIdeal) ≃+* K :=
      (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hr)
    rw [← hN, normV, Nat.card_congr e.toEquiv]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha, ε, hε, hL⟩ := hrc
  obtain ⟨ψ₀, h₀⟩ := exists_addChar g
  obtain ⟨ψ, hc, hψ, hl⟩ := HPs E w g i hi ψ₀ h₀
  obtain ⟨τ₀, ω, hsph, hω, hv⟩ := HG E w g i hi ψ₀ h₀ ψ hc hl m
  obtain ⟨κ, hκ, hKo⟩ := HK g (m + 1) h2 hb K hcard ψ₀ h₀
  have hcu : ∀ (τ' : FDRep ℂ (Gn g (m + 1))), IsCusp τ'.character →
      ∀ σ' : IrrRep (GL (Fin (m + 1)) (w.adicCompletion E)),
      GlobalTheory.SerSys.TameGen.Inflates (σ'.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) τ' → IsCuspidal σ'.ρ :=
    fun τ' hτ' σ' hs' => (IrrGL.isCusp_of.1 (H1 E w g i hi (m + 1) hn τ' hτ' σ' hs')).2
  have hy : IsIrrWD (rc (cls σ)) := (hL.cusp _).1 (H1 E w g i hi _ hn τ hτ σ hs)
  have ht : IsTameWD (rc (cls σ)) := (hL.depth _).1 (H2 E w g i hi _ τ σ hs)
  have hu : (rc (cls τ₀)).unr := (hL.sph _).1 hsph
  have hdu : (rc (cls τ₀)).lpDim = m := hL.dim _
  have e1 := aut_eps HFP HR i hi ψ₀ h₀ ψ hc hl m τ hτ _ (hKo θ hθ τ hτ hf) σ (hcu τ hτ σ hs) hs τ₀ ω hω hv _
    (hL.eps ψ hc hψ m σ τ₀ (hcu τ hτ σ hs))
  refine HP g (m + 1) h2 hb K hcard ψ₀ h₀ θ ξ hθ hξ fun χ₀ => ?_
  obtain ⟨χ, hχ, hlc, htw⟩ := HT E w g i hi (m + 1) K hcard hn χ₀
  obtain ⟨τ', σ', hθ', hτ', hf', hs', hcl⟩ := htw θ hθ τ hτ hf σ hs
  have e2 := aut_eps HFP HR i hi ψ₀ h₀ ψ hc hl m τ' hτ' _ (hKo _ hθ' τ' hτ' hf') σ' (hcu τ' hτ' σ' hs') hs' τ₀ ω hω hv _
    (hL.eps ψ hc hψ m σ' τ₀ (hcu τ' hτ' σ' hs'))
  rw [hcl, hL.tw_eq] at e2
  obtain ⟨r, hr0, e3⟩ := HE E E' Ω g A w h w' h' i hi (m + 1) h2 hg hN a' ha' K red hr hk a ha ε hε ψ₀ h₀ ψ hc hψ
    (rc (cls σ)) hy ht (hL.dim _) ξ hξ hξf (rc (cls τ₀)) hu χ₀ χ hχ hlc
  rw [hdu] at e3
  refine ⟨m * r, Nat.mul_pos (by omega) hr0, ?_⟩
  have hκr : (κ ^ m) ^ r ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hκ)
  refine mul_left_cancel₀ hκr ?_
  generalize (ε E w h ψ (((rc (cls σ)).lpTwist (χ.comp a) (ha.smooth hχ)).lpChar (rc (cls τ₀))) : ℂ) = e' at e2 e3
  generalize (ε E w h ψ ((rc (cls σ)).lpChar (rc (cls τ₀))) : ℂ) = e at e1 e3
  generalize (g : ℂ) ^ (m * (m + 1) ^ 2 / 2) = Q at e1 e2
  generalize (ω (-1) : ℂ) ^ m = o at e1 e2
  have f1 : κ ^ m * (gs ψ₀ (θ * nmChar K χ₀)⁻¹ * gs ψ₀ ξ⁻¹) ^ m = Q * o * (e' * gs ψ₀ ξ⁻¹ ^ m) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, ← e2]; ring
  have f2 : κ ^ m * (gs ψ₀ (ξ * nmChar K χ₀)⁻¹ * gs ψ₀ θ⁻¹) ^ m =
      Q * o * (e * gs ψ₀ (ξ * nmChar K χ₀)⁻¹ ^ m) := by
    rw [mul_pow, mul_left_comm, ← mul_pow, ← e1]; ring
  rw [pow_mul, pow_mul, ← mul_pow (κ ^ m), ← mul_pow (κ ^ m), f1, f2, mul_pow (Q * o), mul_pow (Q * o), e3]
end DiscreteGroups.sglob.DzType
