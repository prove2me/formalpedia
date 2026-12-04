-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.primArc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:12.783155+00:00
-- url     : https://prove2.me/submissions/4345a99b-46f5-4f6a-b3c8-42a83065cbdd

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_7d.hex_b2.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_HK_eq
import Theorems.hex_4e.hex_4e.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_primWord
import Theorems.hex_2c.hex_2b.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_thick_lt
import Theorems.hex_07.hex_ec.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_mem_second_jump_set
import Theorems.hex_de.hex_7f.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_mem_fourth_jump_set
import Theorems.hex_ac.hex_61.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_ppval
import Theorems.hex_f6.hex_31.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_partModel
import Theorems.hex_19.hex_1e.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_rd
import Theorems.hex_7d.hex_f4.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_factV
import Theorems.hex_92.hex_94.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_sat
import Theorems.hex_fc.hex_17.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_bridge
import Theorems.hex_33.hex_2e.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_lLift_of
import Theorems.hex_a4.hex_dd.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_inv_Th
import Theorems.hex_9c.hex_8a.Thm_Formalism_ExponentWindows_E_PolynomialValuationLemmas_factV
import Theorems.hex_3f.hex_05.Thm_Formalism_ExponentWindows_E_Prim_dvd_ell
import Theorems.hex_dc.hex_29.Thm_Formalism_ExponentWindows_E_Prim_ell_nonunit
import Theorems.hex_25.hex_48.Thm_Formalism_ExponentWindows_E_Prim_lt_parM
import Theorems.hex_53.hex_65.Thm_Formalism_ExponentWindows_E_factorial_valuation_holds
import Theorems.hex_31.hex_90.Thm_Formalism_ExponentWindows_E_partner_fourth_fourth_form
import Theorems.hex_df.hex_0c.Thm_Formalism_ExponentWindows_G_BR_bridge
import Theorems.hex_56.hex_af.Thm_Formalism_ExponentWindows_G_constant_term_fourth_form
import Theorems.hex_7b.hex_c4.Thm_Formalism_ExponentWindows_G_constant_term_second_form
import Theorems.hex_87.hex_91.Thm_Formalism_ExponentWindows_G_descent_fixed_points_holds
import Theorems.hex_fd.hex_d8.Thm_Formalism_ExponentWindows_G_graded_third_clause_holds
import Theorems.hex_2f.hex_b2.Thm_Formalism_ExponentWindows_G_partners_model_holds
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  [NeZero n] {V₁ V₂ : Type} [AddCommGroup V₁] [Module (PowerSeries O) V₁] [AddCommGroup V₂]
  [Module (PowerSeries O) V₂] {L₁ : Lat B n V₁} {L₂ : Lat B n V₂}
  {LL : Type} [Field LL] [Algebra O LL] {Ks : ℕ → Type} [∀ s, CommRing (Ks s)]
  [∀ s, Algebra LL (Ks s)] {Δ : Type}
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {eO : ℕ} {u x : Oˣ} (hB : FinalBase B ϖ eO u x LL)
    {Cu : Cuts n} {kd : ZMod n → Kind} {bb : ZMod n → ℕ} {j g G₀ Sz η hh sig rr kap ellmax : ℕ}
    (hN : FinalNum B.ℓ Cu kd bb j g G₀ Sz η hh sig rr kap ellmax)
    (hL₁ : FinalLat L₁ Cu kd bb j G₀ Sz η hh) (hL₂ : FinalLat L₂ Cu kd bb j G₀ Sz η hh)
    {h : LatHom L₁ L₂} (hW : WPrimeCuts h Cu rr) {c : ZMod n} (hc : c ∈ Cu.cuts)
    (hA : FinalArc h c (Cu.ell c) (HArc g G₀ Sz η kd bb c) LL Ks Δ ϖ u j (parM B.ℓ hh g) g G₀ Sz η
      (kindAt kd c) (sizeAt bb c)) :
    PrimArc h c (Cu.ell c) (HArc g G₀ Sz η kd bb c) g sig rr (parA sig rr g ellmax) kap ϖ := by
  obtain ⟨A, hP⟩ := hA
  have hpB := hB.prim
  have hℓ2 : 2 ≤ B.ℓ := by have := hpB.three_le; omega
  have hdvd : ϖ ∣ (B.ℓ : O) := Prim.dvd_ell hpB.one_le_e hpB.assoc
  have hnu : ¬ IsUnit (B.ℓ : O) := Prim.ell_nonunit hϖ hpB.one_le_e hpB.assoc
  have hV : FactVval u B.ℓ := factorial_valuation_holds O B.ℓ u x hpB.prime hpB.three_le hnu hB.u_eq
  have hinj : Function.Injective (algebraMap O LL) :=
    haveI := hB.frac
    IsFractionRing.injective O LL
  have hne : algebraMap O LL (B.ℓ : O) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (hpB.assoc.ne_zero_iff.2 (pow_ne_zero _ hϖ.ne_zero))
  have hϖ0 : algebraMap O LL ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
  have hgb : ∀ s < Cu.ell c, kindAt kd c s ≠ Kind.thin → g < sizeAt bb c s :=
    fun s _ hk => hN.g_lt_b _ hk
  have hbh : ∀ s < Cu.ell c, kindAt kd c s ≠ Kind.thin → sizeAt bb c s + Sz ≤ hh :=
    fun s _ hk => hN.b_le_h _ hk
  have hnum : G.HeightNumerics (Cu.ell c) j B.ℓ (parM B.ℓ hh g) g G₀ Sz η hh (kindAt kd c) (sizeAt bb c) :=
    ⟨Prim.lt_parM B.ℓ hh g hℓ2, hN.G_le_g, hN.S_le_g, hN.η_le_g, hN.g_le_h,
      fun s hs hk => ⟨hbh s hs hk, thick_lt hN.thin_after hc hs hk⟩⟩
  have hE : Cu.ell c ≤ Cu.ell c - 1 + 1 := by omega
  obtain ⟨p4c₁, p4a₁, p4b₁, pt₁, p3₁, -⟩ := G.partners_model_holds O ϖ B n V₁ L₁ c (Cu.ell c) _ _
    A.r₁ A.S₁ LL Ks Δ A.D₁ A.R₁ j (parM B.ℓ hh g) g G₀ Sz hh sig A.e₁ A.lam₁ hϖ hdvd hpB.prime
    hpB.three_le hpB.e3 hpB.e4 hN.one_le_j (hN.j_le_ell c hc) hN.sigOK
    (partModel hP.lev₁ hL₁.invX hL₁.invP hL₁.prim.p9 (fun s _ => hL₁.p5h _) (fun _ _ => rfl)
      hne hnum)
  obtain ⟨p4c₂, p4a₂, p4b₂, pt₂, p3₂, flr₂⟩ := G.partners_model_holds O ϖ B n V₂ L₂ c (Cu.ell c) _ _
    A.r₂ A.S₂ LL Ks Δ A.D₂ A.R₂ j (parM B.ℓ hh g) g G₀ Sz hh sig A.e₂ A.lam₂ hϖ hdvd hpB.prime
    hpB.three_le hpB.e3 hpB.e4 hN.one_le_j (hN.j_le_ell c hc) hN.sigOK
    (partModel hP.lev₂ hL₂.invX hL₂.invP hL₂.prim.p9 (fun s _ => hL₂.p5h _) (fun _ _ => rfl)
      hne hnum)
  refine ⟨A.r₁, A.r₂, A.S₁, A.S₂, A.m, sizeAt bb c, kindAt kd c, A.U₁, A.U₂,
    G.PPoly u B.ℓ (Cu.ell c - 1) (jumpWindows (Cu.ell c) g (kindAt kd c) (sizeAt bb c)),
    G.PPoly u B.ℓ (Cu.ell c - 1) (wideWindows (Cu.ell c) g G₀ Sz η (kindAt kd c) (sizeAt bb c)), ?_⟩
  exact
    { p4c₁ := p4c₁
      p4c₂ := p4c₂
      equiv₁ := hP.lev₁.equiv
      equiv₂ := hP.lev₂.equiv
      k2iii := G.graded_third_clause_holds O B n V₂ L₂ c (Cu.ell c) _ A.r₂ A.S₂ LL Ks Δ A.D₂ A.R₂ B.ℓ
        (by omega) (fun s hs => ⟨hP.lev₂.k1c s hs, factV hP.lev₂ hne hV s hs⟩)
      rd₁ := rd hP.lev₁ hN.G_le_g hN.S_le_g hN.η_le_g hgb
      rd₂ := rd hP.lev₂ hN.G_le_g hN.S_le_g hN.η_le_g hgb
      k3a2 := G.constant_term_second_form O B n V₂ L₂ c (Cu.ell c) _ A.r₂ A.S₂ LL Ks Δ A.D₂ A.R₂ u B.ℓ
        (Cu.ell c - 1) g _ hP.lev₂.k1b hP.lev₂.hasU hE hP.lev₂.k1c (fun s hs => by
          rw [hP.lev₂.kind_eq s hs, hP.lev₂.b_eq s hs]
          exact ⟨hgb s hs, fun i hi => mem_second_jump_set hs hi⟩)
      k3a4 := G.constant_term_fourth_form O B n V₁ L₁ c (Cu.ell c) _ A.r₁ A.S₁ LL Ks Δ A.D₁ A.R₁ u B.ℓ
        (Cu.ell c - 1) g _ hP.lev₁.k1b hP.lev₁.hasU hE
        (fun s hs => ⟨hP.lev₁.k1c s hs, hP.lev₁.k1d s hs⟩) (fun s hs => (hP.lev₁.filt s hs).1)
        (fun s hs v z hv h1 hz => mem_fourth_jump_set hs (hP.lev₁.jumps s hs) hv h1 hz)
      dcFix := G.descent_fixed_points_holds O B n V₁ L₁ c (Cu.ell c) _ A.r₁ A.S₁ LL Ks Δ A.D₁ A.R₁
      partner₁ := pt₁
      partner₂ := pt₂
      p3₁ := p3₁
      p3₂ := p3₂
      flReg := flr₂
      p4a₁ := p4a₁
      p4a₂ := p4a₂
      p4b₁ := p4b₁
      p4b₂ := p4b₂
      bridge₁ := bridge hϖ hP.lev₁ hB.frac
      bridge₂ := bridge hϖ hP.lev₂ hB.frac
      mapFl := hP.mapFl
      p4d := partner_fourth_fourth_form O B n V₁ V₂ L₁ L₂ h c (Cu.ell c) g rr (inv_Th L₁ hL₁.invP _ _)
        (inv_Th L₂ hL₂.invP _ _) (hW c hc)
      lLift := lLift_of hP.lev₁.span hP.lev₂.span hP.lev₂.ind hP.prLIs (hW _ (Cu.prev_mem c hc))
      cMap := hP.cMap
      ppval := ppval u hpB.prime hV (hN.kapOK c hc)
      sat₁ := sat hP.lev₁ hϖ0
      sat₂ := sat hP.lev₂ hϖ0
      b_le_H := fun s _ hk => by
        change sizeAt bb c s ≤ Formalism.ExponentWindows.G.HK g G₀ Sz η (kindAt kd c s) (sizeAt bb c s)
        rw [HK_eq, hk]
        simp only [hJ]
        omega
      g_lt_b := hgb
      word := primWord (hN.word c hc) }
end Formalism.ExponentWindows.E.JumpSetWindowBounds
