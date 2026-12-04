-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MuThick.muB_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:36:25.792319+00:00
-- url     : https://prove2.me/submissions/46946976-5cfa-4a6f-8356-7b68d383763e

import Mathlib
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_df.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DPullCEqZero
import Theorems.hex_99.hex_83.Thm_GlobalTheory_CompanionTheory_MuThick_d_pullC_eq_zero
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuThick
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.MuThick
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (l s s' : ℕ) (𝒱 : Set X.Opens) (h : TS γ q l s 𝒱 ≤ TS γ q l s' 𝒱) (j : ℕ) (x : HdR q j) :
    (incl h).o.pull j (muB γ q l s' 𝒱 j x) = muB γ q l s 𝒱 j x := by
  obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (CH.cx (GlobalTheory.LogCris.O (smFun X q))) j).1 x
  have d1 : ∀ (s₀ : ℕ), CH.d _ j ((CH.Mor.restrict (GlobalTheory.LogCris.O (smFun X q)) (TO q l s₀ 𝒱).ι).pullC j a) = 0 := fun s₀ =>
    d_pullC_eq_zero _ j a ha
  have d2 : ∀ (s₀ : ℕ), CH.d _ j ((smO γ q l s₀ 𝒱).o.pullC j ((CH.Mor.restrict (GlobalTheory.LogCris.O (smFun X q)) (TO q l s₀ 𝒱).ι).pullC j a)) = 0 := fun s₀ =>
    d_pullC_eq_zero _ j _ (d1 s₀)
  have d3 : CH.d _ j ((incl h).o.pullC j ((smO γ q l s' 𝒱).o.pullC j ((CH.Mor.restrict (GlobalTheory.LogCris.O (smFun X q)) (TO q l s' 𝒱).ι).pullC j a))) = 0 :=
    d_pullC_eq_zero _ j _ (d2 s')
  have e : ∀ s₀ : ℕ, muB γ q l s₀ 𝒱 j ((CH.cx (GlobalTheory.LogCris.O (smFun X q))).cls a ha) =
      (CH.cx _).cls _ (d2 s₀) := fun s₀ =>
    (congrArg ((smO γ q l s₀ 𝒱).o.pull j) (CrystallineSemistableComparison.P.mapH_cls (CH.Mor.restrict (GlobalTheory.LogCris.O (smFun X q)) (TO q l s₀ 𝒱).ι).hom j a ha (d1 s₀))).trans
      (CrystallineSemistableComparison.P.mapH_cls (smO γ q l s₀ 𝒱).o.hom j _ (d1 s₀) (d2 s₀))
  rw [e s', e s]
  refine (CrystallineSemistableComparison.P.mapH_cls (incl h).o.hom j _ (d2 s') d3).trans ?_
  have key : ∀ (b : CH.Cn (CH.modF (sP (TS γ q l s 𝒱)).A) j) (hb : CH.d _ j b = 0),
      b = (smO γ q l s 𝒱).o.pullC j ((CH.Mor.restrict (GlobalTheory.LogCris.O (smFun X q)) (TO q l s 𝒱).ι).pullC j a) →
      (CH.cx (CH.modF (sP (TS γ q l s 𝒱)).A)).cls b hb = (CH.cx _).cls _ (d2 s) := by
    rintro _ _ rfl
    rfl
  refine key _ d3 ?_
  funext t
  rfl
end GlobalTheory.CompanionTheory.MuThick
