-- Prove2me | solution 1 for GlobalTheory.LevelTransport.sig_through
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:07.167484+00:00
-- url     : https://prove2.me/submissions/956876b9-a7df-4dc0-a7d6-4faeaf9319c2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIff
import Theorems.hex_f5.hex_fb.Thm_GlobalTheory_LevelTransport_le_div
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_LevelTransport_hasVal_iff
import Theorems.hex_42.hex_40.Thm_GlobalTheory_LevelTransport_hasVal_secSub
import Theorems.hex_a2.hex_5c.Thm_GlobalTheory_LevelTransport_fib_comp
import Theorems.hex_3a.hex_cc.Thm_GlobalTheory_LevelTransport_fib_fst
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S S' : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} {m : SABMap t' t f}
  {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {y' : Sp ℂ⸨X⸩ ⟶ S'} {y : Sp ℂ⸨X⸩ ⟶ S}
  {Φ' : GenPts A t' y'} {Φ : GenPts A t y} {h : pullback t'.G.hom y' ⟶ pullback t.G.hom y}
namespace GlobalTheory.LevelTransport
theorem _root_.solution (hw : w.IsGen) (hR : GenPts.Rel m w Φ' Φ) (h₁ : pullback.fst _ _ ≫ m.φ = h ≫ pullback.fst _ _)
    (h₂ : h ≫ pullback.snd _ _ = pullback.snd _ _) (k : ℕ) [NeZero k] (α : A.X) (th : (Fin A.gB → ℂ) → ℂ)
    (hth : th ∈ A.Theta k α) :
    ConstFam.SecThrough w (fun _ : Fin 1 => pullback.fst t'.G.hom y') (fun _ => pullback.fst t.G.hom y)
      (fun _ => (k : ℤ)) (Φ'.sig k α th) (Φ.sig k α th) h := by
  obtain ⟨a, ha⟩ := ConstFam.exists_secThrough (φ' := fun _ : Fin 1 => pullback.fst t'.G.hom y')
    hw t.PP.isLB t'.PP.isLB (fun _ => h₁) (Φ.sig k α th)
  have hv : ∀ v, ArcPts.HasVal (m := k) a (fib (Φ'.x v)) (Φ'.τ v) (A.FSum k α th v) := fun v => by
    refine (hasVal_iff t.PP.isLB t'.PP.isLB h₁ ha _ (τ := Φ.τ v) ?_ _).2 ?_
    · rw [fib_fst]
      exact fun j j' hj hj' => (hR.2 v).2 j j' (le_div hj hj')
    · rw [fib_comp h₁ h₂ (hR.2 v).1]
      exact Φ.val k α th hth v
  have e : a.f = (Φ'.sig k α th).f := funext fun i => sub_eq_zero.1
    (Φ'.sep k (secSub a (Φ'.sig k α th)) (fun v => hasVal_secSub (hv v) (Φ'.val k α th hth v)) i)
  intro Z r z p q hp hq
  rw [← e]
  exact ha Z r z p q hp hq
end GlobalTheory.LevelTransport
