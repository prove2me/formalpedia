-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.ev_subQ_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:58.051391+00:00
-- url     : https://prove2.me/submissions/4fbf3794-364a-45d5-b822-8a91f55c148f

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
import Theorems.hex_2b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_const_side
import Theorems.hex_20.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_side
import Theorems.hex_24.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_one__c71dd5efa22d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {d d' : ℕ}
local notation "eX" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eXv
local notation "eZ'" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eZ
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
theorem _root_.solution {Qs : Fin d' → PS R 1 d} (hQ : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0)
    {f : PS R 2 d'} (A : Fin 2 → Pt R 1 d) (A' : Fin 2 → Pt R 1 d')
    (hA : ∀ j i, MvPowerSeries.constantCoeff (A j i) = 0) (hA' : ∀ j i, MvPowerSeries.constantCoeff (A' j i) = 0)
    (hc : ∀ j i, MvPowerSeries.subst (fun q : Fin 1 × Fin d => A j q.2) (Qs i) =
      MvPowerSeries.subst (fun q : Fin 1 × Fin d' => Qs q.2) (A' j i))
    (h : ev (n := 1) A' f = 1) : ev (n := 1) A (subQ Qs f) = 1 := by
  have hb : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin d => A p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p => hA p.1 p.2
  have hb' : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin d' => A' p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p => hA' p.1 p.2
  have hσ : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin d' => ev (n := 2) ![pt R d p.1] (Qs p.2)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (const_side hQ)
  have hq : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin d' => Qs q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => hQ q.2
  have h1 := congrArg (MvPowerSeries.subst (fun q : Fin 1 × Fin d' => Qs q.2)) h
  unfold ev at h1
  rw [subst_one' hq, MvPowerSeries.subst_comp_subst_apply hb' hq] at h1
  unfold ev subQ
  rw [MvPowerSeries.subst_comp_subst_apply hσ hb, ← h1]
  congr 1
  funext p
  rw [subst_side hb, hc]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
