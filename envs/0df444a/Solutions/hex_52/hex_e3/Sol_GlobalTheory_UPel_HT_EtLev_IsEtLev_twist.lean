-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.IsEtLev.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:42.858356+00:00
-- url     : https://prove2.me/submissions/b7cf3ad8-7a94-47da-99ca-27faa505911b

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero
import Theorems.hex_ae.hex_9b.Thm_GlobalTheory_UPel_HT_EtLev_IsEtLev_congr_mk
import Theorems.hex_3d.hex_83.Thm_GlobalTheory_UPel_HT_EtLev_mk_liftAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {S : Scheme.{0}}
variable {b : Base D R} {N : ℕ} {s : S ⟶ Sp R} {o : Obj b N s} {w0 : Ideal (𝓞 D.F)} {r : ℕ}
  {lv : D.La → (𝟙_ (Over S) ⟶ o.A)}
namespace GlobalTheory.UPel.HT.EtLev
namespace IsEtLev
theorem _root_.solution (h : IsEtLev o w0 r lv) (g : LevGrp D w0 r) :
    IsEtLev o w0 r (fun x => lv (liftAct g x)) := by
  refine ⟨fun x y => ?_, fun c x => ?_, fun x hx => ?_, fun k _ _ pt => ⟨fun y hy => ?_, fun q hq => ?_⟩⟩
  · rw [← h.1]; apply h.congr_mk
    simp only [mk_liftAct, Submodule.Quotient.mk_add, map_add]
  · rw [← h.2.1]; apply h.congr_mk
    simp only [mk_liftAct, Submodule.Quotient.mk_smul, map_smul]
  · have : Submodule.Quotient.mk (p := wSub D w0 r) (liftAct g x) = 0 := by
      rw [mk_liftAct, (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
    exact h.2.2.1 _ ((Submodule.Quotient.mk_eq_zero _).1 this)
  · have h1 := ((Submodule.Quotient.mk_eq_zero _).2 ((h.2.2.2 k pt).1 _ hy))
    rw [mk_liftAct, LinearEquiv.map_eq_zero_iff] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1
  · obtain ⟨y, hy⟩ := (h.2.2.2 k pt).2 q hq
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (wSub D w0 r) (g.symm (Submodule.Quotient.mk y))
    refine ⟨x, ?_⟩
    rw [← hy, h.congr_mk (by rw [mk_liftAct, hx, LinearEquiv.apply_symm_apply])]
end IsEtLev
end GlobalTheory.UPel.HT.EtLev
