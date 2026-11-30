-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_lift_ext_b32581988a40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:22.154136+00:00
-- url     : https://prove2.me/submissions/3ad815dd-3f2c-45b8-a87f-c0db84f6a4b9

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_13.hex_44.Thm_P2M_FubiniStudyChowHeightFormula__Adr_fe_uniq_bbd31e60e387
import Theorems.hex_47.hex_ce.Thm_P2M_FubiniStudyChowHeightFormula__Adr_nil_ker_b179f9f4bdee
import Theorems.hex_93.hex_69.Thm_P2M_FubiniStudyChowHeightFormula__Adr___eq_9b3be96c604b
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_ae.hex_c2.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_hom_ext_f153c4658b85
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (U : X.affineOpens) {d : ℕ} (t : MvPolynomial (Fin d) R →ₐ[R] Sec s U.1)
    (ht : t.toRingHom.FormallyEtale) {T : Thick (dp0 R) s} (a b : bas s U ⟶ T)
    (h : ∀ k, a.φ (t (MvPolynomial.X k)) = b.φ (t (MvPolynomial.X k))) : a = b := by
  have e1 : (a.φ.comp t : MvPolynomial (Fin d) R →ₐ[R] T.B) = b.φ.comp t :=
    MvPolynomial.algHom_ext (fun k => h k)
  have key := fe_uniq t.toRingHom ht T.π (nil_ker T) (a.φ : Sec s U.1 →+* T.B) (b.φ : Sec s U.1 →+* T.B)
    (RingHom.ext fun p => AlgHom.congr_fun e1 p) (RingHom.ext fun c => π_eq U a b c)
  apply Thick.hom_ext
  intro c
  exact RingHom.congr_fun key c
end FubiniStudyChowHeightFormula₂.Adr
