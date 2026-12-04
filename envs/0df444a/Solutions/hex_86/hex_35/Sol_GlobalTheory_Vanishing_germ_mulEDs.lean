-- Prove2me | solution 1 for GlobalTheory.Vanishing.germ_mulEDs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:17:17.19983+00:00
-- url     : https://prove2.me/submissions/afc5b102-c97c-41ad-896a-b1b63dd0e646

import Mathlib
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Theorems.hex_17.hex_57.Thm_GlobalTheory_Vanishing_germ_secOn
import Theorems.hex_fb.hex_db.Thm_GlobalTheory_Adelic_ideal_cutIdeal
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_a8.hex_4d.Thm_ReciprocityTheory_AnForm_R_mem_support_iff_stalkId
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map mem_support_iff_stalkId)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
open GlobalTheory.Adelic (cutIdeal ideal_cutIdeal mem_support_cutIdeal)
open H0
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L A B : LB Y}
  (hL : L.IsLB) (hA : A.IsLB) (hB : B.IsLB) (s : Fin D → L.Sec)
variable (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
variable {n l : ℤ} {O : Y.Opens}
variable (e : (LB.div A (tw B L D)).Sec)
variable (he : SuppIn (nonzeroLocus e) (cutIdeal hL s))
namespace GlobalTheory.Vanishing
theorem _root_.solution (g : sectionsOnClosedSubscheme p (tw B L n) (cutIdeal hL s)) (z : (cutIdeal hL s).subscheme)
    (i : K.bundle.ι) (a : A.ι) (b : B.ι) (j : L.ι)
    (hi : (cutIdeal hL s).subschemeι z ∈ K.bundle.U i) (ha : (cutIdeal hL s).subschemeι z ∈ A.U a)
    (hb : (cutIdeal hL s).subschemeι z ∈ B.U b) (hj : (cutIdeal hL s).subschemeι z ∈ L.U j) :
    germ (fun _ => twIdx (M := tens K.bundle A) n (i, a) j) z (Opens.mem_top z)
        (mem_pull.2 ((mem_tw_U (M := tens K.bundle A)).2 ⟨⟨hi, ha⟩, hj⟩))
        (mulEDs K hL hA hB s hS n e he g) =
      ((cutIdeal hL s).subschemeι.stalkMap z).hom
          (ger _ (memInf ha (mem_tw_U.2 ⟨hb, hj⟩)) (e.f (a, twIdx D b j)) *
            ger _ (memInf hi hj) (K.jacFun s i j)) *
        germ (fun _ => twIdx n b j) z (Opens.mem_top z) (mem_pull.2 (mem_tw_U.2 ⟨hb, hj⟩)) g := by
  rw [map_mul, mul_assoc]
  exact (((quotChart K.isLB hA hB hL rfl).pull _).germ_mul _ _ (i, a, b, j) z _
    (mem_pull.2 (memInf ha (mem_tw_U.2 ⟨hb, hj⟩)))
    (mem_pull.2 ((mem_tw_U (M := tens K.bundle B)).2 ⟨⟨hi, hb⟩, hj⟩)) _).trans
    (congrArg₂ (· * ·) (germ_secOn _ z _ e)
      ((((adjChart K.isLB hB hL rfl).pull _).germ_mul _ g (i, b, j) z _
        (mem_pull.2 (mem_tw_U.2 ⟨hi, hj⟩)) _ _).trans
          (congrArg (· * _) (germ_dsOn K hL s z i j hi hj))))
end GlobalTheory.Vanishing
