-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Hecke.isPullback_whiskerRight_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:17.999103+00:00
-- url     : https://prove2.me/submissions/92a5f208-da1d-4141-9da7-5271d8ffbefb

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackDescentAlongGaloisCover
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentEndomorphismQuotientGroupScheme
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
variable {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.Hecke
theorem _root_.solution {A A' : Over S} (ψ : A ⟶ A') (B : Over S) :
    IsPullback (pullback.fst A.hom B.hom) (ψ ▷ B).left ψ.left (pullback.fst A'.hom B.hom) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd A'.hom B.hom) (v₂₂ := A'.hom) (h₃₁ := B.hom) ?_
    (Over.whiskerRight_left_fst ψ).symm (IsPullback.of_hasPullback A'.hom B.hom)
  rw [Over.whiskerRight_left_snd, Over.w]
  exact IsPullback.of_hasPullback A.hom B.hom
end GlobalTheory.UPel.HT.Hecke
