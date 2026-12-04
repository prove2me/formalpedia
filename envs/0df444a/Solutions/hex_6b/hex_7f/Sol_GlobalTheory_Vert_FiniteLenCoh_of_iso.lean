-- Prove2me | solution 1 for GlobalTheory.Vert.FiniteLenCoh.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:56:19.839773+00:00
-- url     : https://prove2.me/submissions/9997d86a-caab-44c7-8850-89aaa89f89d5

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {S : ShortComplex X.Modules}
variable {R}
open GlobalTheory.Vert.FiniteLenCoh
namespace GlobalTheory.Vert.FiniteLenCoh
theorem _root_.solution (h : FiniteLenCoh R F) (e : F ≅ G) : FiniteLenCoh R G where
  ne_top n := (cohOn.mapIso R ⊤ n e).length_eq ▸ h.ne_top n
  eventually_zero :=
    have ⟨N, hN⟩ := h.eventually_zero
    ⟨N, fun n hn => have := hN n hn; (cohOn.mapIso R ⊤ n e).symm.injective.subsingleton⟩
end GlobalTheory.Vert.FiniteLenCoh
