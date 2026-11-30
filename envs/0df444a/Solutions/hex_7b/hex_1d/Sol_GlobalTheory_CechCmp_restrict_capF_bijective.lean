-- Prove2me | solution 1 for GlobalTheory.CechCmp.restrict_capF_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:31.565282+00:00
-- url     : https://prove2.me/submissions/cf180929-e82c-4dca-9885-8109ef765d4a

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPullOneBijectiveLatticeCover
import Definitions.hex_b5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCapFBijective
import Theorems.hex_cd.hex_c1.Thm_GlobalTheory_CechCmp_cap_inf
import Theorems.hex_70.hex_de.Thm_GlobalTheory_CechCmp_cap_iSup
import Theorems.hex_95.hex_90.Thm_GlobalTheory_AbLaw_SecOnR_restrict_bijective
import Theorems.hex_1c.hex_62.Thm_GlobalTheory_AbLaw_SecOn_restrict_bijective
import Theorems.hex_df.hex_85.Thm_GlobalTheory_CoverO_restrict_bijective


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
open CategoryTheory AlgebraicGeometry Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KS (rsT C1 IsCoc IsCob)
open GlobalTheory.CatCoh GlobalTheory.CechDR
open GlobalTheory GlobalTheory.CechCmp
variable {I : Type} {X : Scheme.{0}}
variable {R : Type} [CommRing R] [Finite I] (s : X ⟶ Sp R) (U : I → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
  (hinf : ∀ V W : X.Opens, IsAffineOpen V → IsAffineOpen W → IsAffineOpen (V ⊓ W))
namespace GlobalTheory.CechCmp
theorem _root_.solution (hcov : ⨆ i, U i = ⊤) :
    Function.Bijective (CoefMap.restrict (OAff s) (capAff_mono U hU hinf).functor.op).pull1 :=
  GlobalTheory.CoverO.restrict_bijective R X s (NE I) (capAff U hU hinf) (capAff_mono U hU hinf)
    (fun S T => cap_inf U S T) (cap_iSup U hcov)
end GlobalTheory.CechCmp
