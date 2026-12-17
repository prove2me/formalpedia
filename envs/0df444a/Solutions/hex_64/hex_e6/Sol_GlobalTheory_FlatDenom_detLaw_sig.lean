-- Prove2me | solution 1 for GlobalTheory.FlatDenom.detLaw_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:23.017482+00:00
-- url     : https://prove2.me/submissions/fe992005-09db-41c3-8e23-1b5ce537955d

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelRuleSection
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightRuleReadsNonvanishingDetSection
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantLengthOfReadingHorizontalSection
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleSectionNowhereVanishingReal
import Definitions.hex_28.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionFrameInvariance
import Definitions.hex_63.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulIdemOfBdd
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_0e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchSecOfUnf
import Theorems.hex_87.hex_66.Thm_GlobalTheory_FlatGL_evR_flat_chg
import Theorems.hex_91.hex_4a.Thm_GlobalTheory_PlaceIdem_sig_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
open GlobalTheory.FlatDenom
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ} {Z : Comp Xo c} {τ : Psi H}
namespace GlobalTheory.FlatDenom
theorem _root_.solution (s : ArchSec U x Z (flatWt Dw τ)) : DetLaw Z s.sig τ.1 (conjEmb τ.1) :=
  ⟨s.sig_mem.1, fun _ _ _ z y _ h g₁ g₂ h₁ h₂ => GlobalTheory.FlatGL.evR_flat_chg τ s.sig_mem z y h g₁ g₂ h₁ h₂⟩
end GlobalTheory.FlatDenom
