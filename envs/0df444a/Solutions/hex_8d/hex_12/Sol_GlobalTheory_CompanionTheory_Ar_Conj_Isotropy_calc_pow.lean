-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.calc_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:38:56.818899+00:00
-- url     : https://prove2.me/submissions/d2176101-d301-4cab-8616-a885befecb16

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_6e.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConstantCoeffEv
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ff.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowTwoSymplecticRelationStatement
import Definitions.hex_a5.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOnePowTwoCommutationStatement
import Definitions.hex_ff.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExact
import Theorems.hex_6c.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_pt_noConst
import Theorems.hex_51.hex_32.Thm_GlobalTheory_T_formal_bilinear_term_product
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
local notation "P₀" => pt R (n := 2) d 0
local notation "P₁" => pt R (n := 2) d 1
namespace GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
theorem _root_.solution {f : PS R 2 d} (hf : AxOne f) {p : ℕ} (hp : 1 ≤ p) :
    bil (ev (n := 2) ![ptPow R d p 0, ptPow R d p 1] f) p p = bil f 1 1 :=
  (GlobalTheory.T.formal_bilinear_term_product R d f f (pt R d 0) (pt R d 0) hf hf (pt_noConst 0) (pt_noConst 0)).2.2.2.2.2.2 p p hp hp
end GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
