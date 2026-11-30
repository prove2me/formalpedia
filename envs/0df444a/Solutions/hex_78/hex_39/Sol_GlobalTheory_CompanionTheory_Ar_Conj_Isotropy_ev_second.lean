-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.ev_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:06:53.792054+00:00
-- url     : https://prove2.me/submissions/cc4668c4-1bfd-484f-bd02-837ebd3083ed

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
import Theorems.hex_d6.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_cz_pair
import Theorems.hex_04.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_X
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X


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
theorem _root_.solution {n : ℕ} {a b : Pt R n d} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) : (fun i => ev ![a, b] (P₁ i)) = b :=
  funext fun i => ev_X (cz_pair ha hb) 1 i
end GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
