-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.calc_map_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:49:10.272131+00:00
-- url     : https://prove2.me/submissions/b563436b-8912-4be9-be32-4c36a1451362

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
import Theorems.hex_85.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_cmp
import Theorems.hex_ad.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_comp1_identity_left
import Theorems.hex_ca.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Conj_lin_pt_eq_one
import Theorems.hex_d5.hex_db.Thm_PositivityTheory_HtPt_Ca_comp1_identity_left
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
theorem _root_.solution {f : PS R 2 d} (hf : AxOne f) {V : Pt R 1 d} (hV : ∀ i, constantCoeff (V i) = 0) :
    AxOne (ev (n := 2) ![P₀, comp1 V P₁] f) ∧
      bil (ev (n := 2) ![P₀, comp1 V P₁] f) 1 1 = bil f 1 1 * lin V 1 := by
  have t := calc_cmp hf (φ := pt R d 0) (ψ := V) (pt_noConst 0) hV
  rw [comp1_identity_left, lin_pt_eq_one, Matrix.transpose_one, Matrix.one_mul] at t
  exact t
end GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
