-- Prove2me | solution 1 for UpperTheory.N.bound_smallPrime_of_splitBound_cyclotomic_of_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:57:47.469597+00:00
-- url     : https://prove2.me/submissions/56d30ca3-f4b1-424a-bd33-3ce779b188e1

import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Theorems.hex_8f.hex_b7.Thm_UpperTheory_N_lam_eq
import Theorems.hex_88.hex_7c.Thm_UpperTheory_N_sl_eq
import Theorems.hex_3c.hex_d1.Thm_UpperTheory_N_one_le_hB
import Theorems.hex_0d.hex_08.Thm_UpperTheory_N_condN_le_hB
import Theorems.hex_86.hex_32.Thm_UpperTheory_N_t_le_hB
import Theorems.hex_fa.hex_33.Thm_UpperTheory_N_bound_smallPrime_of_splitBound
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1a.hex_5d.Thm_UpperTheory_N_Num_cBL_le
import Theorems.hex_ca.hex_40.Thm_UpperTheory_N_Num_cyclotomicWeightExponent_le
import Theorems.hex_4f.hex_f9.Thm_UpperTheory_N_Num_eL_le
import Theorems.hex_6e.hex_85.Thm_UpperTheory_N_Num_natLog_le_lam
import Theorems.hex_5a.hex_d8.Thm_UpperTheory_N_Num_one_le_lam
import Theorems.hex_6a.hex_38.Thm_UpperTheory_N_Num_one_le_sN
import Theorems.hex_10.hex_94.Thm_UpperTheory_N_Num_ranks
import Theorems.hex_67.hex_19.Thm_UpperTheory_N_Num_s_le_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
variable {D : D7}
namespace UpperTheory.N
theorem _root_.solution (L : SizeData₂ D) (P : ParameterChoice' D L) (ρ : FamilyRepresentationConstants.RhoFam D) (hK : KillingConditions.KillAt ρ)
    (hSha : TwistedPlaces.ShaFinOdd D) (i : D.nd.Loc) (hTw : TwistedPlaces.TwLoc D i) (hs : D.nd.s0 i = RowSmall.sl D (D.nd.l i)) (π : D.nd.X i)
    (hπ : π ∈ D.nd.Zgood i) (dc : TruncatedSeriesCountingIdentities.Decl D i) (h₁ h₂ h₃ : ℕ) (hh₁ : (h₁ : ℝ) ≤ 4 * RowSmall.hB L)
    (hh₂ : (h₂ : ℝ) ≤ 4 * RowSmall.hB L) (hh₃ : (h₃ : ℝ) ≤ 4 * RowSmall.hB L)
    (hW : ∀ u ∈ dc.col, (Br.h0W i u (ρ i) π : ℝ) ≤
      D.R.r * (c0L (D.nd.l i) D.host.condN h₂ (4 * D.R.n * D.R.nV) : ℝ))
    (hh : (h0 D.nd i dc.col : ℝ) ≤ (D.nd.s0 i : ℝ) + (Nat.log (D.nd.l i) D.R.t : ℝ))
    (hz : ∀ v ∈ D.nd.Q i, D.nd.zeta i v ≠ 1)
    (hconds : EmbeddingTypes.ShaBoundTheoremB i (ρ i) π dc (eL (D.nd.l i) D.host.condN h₁)
      (fun _ => c0L (D.nd.l i) D.host.condN h₂ (4 * D.R.n * D.R.nV))
      (cBL (D.nd.l i) D.host.condN h₃ (4 * D.R.n * D.R.nV) D.R.t)) :
    Bd ρ i π (costC L 6000 30000 (D.nd.l i)) := by
  have hl : (D.nd.l i).Prime := (D.nd.lPrime i).out
  have hy := one_le_hB L P
  have hN : (D.host.condN : ℝ) ≤ 8 * RowSmall.hB L := by linarith [condN_le_hB L P]
  obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := Num.ranks D
  have ha : (1 : ℝ) ≤ D.R.f * D.R.nV := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hn : ((4 * D.R.n * D.R.nV : ℕ) : ℝ) = 2 * (D.R.f * D.R.nV) := by
    have e : D.R.f = 2 * D.R.n := rfl
    rw [e]; push_cast; ring
  have k0 := Num.cyclotomicWeightExponent_le hl.two_le hy hh₂ hN (n := 4 * D.R.n * D.R.nV) ha (by rw [hn]; linarith)
  have kB := Num.cBL_le hl.two_le hy hh₃ hN (n := 4 * D.R.n * D.R.nV) (t := D.R.t) ha hn.le
    (by have : (1 : ℝ) ≤ D.R.t := by linarith
        exact_mod_cast this)
  have kE := Num.eL_le hl.two_le hy hh₁ hN
  have kl := Num.natLog_le_lam hl.two_le (Num.one_le_sN (D.nd.l i) D.host.condN) hy (n := D.R.t)
    (by linarith [t_le_hB L P])
  have ks := Num.s_le_lam (s := sN (D.nd.l i) D.host.condN) hl.two_le hy
  have hΛ := Num.one_le_lam (s := sN (D.nd.l i) D.host.condN) hl.two_le hy
  rw [← lam_eq] at k0 kB kl ks hΛ
  have h := bound_smallPrime_of_splitBound L P ρ hK hSha i hTw hs π hπ dc _ _ _ (c := 1000) (by norm_num) kE
    (fun u _ => by rw [mul_assoc 1000]; exact k0)
    (fun u hu => (hW u hu).trans (by
      have := mul_le_mul_of_nonneg_left k0 (Nat.cast_nonneg (α := ℝ) D.R.r)
      linarith))
    (by linarith) (by rw [hs, sl_eq] at hh; linarith) hz hconds
  norm_num at h
  exact h
end UpperTheory.N
