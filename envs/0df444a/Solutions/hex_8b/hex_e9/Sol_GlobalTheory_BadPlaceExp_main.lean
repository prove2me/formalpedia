-- Prove2me | solution 1 for GlobalTheory.BadPlaceExp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:57.3379+00:00
-- url     : https://prove2.me/submissions/70a87e4e-e5b2-44d9-b638-0c389abaed41

import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAndNuRamifiedPlaceDegreeOneExponentTwo
import Theorems.hex_f1.hex_bf.Thm_GlobalTheory_BadPlaceExp_under_eq_of_isConjPl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_06.hex_fe.Thm_Formalism_L2_Host_HChar_unrAt_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_63.hex_c9.Thm_GlobalTheory_FunObj_SqNum_Model_expAt_div
import Theorems.hex_71.hex_88.Thm_GlobalTheory_FunObj_SqNum_Model_expIn_condF
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_Mem_Chr_HChar_unrAt_iff
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_Mem_RaySplit_not_dvd_discr_iff_ramificationIdx
import Theorems.hex_d3.hex_f9.Thm_GlobalTheory_Mem_RaySplit_not_mem_sq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.BadPlaceExp
namespace GlobalTheory.BadPlaceExp
theorem _root_.solution : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} (G : GridData Lc sc) {μ₀ : T}, Lc.Is μ₀ → IsBaseCond (condF G.pl) → ∀ (i j : Fin D.R.m) (t : T) (w : HeightOneSpectrum (𝓞 D.host.E)), ¬ (Lc.xiH t).UnrAt w → ¬ (nuH G μ₀ i j).UnrAt w → ∃ q : ℕ, q.Prime ∧ Nat.card (𝓞 D.host.E ⧸ w.asIdeal) = q ∧ (q : 𝓞 D.host.E) ∉ w.asIdeal ^ 2 ∧ ExpAt (nuH G μ₀ i j) w 2 := by
  intro D T Lc sc G μ₀ hL hB i j t w hx hn
  have hm := Lc.C.isMu0 j
  have a1 : 1 ≤ D.R.m - i := by have := i.2; omega
  have a2 : D.R.m - i ≤ D.R.m := by omega
  have e : nuH G μ₀ i j = Lc.C.mu0 j / G.ch.chiH (D.R.m - i) := by
    rw [nuH, hL.xi_base, mul_one]
  have hE : ExpAt (nuH G μ₀ i j) w (expIn (condF G.pl) (w.under (𝓞 D.host.F))) := by
    rw [e]
    refine Model.expAt_div G a1 a2 hm.tame (fun Q hQ => hm.unr Q fun k hk => hQ ((S1_mem_OmF D).2 ?_)) w
    have : ((D.host.g k : ℕ) : 𝓞 D.host.F) ∈ (Q.under (𝓞 D.host.F)).asIdeal := by
      show algebraMap _ (𝓞 D.host.E) _ ∈ Q.asIdeal
      rw [map_natCast]; exact hk
    fin_cases k
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
  have hS0 : w.under (𝓞 D.host.F) ∈ G.pl.S0 := by
    by_contra h
    rw [Model.expIn_condF, if_neg h] at hE
    exact hn ((Formalism.L2.Host.HChar.unrAt_iff _ _).2 ((hE 0).2 le_rfl))
  have hv0 : w.under (𝓞 D.host.F) ≠ G.pl.v0 := by
    rcases (hL.Q_ram t w).1 hx with h | ⟨PP', hP', hc⟩
    · exact G.pl.levelPlace_ne_basePlace t w h
    · rw [← under_eq_of_isConjPl hc]; exact G.pl.levelPlace_ne_basePlace t PP' hP'
  have hc2 : condExp G.pl (w.under (𝓞 D.host.F)) = 2 := by rw [condExp, if_neg hv0]
  have h2 : expIn (condF G.pl) (w.under (𝓞 D.host.F)) = 2 := by
    rw [Model.expIn_condF, if_pos hS0, hc2]
  rw [h2] at hE
  have hdvd : (w.under (𝓞 D.host.F)).asIdeal ∣ condF G.pl :=
    (dvd_pow_self _ (by rw [hc2]; norm_num)).trans (Finset.dvd_prod_of_mem _ hS0)
  obtain ⟨-, -, hb⟩ := hB
  obtain ⟨-, -, l, hl, -, hlv, hdisc, hnorm⟩ := hb _ hdvd
  have hlw : (l : 𝓞 D.host.E) ∈ w.asIdeal := by
    have : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (l : 𝓞 D.host.F) ∈ w.asIdeal := hlv
    rwa [map_natCast] at this
  refine ⟨l, hl, ?_, ?_, hE⟩
  · rw [← hnorm w hlw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · exact GlobalTheory.Mem.RaySplit.not_mem_sq hl hlw
      ((GlobalTheory.Mem.RaySplit.not_dvd_discr_iff_ramificationIdx D.host.E hl).1 hdisc _ w.isPrime hlw)
end GlobalTheory.BadPlaceExp
