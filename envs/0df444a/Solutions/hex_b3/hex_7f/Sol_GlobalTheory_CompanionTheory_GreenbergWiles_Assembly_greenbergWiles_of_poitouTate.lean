-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.greenbergWiles_of_poitouTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:47.179381+00:00
-- url     : https://prove2.me/submissions/0207930a-d243-4036-8623-e486698d957e

import Mathlib
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_46.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelmerGroupDualExactStatement
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDualAll
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesFormulaStatement
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEulerPlaces
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalGlobalDual
import Definitions.hex_fc.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalizationExactStatement
import Definitions.hex_68.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiPerpCondEqAnnihilatorSumPair
import Definitions.hex_18.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveRootOfIsAlgClosure
import Definitions.hex_0b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateShafarevichDualityH1Statement
import Definitions.hex_a4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateEulerCharacteristic
import Definitions.hex_01.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardComapMulCardKerMulCardEq
import Definitions.hex_69.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateNineTermExactStatement
import Definitions.hex_59.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverLStatement
import Definitions.hex_67.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumPerfectApply
import Definitions.hex_72.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesOfPoitouTate
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_Assembly_arith
import Theorems.hex_09.hex_fb.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_Assembly_card_pi_submodule
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7e.hex_9f.Thm_GlobalTheory_CompanionTheory_Counting_card_comap_mul_card_ker_mul_card_eq
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_CompanionTheory_DualFin_finite_dual_all
import Theorems.hex_33.hex_65.Thm_GlobalTheory_CompanionTheory_Duality_pi_perpCond_eq_annihilator_sumPair
import Theorems.hex_41.hex_73.Thm_GlobalTheory_CompanionTheory_Gal_localEuler_places
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_GaloisCoh_selmer_sha_eq_comap_ker
import Theorems.hex_22.hex_3f.Thm_GlobalTheory_CompanionTheory_Galois_PlacesOfS_localFinite_at_places
import Theorems.hex_77.hex_ca.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_poitouTate_instance
import Theorems.hex_70.hex_cd.Thm_GlobalTheory_CompanionTheory_Pairing_sum_perfect
import Theorems.hex_ab.hex_0d.Thm_GlobalTheory_Published_PoitouTate_toMuLoc_bijective
import Theorems.hex_ef.hex_bc.Thm_GlobalTheory_T_galois_cohomology_localization_exact
import Theorems.hex_2f.hex_c6.Thm_GlobalTheory_T_greenberg_wiles_formula
import Theorems.hex_0b.hex_26.Thm_GlobalTheory_T_poitou_tate_nine_term_exact
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_T_selmer_group_dual_exact
import Theorems.hex_c1.hex_78.Thm_GlobalTheory_T_sum_local_degrees_over_l
import Theorems.hex_d6.hex_7b.Thm_GlobalTheory_T_tate_shafarevich_duality_h1
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GreenbergWiles GlobalTheory.CompanionTheory.GreenbergWiles.Assembly
namespace GlobalTheory.CompanionTheory.GreenbergWiles.Assembly
theorem _root_.solution : PoitouTateNormalised → GlobalEulerChar → LocalTateDuality →
    LocalEulerChar → LocalFiniteness → GreenbergWiles := by
  intro hPT hGEC hLTD hLEC hLF
  intro F Ω _ _ _ _ _ l _ r M _ _ _ _ _ S ρ hr hl hS hρ μ hμ Av hAv c hc L
  classical
  haveI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI hfinD : Finite (TDual (ZMod (l ^ r)) M) := GlobalTheory.CompanionTheory.DualFin.finite_dual_all (ZMod (l ^ r)) M
  obtain ⟨inv, hinv, hnine, hsha⟩ :=
    GlobalTheory.CompanionTheory.GreenbergWiles.poitouTate_instance F Ω l r M S Av μ ρ hρ hμ hPT hl hr hS hAv
  have hρ' : ContAction (twDual μ ρ) := GlobalTheory.T.selmer_group_dual_exact F Ω l r M S Av μ ρ hρ hμ
  have hj : ∀ v, Function.Injective (invAt S Av μ hμ inv v) := fun v =>
    ((hinv _ _ (hAv v)).comp (toMuLoc_bijective S Av μ hμ v)).injective
  have hlf := GlobalTheory.CompanionTheory.Galois.PlacesOfS.localFinite_at_places F Ω l r M S Av μ ρ hρ hLF hr hAv
  have hlf' := GlobalTheory.CompanionTheory.Galois.PlacesOfS.localFinite_at_places F Ω l r (TDual (ZMod (l ^ r)) M)
    S Av μ (twDual μ ρ) hρ' hLF hr hAv
  haveI : ∀ v : S, Finite (H1 (ρ.comp (locFam S Av v))) := fun v => (hlf v).2.1
  haveI : ∀ v : S, Finite (H2 (ρ.comp (locFam S Av v))) := fun v => (hlf v).2.2
  haveI : ∀ v : S, Finite (H1 ((twDual μ ρ).comp (locFam S Av v))) := fun v => (hlf' v).2.1
  obtain ⟨hH0, hH1, hH2, hH0', hH1'⟩ := GlobalTheory.T.greenberg_wiles_formula F Ω l r M S Av μ ρ hρ
    (invAt S Av μ hμ inv) hμ hfinD hLF hr hAv hnine hsha
  have hloc := GlobalTheory.T.galois_cohomology_localization_exact F Ω l r M S Av μ ρ hρ hμ hLTD hr inv hinv hAv
  have hB := GlobalTheory.CompanionTheory.Pairing.sum_perfect (ZMod (l ^ r)) S (fun v => H1 (ρ.comp (locFam S Av v)))
    (fun v => H1 ((twDual μ ρ).comp (locFam S Av v)))
    (fun v => (cupH1H1TwistedDual μ ρ (locFam S Av v) (hρ.comp' (continuous_locFam S Av v))).compr₂
      (invAt S Av μ hμ inv v)) (fun v => (hloc v).1) (fun v => (hloc v).2)
  have hBi : Function.Injective (sumPair S Av μ (invAt S Av μ hμ inv) ρ hρ) := by
    unfold sumPair; rw [LinearMap.coe_sum]; exact hB.1
  have hBf : Function.Injective (sumPair S Av μ (invAt S Av μ hμ inv) ρ hρ).flip := by
    unfold sumPair; exact hB.2
  have hrange := GlobalTheory.T.tate_shafarevich_duality_h1 F Ω l r M S Av μ ρ hρ (invAt S Av μ hμ inv) hnine
  have count := GlobalTheory.CompanionTheory.Counting.card_comap_mul_card_ker_mul_card_eq (l ^ r) (H1 ρ)
    (H1 (twDual μ ρ)) (∀ v : S, H1 (ρ.comp (locFam S Av v)))
    (∀ v : S, H1 ((twDual μ ρ).comp (locFam S Av v)))
    (sumPair S Av μ (invAt S Av μ hμ inv) ρ hρ) hBi hBf (loc1 S Av ρ) (loc1 S Av (twDual μ ρ))
    hrange (Submodule.pi Set.univ L)
  have hsel := GlobalTheory.CompanionTheory.GaloisCoh.selmer_sha_eq_comap_ker F Ω l r M S Av μ ρ hρ
  have hsel' := GlobalTheory.CompanionTheory.GaloisCoh.selmer_sha_eq_comap_ker F Ω l r (TDual (ZMod (l ^ r)) M) S Av μ
    (twDual μ ρ) hρ'
  rw [← GlobalTheory.CompanionTheory.Duality.pi_perpCond_eq_annihilator_sumPair F Ω l r M S Av μ ρ hρ _ hj L,
    ← hsel.1 L, ← hsel'.1, ← hsel'.2.1, card_pi_submodule L, hsha.1.2.2.2] at count
  have h5 := GlobalTheory.T.poitou_tate_nine_term_exact F Ω l r M S Av μ ρ hρ (invAt S Av μ hμ inv) hLF hr hAv hnine hH2 hH0'
  have h7 := hGEC F Ω l r M S ρ hr hS hρ c hc
  have hdeg : ∑ v : S, (if ((l : ℕ) : 𝓞 F) ∈ v.1.asIdeal then locDeg v.1 else 0) =
      Module.finrank ℚ F := by
    rw [← GlobalTheory.T.sum_local_degrees_over_l F l (S.filter fun v => ((l : ℕ) : 𝓞 F) ∈ v.asIdeal)
      (fun v => by rw [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hS v h, h⟩⟩),
      Finset.sum_filter]
    exact Finset.sum_coe_sort S (fun v => if ((l : ℕ) : 𝓞 F) ∈ v.asIdeal then locDeg v else 0)
  have hle := GlobalTheory.CompanionTheory.Gal.localEuler_places F Ω l r M S Av μ ρ hρ hLEC hr hAv
  have h6 : Nat.card (∀ v : S, H1 (ρ.comp (locFam S Av v))) =
      (∏ v : S, Nat.card (H0 (ρ.comp (locFam S Av v)))) *
        Nat.card (∀ v : S, H2 (ρ.comp (locFam S Av v))) * Nat.card M ^ Module.finrank ℚ F := by
    have hv : ∀ v : S, Nat.card (H1 (ρ.comp (locFam S Av v))) =
        Nat.card (H0 (ρ.comp (locFam S Av v))) * Nat.card (H2 (ρ.comp (locFam S Av v))) *
          Nat.card M ^ (if ((l : ℕ) : 𝓞 F) ∈ v.1.asIdeal then locDeg v.1 else 0) := by
      intro v
      split_ifs with h
      · exact (hle v).1 h
      · rw [pow_zero, mul_one]; exact (hle v).2 h
    rw [Nat.card_pi, Nat.card_pi, Finset.prod_congr rfl (fun v _ => hv v),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  exact arith count h5 h6 h7 Nat.card_pos
end GlobalTheory.CompanionTheory.GreenbergWiles.Assembly
