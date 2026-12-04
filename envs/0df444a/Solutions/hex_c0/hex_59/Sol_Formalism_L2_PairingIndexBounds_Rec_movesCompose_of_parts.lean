-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.movesCompose_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:40:40.763887+00:00
-- url     : https://prove2.me/submissions/76e7503e-5405-4fba-a252-027cea507b91

import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
import Theorems.hex_d9.hex_dc.Thm_Formalism_L2_PairingIndexBounds_Rec_eqOffSplit_trans
import Theorems.hex_05.hex_60.Thm_Formalism_L2_PairingIndexBounds_Rec_eqOffSplit_dvd
import Theorems.hex_e7.hex_03.Thm_Formalism_L2_PairingIndexBounds_Rec_good_rec
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_76.hex_13.Thm_Formalism_G_LogP_hs3
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_5b.hex_4c.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs3
import Theorems.hex_21.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_La_index_finite
import Theorems.hex_3e.hex_1b.Thm_Formalism_L2_PairingIndexBounds_Mv_movesComposeU
import Theorems.hex_6d.hex_ae.Thm_Formalism_L2_PairingIndexBounds_Rec_discrNZ
import Theorems.hex_43.hex_f1.Thm_Formalism_L2_PairingIndexBounds_Rec_generic_splitting_holds
import Theorems.hex_38.hex_b8.Thm_Formalism_L2_PairingIndexBounds_Rec_local_global_comparison_holds
import Theorems.hex_26.hex_54.Thm_Formalism_L2_PairingIndexBounds_Rec_pairing_bound_holds
import Theorems.hex_f8.hex_84.Thm_Formalism_L2_PairingIndexBounds_Rec_split_element_exists_holds
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Th1_D_Pair_hs3
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_49.hex_40.Thm_P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hA : HfIntRec) (hB : SelfDualRec) (D : D7) : movesCompose D := by
  intro cc δ hcc hδ N N' L₁ L₂ L₃ L₁' L₂' L₃' h1 h2 h3 e12 e23 e12' e23' th hth
  classical
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply discrNZ D cc hcc
    rw [← hδ, h0]
    norm_num
  have e13 := eqOffSplit_trans D e12 e23
  have e13' := eqOffSplit_trans D e12' e23'
  obtain ⟨a2, ha2, hs2, hb2⟩ := e12
  obtain ⟨a3, ha3, hs3, hb3⟩ := e13
  obtain ⟨a2', ha2', hs2', hb2'⟩ := e12'
  obtain ⟨a3', ha3', hs3', hb3'⟩ := e13'
  set a := a2 * a3 * a2' * a3' with ha
  have ha0 : a ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha2 ha3) ha2') ha3'
  have hsa : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), a ∈ Q.asIdeal → SplitP D Q := by
    intro Q hQ
    rcases Q.isPrime.mem_or_mem hQ with h | h
    · rcases Q.isPrime.mem_or_mem h with h | h
      · rcases Q.isPrime.mem_or_mem h with h | h
        · exact hs2 Q h
        · exact hs3 Q h
      · exact hs2' Q h
    · exact hs3' Q h
  obtain ⟨π, hπ0, hcop, j, hj⟩ := split_element_exists_holds D a ha0 hsa
  set w := (π * cO D π) ^ j with hw
  have d2 : a2 ∣ w := (Dvd.intro (a3 * a2' * a3') (by rw [ha]; ring)).trans hj
  have d3 : a3 ∣ w := (Dvd.intro (a2 * a2' * a3') (by rw [ha]; ring)).trans hj
  have d2' : a2' ∣ w := (Dvd.intro (a2 * a3 * a3') (by rw [ha]; ring)).trans hj
  have d3' : a3' ∣ w := (Dvd.intro (a2 * a3 * a2') (by rw [ha]; ring)).trans hj

  have B2 := eqOffSplit_dvd D (L := L₂) (L₀ := L₁) ⟨hb2.2, hb2.1⟩ d2
  have B3 := eqOffSplit_dvd D (L := L₃) (L₀ := L₁) ⟨hb3.2, hb3.1⟩ d3
  have B2' := eqOffSplit_dvd D (L := L₂') (L₀ := L₁') ⟨hb2'.2, hb2'.1⟩ d2'
  have B3' := eqOffSplit_dvd D (L := L₃') (L₀ := L₁') ⟨hb3'.2, hb3'.1⟩ d3'
  let Yf : Fin 3 → Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E) := ![YYl D L₁ L₁', YYl D L₂ L₂', YYl D L₃ L₃']
  have hww : (π * cO D π) ^ (j + j) = w * w := by rw [pow_add]
  have hbd1 : ∀ i, ∀ y ∈ YYl D L₁ L₁', (π * cO D π) ^ (j + j) • y ∈ Yf i := by
    intro i y hy
    rw [hww]
    fin_cases i
    · exact Submodule.smul_mem _ _ hy
    · exact pairing_bound_holds D w N N' L₂ L₁ L₂' L₁' B2.1 B2'.2 y hy
    · exact pairing_bound_holds D w N N' L₃ L₁ L₃' L₁' B3.1 B3'.2 y hy
  have hbd2 : ∀ i, ∀ y ∈ Yf i, (π * cO D π) ^ (j + j) • y ∈ YYl D L₁ L₁' := by
    intro i y hy
    rw [hww]
    fin_cases i
    · exact Submodule.smul_mem _ _ hy
    · exact pairing_bound_holds D w N N' L₁ L₂ L₁' L₂' B2.2 B2'.1 y hy
    · exact pairing_bound_holds D w N N' L₁ L₃ L₁' L₃' B3.2 B3'.1 y hy
  have hπb0 : cO D π ≠ 0 := by
    intro h0; apply hπ0; rw [← cO_cO D π, h0, map_zero]
  have HG := generic_splitting_holds (𝓞 D.host.E) D.host.E (Fin N') (Fin N) (ccE D cc) π (cO D π) (j + j) (Fin 3)
    (YYl D L₁ L₁') Yf hπ0 hπb0 hcop hbd1 hbd2
  have hπE0 : algebraMap (𝓞 D.host.E) D.host.E π ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)]; exact hπ0
  have hπbE0 : algebraMap (𝓞 D.host.E) D.host.E (cO D π) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)]; exact hπb0
  set u : D.host.E := (algebraMap (𝓞 D.host.E) D.host.E (cO D π) / algebraMap (𝓞 D.host.E) D.host.E π) ^ (j + j)
    with hu
  have hc1 : D.host.conj (algebraMap (𝓞 D.host.E) D.host.E (cO D π)) = algebraMap (𝓞 D.host.E) D.host.E π :=
    conj_conj' D _
  have hc2 : D.host.conj (algebraMap (𝓞 D.host.E) D.host.E π) = algebraMap (𝓞 D.host.E) D.host.E (cO D π) := rfl
  have hu1 : u * D.host.conj u = 1 := by
    rw [hu, map_pow, map_div₀, hc1, hc2, ← mul_pow]
    have e : algebraMap (𝓞 D.host.E) D.host.E (cO D π) / algebraMap (𝓞 D.host.E) D.host.E π *
        (algebraMap (𝓞 D.host.E) D.host.E π / algebraMap (𝓞 D.host.E) D.host.E (cO D π)) = 1 := by
      field_simp
    rw [e, one_pow]
  obtain ⟨sA, sB, good⟩ := good_rec hA hB D cc δ hcc hδ hδ0 N N' L₁ L₁' h1 u hu1
  obtain ⟨c1₁, c2₁⟩ := HG 0
  obtain ⟨c1₂, c2₂⟩ := HG 1
  obtain ⟨c1₃, c2₃⟩ := HG 2
  have g1 := good L₁ L₁' h1 c1₁ c2₁
  have g2 := good L₂ L₂' h2 c1₂ c2₂
  have g3 := good L₃ L₃' h3 c1₃ c2₃
  obtain ⟨hHerm, -, hIop, hTh, -⟩ := local_global_comparison_holds D (tor0 D cc δ) N N'
  have fin : ∀ {La La' : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {Lb Lb' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)},
      admitted D N N' La Lb → admitted D N N' La' Lb' →
      relIdx (Formalism.MainNotions.TaylorLogMetric.La D (tor0 D cc δ) La Lb) (Formalism.MainNotions.TaylorLogMetric.La D (tor0 D cc δ) La' Lb') ≠ 0 := by
    intro La La' Lb Lb' hx hy
    have := IO.La_index_finite cc hcc δ La La' Lb Lb' hx hy
    exact AddSubgroup.index_ne_zero_of_finite
  have key := movesComposeU (VC D N N') (HfS D (tor0 D cc δ) N N') (al D (tor0 D cc δ)) _ _ _ _ _ hHerm sA sB g1 g2 g3
    (fin h1 h2) (fin h2 h3) (fin h1 h3) th (hTh _ hth)
  rw [hIop, hIop, hIop]
  exact key
end Formalism.L2.PairingIndexBounds.Rec
