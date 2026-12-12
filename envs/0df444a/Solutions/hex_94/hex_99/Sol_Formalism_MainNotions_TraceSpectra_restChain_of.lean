-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.restChain_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:03:06.38149+00:00
-- url     : https://prove2.me/submissions/89681a66-8558-40bf-9489-0a7dd8f8fc32

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Theorems.hex_60.hex_c9.Thm_Formalism_MainNotions_TraceSpectra_ceil_le_of_geZ
import Theorems.hex_78.hex_2f.Thm_Formalism_MainNotions_TraceSpectra_geZ_of_ceil_le
import Theorems.hex_ef.hex_61.Thm_Formalism_MainNotions_TraceSpectra_mem_supported_of
import Theorems.hex_45.hex_3e.Thm_Formalism_MainNotions_TraceSpectra_of_mem_supported
import Theorems.hex_ba.hex_53.Thm_Formalism_MainNotions_TraceSpectra_support_filtQ
import Theorems.hex_c0.hex_c0.Thm_Formalism_MainNotions_TraceSpectra_mlOf_ne_tp
import Theorems.hex_e4.hex_bf.Thm_Formalism_MainNotions_TraceSpectra_chain_mem
import Theorems.hex_42.hex_3a.Thm_Formalism_MainNotions_TraceSpectra_chi_out
import Theorems.hex_d4.hex_c1.Thm_Formalism_MainNotions_TraceSpectra_chi_supp
import Theorems.hex_32.hex_a7.Thm_Formalism_MainNotions_TraceSpectra_val_chi
import Theorems.hex_38.hex_54.Thm_Formalism_MainNotions_TraceSpectra_chain_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ba.hex_74.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_valS_mul_ge
import Theorems.hex_2a.hex_3d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_map
import Theorems.hex_87.hex_fd.Thm_Formalism_MainNotions_PairMembershipBlocks_restTr
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_b4.hex_33.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G1_flt_valS_mul_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.TraceSpectra
theorem _root_.solution (hVA : ValAeval) (hVF : ValFilt) (hNN : ValNN) (hPM : PhMon) (hCP : CompPh)
    (hFP : FdigPh) (hFS : FdigSum) : RestChain := by
  intro p _ n' r K m _ _ _ O _ _ _ _ hk Fr L₁ N₁ hV hn J _ Dt hT hJ A hA l hl ga hga t ht dPl rho' j i
  have hr : 1 ≤ r := NeZero.one_le
  obtain ⟨hTr1, hTr2⟩ := restTr p n' r K m O hk Fr L₁ N₁ hV hn J Dt hT A hA l hl ga hga
  obtain ⟨b, hb⟩ : ∃ b, b = plMon Fr p hk Dt.nL (l.mapDomain (castV hk) + ga) := ⟨_, rfl⟩
  rw [← hb] at hTr1 hTr2
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = ∏ j' : ZMod J,
      chi Fr Dt.nL (KK O) j' (MvPolynomial.map (algebraMap O (KK O)) (A (segZ j'))) := ⟨_, rfl⟩
  have hH : levP Fr p hk Dt.nL (zPl p O hk Fr A l ga) = monomial b 1 * Dt.ph Pi := by
    rw [hTr1, hPi, map_prod]
  rw [hH, hCP p O r J Dt dPl b 1 Pi]
  have hJF : J = Fr.J := hT.1
  have hsuppA : ∀ j' : ZMod J, MvPolynomial.map (algebraMap O (KK O)) (A (segZ j')) ∈
      supported (KK O) {v : ℤ × Fin r | v.1 ∈ Fr.letters (segZ j')} := by
    intro j'
    have hlt : j'.val < Fr.J := by rw [← hJF]; exact ZMod.val_lt j'
    have h1 : A (segZ j') ∈ supported O {v : ℤ × Fin r | v.1 ∈ Fr.letters (segZ j')} := hA j'.val hlt
    rw [mem_supported] at h1 ⊢
    intro v hv
    exact h1 (Finset.mem_coe.2 ((vars_map _ _) (Finset.mem_coe.1 hv)))
  have hPisupp : Pi ∈ supported (KK O) {v | ∀ (j' : ZMod J) (m : Fin r) (h : 1 ≤ m.val), v.1 ≠ ML.tp j' m h} := by
    rw [hPi]
    exact Subalgebra.prod_mem _ fun j' _ => chi_supp (Fr := Fr) Dt j' _ _ fun y _ a =>
      show ∀ (j'' : ZMod J) (m : Fin r) (h : 1 ≤ m.val), (mlOf Fr Dt.nL j' y, a).1 ≠ ML.tp j'' m h from
        fun j'' m h => mlOf_ne_tp (Fr := Fr) Dt j' y j'' m h
  have hu : i.val < Dt.nL j + r := by
    have := i.isLt
    have h2 := hT.2.2.2.2.1 j
    omega
  have hPival : ((⌈t j i.val⌉ : ℤ) : WithTop ℤ) ≤ valS Dt.modelLet (Dt.chainML j i) Pi := by
    rw [hPi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    refine le_trans ?_ (flt_valS_mul_ge _ _ _ _)
    have h1 : ((⌈t j i.val⌉ : ℤ) : WithTop ℤ) ≤ valS Dt.modelLet (Dt.chainML j i)
        (chi Fr Dt.nL (KK O) j (MvPolynomial.map (algebraMap O (KK O)) (A (segZ j)))) := by
      refine le_trans (ceil_le_of_geZ (ht j i.val hu)) ?_
      rw [← Formalism.MainNotions.G.Joints.StandardMonomialSpace.valS_map (algebraMap O (KK O)) (IsFractionRing.injective O (KK O))]
      exact val_chi Dt hVA hV hT j i _ (hsuppA j)
    have h2 : (0 : WithTop ℤ) ≤ valS Dt.modelLet (Dt.chainML j i) (∏ j' ∈ Finset.univ.erase j,
        chi Fr Dt.nL (KK O) j' (MvPolynomial.map (algebraMap O (KK O)) (A (segZ j')))) := by
      have hs : (∏ j' ∈ Finset.univ.erase j,
          chi Fr Dt.nL (KK O) j' (MvPolynomial.map (algebraMap O (KK O)) (A (segZ j')))) ∈
          supported (KK O) {v : ML J Dt.nL r × Fin r | v.1 ∉ Dt.chainML j i} :=
        Subalgebra.prod_mem _ fun j' hj' => chi_supp Dt j' _ _ fun y hy a =>
          chi_out Dt hV hT j j' (Finset.ne_of_mem_erase hj') i y hy
      refine hNN (KK O) _ r Dt.modelLet _ _ fun v hv hvS => ?_
      exact absurd hvS ((mem_supported.1 hs) (Finset.mem_coe.2 hv))
    calc ((⌈t j i.val⌉ : ℤ) : WithTop ℤ) = ((⌈t j i.val⌉ : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add h1 h2
  refine geZ_of_ceil_le (chain_core Dt hNN hPM hFP hFS ?_ j i (chain_mem Dt hT j i) rho' b
    (fun l a h => hTr2 j l a h) _ ?_ _ (le_trans hPival (hVF _ _ _ _ _ _ _)))
  · intro j' m'
    show 0 < p ^ Dt.gP j' m'
    exact pow_pos (Fact.out : p.Prime).pos _
  · exact mem_supported_of _ _ fun mo hmo v hv => of_mem_supported hPisupp (support_filtQ _ _ hmo) hv
end Formalism.MainNotions.TraceSpectra
