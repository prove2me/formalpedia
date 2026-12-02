-- Prove2me | solution 1 for GlobalTheory.EtaProduct.eta_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:21.267152+00:00
-- url     : https://prove2.me/submissions/91f94102-18f0-4c9d-91ca-1a29d45930f6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
import Theorems.hex_76.hex_66.Thm_GlobalTheory_EtaProduct_etaAll_coprime
import Theorems.hex_f7.hex_f4.Thm_GlobalTheory_EtaProduct_etaAll_eq_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6a.hex_70.Thm_GlobalTheory_EtaJacobi_card_aboveF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_EtaJacobi_eta_eq_jacobiSym
import Theorems.hex_78.hex_e3.Thm_GlobalTheory_NormSquareRamified_host_jacobiSym_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
open Classical
namespace GlobalTheory.EtaProduct
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (a : (H.F)ˣ), (∏ᶠ v : HeightOneSpectrum (𝓞 H.F), etaFin (L := H.E) H.F v a) * ∏ w : InfinitePlace H.F, etaInf H.F w a = 1 := by
  intro R H a
  have hCM : IsCMField H.E := H.der.cm
  have hd16 : H.d % 16 = 7 := H.hyp.2.2.2.1
  have hd : H.d.Prime := H.hyp.2.1
  have : Fact H.d.Prime := ⟨hd⟩
  have hE := H.der.eta
  have key := etaAll_eq_one H.E (fun v => hE.1 v.asIdeal v.isPrime v.ne_bot)
    (m := (H.d : 𝓞 H.F)) (by exact_mod_cast hd.ne_zero) ?_
    (fun a y hy hc => etaAll_coprime H.E H.d (by omega) (GlobalTheory.EtaJacobi.eta_eq_jacobiSym R H) a y hy hc
      (GlobalTheory.NormSquareRamified.host_jacobiSym_norm R H y hc)) a
  · convert key using 1
    rfl
  intro v hv
  rw [GlobalTheory.EtaJacobi.card_aboveF]
  have hvp := v.isPrime
  obtain ⟨⟨P, hPp, hPo⟩⟩ := (inferInstance : Nonempty (Ideal.primesOver v.asIdeal (𝓞 H.E)))
  have hunder : P.under (𝓞 H.F) = v.asIdeal := hPo.over.symm
  have hPZ : P.LiesOver (Ideal.span {(H.d : ℤ)}) := by
    have hm : (Ideal.span {(H.d : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hd).irreducible
    refine ⟨hm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_⟩
    rw [← hunder, Ideal.mem_comap, map_natCast] at hv
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact hv
  have he := hE.2.2 H.d (Dvd.intro_left _ rfl) P
  unfold Formalism.HC.HostRaw.etaF at he
  change (if (Ideal.primesOver (P.under (𝓞 H.F)) (𝓞 H.E)).ncard = 2 then (1 : ℤ) else -1) = 1 at he
  rw [hunder] at he
  by_contra hc
  rw [if_neg hc] at he
  exact absurd he (by decide)
end GlobalTheory.EtaProduct
